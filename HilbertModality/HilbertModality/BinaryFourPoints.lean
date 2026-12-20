import HilbertModality.BinaryPairBound

/-! Mark the four points of a binary quartic before a drop. -/
noncomputable section
namespace HilbertModality.Rows.QuarticDrop
open Module Fibers TopLayer Lex Gap.Pencil
variable {H : HF} {k n d : ℕ} {q : ℕ} {s : Vec 2}

/-- Four binary points through degree $d$ and a proper drop in degree $d+1$. -/
structure Shape (H : HF) (d q : ℕ) : Prop where
  adm : Admissible H
  n : embDim H = 2
  len : d < lastDegree H
  depth : 4 ≤ d
  full : 4 ≤ coeff H 3
  plateau : ∀ k, 4 ≤ k → k ≤ d → coeff H k = 4
  pos : 0 < q
  small : q ≤ 3
  next : coeff H (d+1) = q

abbrev p (s : Vec 2) := pts 4 s

theorem apart (hs : s ∈ domain) (hq : q ≤ 4) :
    Distinct (fun i : Fin q ↦ p s i.val) := by
  have h := good hs (by decide : 4 ≤ 4)
  exact ⟨fun i ↦ h.nonzero (i.castLE hq),fun i j hi ↦
    h.apart (i.castLE hq) (j.castLE hq) fun e ↦ hi (Fin.ext (congrArg (@Fin.val 4) e))⟩

def base (H : HF) (s : Vec 2) := join H (lex H) 3 (p s)

theorem first (h : Shape H d q) (s) : base H s 1 = plain (box 2 1) := by
  rw [base,join,if_pos (by decide),lex_first,h.n]

theorem top (h : Shape H d q) (s) (hk : 4 ≤ k) (hu : k ≤ d) :
    base H s k = points (p s) k 4 := by
  rw [base,join,if_neg (by omega),h.plateau k hk hu]

theorem layered (h : Shape H d q) (hs : s ∈ domain) : Layered H d (base H s) := by
  have hd := h.depth
  have ht := h.plateau 4 le_rfl hd
  have hf := h.full
  have hl : Layered H (lastDegree H) (base H s) := by
    apply join_layered h.adm (by decide) ht.le (lex_layered h.adm _)
    · intro i _
      exact in_box (lex_cover (by decide : 0 < 3) (by rw [binary_monomials];exact hf))
        (point_support _ _) ((LineVar.active _ i).bound _)
    intro k m hk hm
    change m ≤ coeff H 4 at hm
    exact ⟨_,rfl,(apart hs (by omega)).full (by rw [Fintype.card_fin];omega)⟩
  exact ⟨fun k hk he ↦ hl.size k hk (he.trans h.len.le),
    fun k hk he ↦ hl.homogeneous k hk (he.trans h.len.le),
    fun k hk he ↦ hl.step k hk (he.trans h.len.le)⟩

theorem mem (h : Shape H d q) {i : ℕ} (hi : i < 4) (s) :
    point (p s i) d ∈ hull (base H s) d := by
  apply Submodule.subset_span
  rw [top h s h.depth le_rfl]
  exact ⟨⟨i,hi⟩,rfl⟩

section
variable {T : Vec 2 → System}

theorem rows (h : Shape H d q) (hv : ∀ s ∈ domain, Valid H (T s))
    (ht : ∀ s, ∀ k ≤ d, T s k = base H s k)
    (hk : 0 < k) (he : k ≤ d) :
    Listable domain (coeff H k) (fun s ↦ T s k) := by
  by_cases hl : k ≤ 3
  · apply fixed hv hk (he.trans h.len.le)
    intro x y
    rw [ht x k he,ht y k he,base,base,join,join,if_pos hl,if_pos hl]
  exact ⟨fun x i ↦ point (p x i.val) k,fun i ↦ point_poly (pt_poly 4 i.val) k,
    fun x _ ↦ by dsimp only;rw [ht x k he,base,join,if_neg hl];rfl⟩

theorem count (h : Shape H d q) (hv : ∀ s ∈ domain, Valid H (T s)) (hh : Vary H domain T)
    (ht : ∀ s, ∀ k ≤ d, T s k = base H s k)
    (hb : ∀ s : domain, ∀ B : Model H (T s), B.letters 2)
    {m : ℕ} (hm : 0 < m)
    (hi : ∀ s ∈ domain, ∀ t ∈ domain, s 0 = t 0 →
      ∀ B : Model H (T s), ∀ C : Model H (T t), ∀ u : Arrow B C, ∀ A : Subst 2,
      u.Has A → ∀ c : ℂ, c ≠ 0 → (∀ i < 2, act A (axis i) = c • axis i) →
      s 1 ^ m = t 1 ^ m) : ModalityAtLeast H 2 := by
  have hd := h.depth
  let Q := fun (s : domain) (i : Fin 4) ↦ p s.val i.val
  have hl (s : domain) : T s 1 = plain (box 2 1) :=
    (ht s.val 1 (by omega)).trans (first h s)
  have hu (s : domain) : T s 4 = points (p s) 4 4 :=
    (ht s.val 4 hd).trans (top h s le_rfl hd)
  refine labeled_cover (k := 0) dim.1 hv hh dim.2 hl hb Q
    (fun _ _ ↦ LineVar.active _ _) Q ?_
    (fun t ↦ {x : Vec 2 | ∀ i, x i ^ m = t.val i ^ m}) (fun t ↦ powers_zero t.val hm) ?_
  · intro s t B C u A hA i
    have hf := apart s.property le_rfl
    exact Arrow.match_point hA (hv s s.property) (hl t) (hb s B) (hb t C) (hu s)
      (hf.full (by decide)) hf.nonzero (LineVar.active _ _) (LineVar.nz _ _)
      (by rw [hu t];exact ⟨i,rfl⟩)
  intro s t B C u A hA he
  obtain ⟨h0,c,hc⟩ := rigid_label (s := s) (t := t) (A := sub A) (.inr rfl) he
  change s.val 0 = t.val 0 at h0
  have hn : c ≠ 0 := by
    intro hh
    have hm := Arrow.act_ne hA (hb s B) (hb t C) (hl t) (axis_active (by decide : 0 < 2))
      (by intro h;simpa [axis] using congrFun h 0)
    exact hm (by rw [hc 0 (by decide),hh,zero_smul])
  intro i
  fin_cases i
  · exact congrArg (· ^ m) h0
  exact hi s s.property t t.property h0 B C u _ hA c hn hc

end

variable (hq : q ≤ 3)

def extra (q i : ℕ) (s : Vec 2) := if i+1 = q then s 1 else 0

def mix (d q : ℕ) (s : Vec 2) (i : Fin q) :=
  point (p s i.val) d + extra q i.val s • point (p s 3) d

def project (s : Vec 2) : Vec 4 →ₗ[ℂ] Vec q :=
  LinearMap.pi fun i ↦ LinearMap.proj (i.castLE (show q ≤ 4 from hq.trans (by decide))) +
    extra q i.val s • LinearMap.proj 3

theorem project_at (s : Vec 2) (v : Vec 4) (i : Fin q) :
    project hq s v i = v (i.castLE (show q ≤ 4 by omega)) + extra q i.val s*v 3 := rfl

theorem onto (s : Vec 2) : Function.Surjective (project hq s) := by
  intro v
  refine ⟨fun j ↦ if h : j.val < q then v ⟨j.val,h⟩ else 0,?_⟩
  funext i
  simp [project_at,Fin.isLt,show ¬3 < q by omega]

theorem mix_full (h : Shape H d q) (hs : s ∈ domain) :
    Full (d+1) (mix (d+1) q s) := by
  have hf := (apart hs le_rfl).full (k := d+1) (by
    rw [Fintype.card_fin];have := h.depth;omega)
  have hh := congrArg (Submodule.map (project h.small s)) hf
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr (onto _ _),
    Set.image_image] at hh
  exact hh

theorem box_mix (s d) (i : Fin q) : InBox 2 d (mix d q s i) :=
  (InBox.point (LineVar.active _ _)).add ((InBox.point (LineVar.active _ _)).smul _)

theorem extra_poly (q i) : PolyOn id (fun s ↦ extra q i s) := by
  by_cases h : i+1 = q
  · simp only [extra,h,↓reduceIte];exact PolyOn.coord _ _
  simp only [extra,if_neg h];exact PolyOn.const _ _

theorem mix_poly (d) (i : Fin q) (a : W) : PolyOn id (fun s ↦ mix d q s i a) :=
  (point_poly (pt_poly 4 i.val) d a).add ((extra_poly q i.val).mul (point_poly (pt_poly 4 3) d a))
end HilbertModality.Rows.QuarticDrop
