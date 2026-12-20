import HilbertModality.RowDefectBounds

/-! Arbitrarily many moving marked points on a projective line. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r n d : ℕ}

section
variable {P : Set (ι → ℂ)} {R : (ι → ℂ) → System}

theorem bounded_labels [Fintype ι] [Finite κ] (hp : ConstructibleSet P)
    (hv : ∀ x ∈ P, Valid H (R x)) (h : Vary H P R) (hd : natDim r ≤ affineDim P)
    (hi : ∀ y ∈ P, ∀ C : Model H (R y), ∃ f : ∀ x : P, ∀ B : Model H (R x), Arrow C B → κ,
      ∀ x z : P, ∀ B : Model H (R x), ∀ D : Model H (R z),
        ∀ (u : Arrow C B) (v : Arrow C D), f x B u = f z D v → x = z) :
    ModalityAtLeast H r := by
  classical
  refine countRows hp hv h (k := 0) hd ?_
  intro y hy C
  obtain ⟨f,hf⟩ := hi y hy C
  let U := {x ∈ P | ∃ B : Model H (R x), Nonempty (Arrow C B)}
  have hfU : U.Finite := by
    choose B hB using fun x : U ↦ x.property.2
    let F := fun x : U ↦ f ⟨x,x.property.1⟩ (B x) (Classical.choice (hB x))
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective F (fun x z he ↦ ?_)
    have e := hf ⟨x,x.property.1⟩ ⟨z,z.property.1⟩ _ _ _ _ he
    exact Subtype.ext (congrArg (fun s : P ↦ s.val) e)
  exact ⟨U,affineDim_le_zero_of_finite hfU,fun x hx B u ↦ ⟨hx,B,⟨u.inv⟩⟩⟩

theorem labeled_rank [Fintype ι] {σ : Type} [Finite σ] [Finite κ]
    (hc : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x))
    (h : Vary H P R) (hd : natDim r ≤ affineDim P)
    (hr : ∀ t : P, R t 1 = plain (Lex.box n 1))
    (hl : ∀ t : P, ∀ B : Model H (R t), B.letters n)
    (p : P → σ → Point) (hp : ∀ t i, Active n (p t i))
    (q : P → κ → Point)
    (mark : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Subst n, u.Has A → ∀ i, ∃ j, ∃ c : ℂ, c ≠ 0 ∧ act A (p t i) = c • q s j)
    (hi : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Subst n, u.Has A → (∀ i, ∃ c : ℂ, c ≠ 0 ∧ act A (p t i) = c • p s i) → s = t) :
    ModalityAtLeast H r := by
  classical
  refine bounded_labels (κ := σ → κ) hc hv h hd ?_
  intro y hy C
  let z : P := ⟨y,hy⟩
  choose A hA using fun (s t : P) (B : Model H (R s)) (D : Model H (R t)) (u : Arrow B D) ↦
    u.matrix (hl s B) (hl t D)
  choose f hf using (fun (s : P) (B : Model H (R s)) (u : Arrow C B) ↦
    mark z s C B u _ (hA z s C B u))
  refine ⟨f,?_⟩
  intro s t B D u v he
  have hm := hA s z B C u.inv
  have hu := hA z s C B u
  have hv' := hA z t C D v
  have hw := hA s t B D (u.inv.thenMap v)
  apply hi _ _ _ _ _ _ hw
  intro i
  obtain ⟨a,ha,ha'⟩ := hf s B u i
  obtain ⟨b,hb,hb'⟩ := hf t D v i
  rw [← he] at hb'
  have he' := Arrow.reverse_act hu hm (hr s) (hp s i)
  rw [ha',act_smul] at he'
  refine ⟨b/a,div_ne_zero hb ha,?_⟩
  rw [Arrow.comp_act hm hv' hw (hr t) (hp t i),hb',act_smul]
  nth_rw 1 [← he']
  rw [smul_smul,div_mul_cancel₀ _ ha]

end

theorem open_all [Finite κ] {F : (ι → ℂ) → κ → Prop}
    (h : ∀ i, AlgebraicSet {x | F x i}ᶜ) : AlgebraicSet {x | ∀ i, F x i}ᶜ := by
  classical
  letI := Fintype.ofFinite κ
  have he (s : Finset κ) : AlgebraicSet {x | ∀ i ∈ s, F x i}ᶜ := by
    induction s using Finset.induction_on with
    | empty => simpa using (algebraic_empty (ι := ι))
    | @insert a s _ ih =>
      convert (h a).union ih using 1
      ext x
      simp
      tauto
  simpa using he Finset.univ

theorem ev_poly {p : (ι → ℂ) → Point}
    (hp : ∀ j, PolyOn id (fun x ↦ p x j)) (a : W) :
    PolyOn id (fun x ↦ ev (p x) a) := by
  induction a using Multiset.induction_on with
  | empty => exact .const _ _
  | @cons i a ih =>
    simp only [ev_cons]
    exact (hp i).mul ih

theorem point_poly {p : (ι → ℂ) → Point} (hp : ∀ j, PolyOn id (fun x ↦ p x j))
    (k) (a : W) : PolyOn id (fun x ↦ point (p x) k a) := by
  by_cases ha : a.card = k
  · simp only [point_at _ ha];exact ev_poly hp a
  simp only [point_support _ _ _ ha]
  exact .const _ _

namespace LineVar
variable {m q : ℕ}

def posn (x : Vec m) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | j+2 => if h : j < m then x ⟨j,h⟩ else (j:ℂ)+2

def pt (x : Vec m) : ℕ → Point
  | 0 => axis 1
  | j+1 => axis 0 + posn x j • axis 1

theorem active (x : Vec m) (i) : Active 2 (pt x i) := by
  cases i
  · exact axis_active (by decide)
  exact (axis_active (by decide : 0 < 2)).add
    ((axis_active (by decide : 1 < 2)).smul _)

theorem nz (x : Vec m) (i) : pt x i ≠ 0 := by
  cases i
  · exact axis_ne _
  intro h
  simpa [pt,axis] using congrFun h 0

theorem poly (m i j) : PolyOn id (fun x : Vec m ↦ pt x i j) := by
  cases i with
  | zero => exact .const _ _
  | succ i =>
    have h : PolyOn id (fun x : Vec m ↦ posn x i) := by
      match i with
      | 0 => exact .const _ _
      | 1 => exact .const _ _
      | i+2 =>
        by_cases hi : i < m
        · simp only [posn,dif_pos hi];exact PolyOn.coord id _
        simp only [posn,dif_neg hi];exact .const _ _
    exact (PolyOn.const _ _).add (h.mul (.const _ _))

def good (m q : ℕ) := {x : Vec m | Distinct (fun i : Fin q ↦ pt x i.val)}

theorem sample (m q) : (good m q).Nonempty := by
  let x : Vec m := fun i ↦ (i.val:ℂ)+2
  have h : pt x = Line.pt 0 := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have hh : posn x i = (Line.t 0 i : ℂ) := by
        match i with
        | 0 => simp [posn,Line.t]
        | 1 => simp [posn,Line.t]
        | i+2 =>
          simp only [posn,Line.t,x]
          split <;> push_cast <;> ring
      simp only [pt,Line.pt,hh]
  refine ⟨x,?_⟩
  rw [good,Set.mem_setOf_eq,h]
  exact Line.distinct _ _

theorem good_open (m q : ℕ) : AlgebraicSet (good m q)ᶜ := by
  have h : good m q = {x : Vec m | ∀ i j : Fin q, i ≠ j →
      ∃ a b, pt x i.val a * pt x j.val b ≠ pt x i.val b * pt x j.val a} := by
    ext x
    exact ⟨fun (h : Distinct _) ↦ h.apart,fun h ↦ ⟨fun _ ↦ nz _ _,h⟩⟩
  rw [h]
  apply open_all
  intro i
  apply open_all
  intro j
  by_cases h : i = j
  · simp [h,algebraic_empty]
  simp only [Set.compl_setOf, h,not_false_eq_true,true_implies,not_exists,ne_eq,not_not]
  apply algebraic_forall
  intro a
  apply algebraic_forall
  intro b
  exact algebraic_equation ((poly _ _ _).mul (poly _ _ _)) ((poly _ _ _).mul (poly _ _ _))

theorem apart {x : Vec m} (hx : x ∈ good m n) (hq : q ≤ n) :
    Distinct (fun i : Fin q ↦ pt x i.val) := by
  change Distinct (fun i : Fin n ↦ pt x i.val) at hx
  exact ⟨fun _ ↦ nz _ _,fun i j h ↦ hx.apart (Fin.castLE hq i) (Fin.castLE hq j)
    (fun e ↦ h (Fin.ext (congrArg (fun k : Fin n ↦ k.val) e)))⟩

theorem rigid {s t : Vec m} {A : Subst n} (hq : m+3 ≤ q)
    (hl : ∀ i : Fin q, ∃ c : ℂ, c ≠ 0 ∧ act A (pt t i.val) = c • pt s i.val) :
    s = t := by
  obtain ⟨a,ha,h0⟩ := hl ⟨0,by omega⟩
  obtain ⟨b,_,h1⟩ := hl ⟨1,by omega⟩
  obtain ⟨c,_,h2⟩ := hl ⟨2,by omega⟩
  change act A (axis 1) = a • axis 1 at h0
  simp [pt,posn] at h1 h2
  rw [act_add,h1,h0] at h2
  have he : b = c := by simpa [axis] using congrFun h2 0
  have hf : a = c := by simpa [axis] using congrFun h2 1
  funext i
  obtain ⟨d,_,h3⟩ := hl ⟨i.val+3,by omega⟩
  simp only [pt,posn,dif_pos i.isLt] at h3
  rw [act_add,h1,act_smul,h0] at h3
  have hg : b = d := by simpa [axis] using congrFun h3 0
  have hm := congrFun h3 1
  simp [axis,← hg,he,← hf,mul_comm] at hm
  exact (hm.resolve_right ha).symm
end LineVar

theorem vary_join {P : Set (ι → ℂ)} {R : System} {p : (ι → ℂ) → ℕ → Point}
    (hle : d ≤ lastDegree H)
    (hv : ∀ x ∈ P, Valid H (extend H R d (p x)))
    (hp : ∀ i j, PolyOn id (fun x ↦ p x i j)) :
    Vary H P (fun x ↦ extend H R d (p x)) := by
  intro k hk he
  rcases le_or_gt k d with h|h
  · apply fixed hv hk he
    intro x y
    rw [initial hle h,initial hle h]
  refine ⟨fun x i ↦ point (p x i.val) k,fun i ↦ point_poly (p := fun x ↦ p x i.val) (hp _)
    _,fun x _ ↦ (later he h).symm⟩

/-- Varying m points in addition to a fixed projective frame gives m
parameters whenever the line is available at the preceding degree. -/
theorem line_rank {m : ℕ} (ha : Admissible H) (hd : 0 < d) (he : d < lastDegree H)
    (hn : 2 ≤ embDim H) (hm : d+1 ≤ coeff H d)
    (hq : m+3 ≤ coeff H (d+1)) (ht : coeff H (d+1) ≤ d+1) : ModalityAtLeast H m := by
  let P := LineVar.good m (coeff H (d+1))
  let R := fun s : Vec m ↦ join H (lex H) d (LineVar.pt s)
  let S := fun s : Vec m ↦ extend H (lex H) d (LineVar.pt s)
  have hl (s) (hs : s ∈ P) : Layered H (lastDegree H) (R s) := by
    refine join_layered ha hd ht (lex_layered ha _) _ (fun i _ ↦ ?_) ?_
    · rw [← binary_monomials] at hm
      exact in_box (lex_cover hd hm) (point_support _ _) ((LineVar.active s i).bound _)
    intro k q hk hq
    exact ⟨_,rfl,(LineVar.apart hs hq).full (by rw [Fintype.card_fin];omega)⟩
  have hv (s) (hs : s ∈ P) : Valid H (S s) := (hl s hs).valid ha.wellFormed
  have hr (s : P) : S s 1 = plain (Lex.box (embDim H) 1) :=
    (initial (p := LineVar.pt s.val) (R := lex H) he.le hd).trans (lex_first H)
  have hu (s : P) (B : Model H (S s)) := (hl s s.property).letters (hr s) B
  have hp (s) : S s (d+1) = points (LineVar.pt s) (d+1) (coeff H (d+1)) :=
    later (by omega) (by omega)
  have ho : AlgebraicSet Pᶜ := LineVar.good_open _ _
  have hc : ConstructibleSet P := by simpa using ho.constructible.compl
  have hdim : natDim m ≤ affineDim P := by
    rw [Quad.dim_of_algebraic_compl ho (LineVar.sample _ _),Fintype.card_fin]
  let F := fun (s : P) (i : Fin (coeff H (d+1))) ↦ LineVar.pt s.val i.val
  refine labeled_rank hc hv (vary_join he.le hv (LineVar.poly m)) hdim hr hu F
    (fun s i ↦ (LineVar.active s.val i.val).mono hn) F ?_
    (fun _ _ _ _ _ _ _ h ↦ Subtype.ext (LineVar.rigid hq h))
  intro s t B C u A hA i
  have hl' := (LineVar.apart s.property le_rfl).full (k := d) (by simp [ht])
  apply Arrow.match_point hA (hv s s.property) (hr t) (hu _ B) (hu _ C) (hp s)
    hl' (LineVar.apart s.property le_rfl).nonzero
    ((LineVar.active t.val i.val).mono hn) (LineVar.nz _ _)
  rw [hp]
  exact ⟨i,rfl⟩
end HilbertModality.Rows
