import HilbertModality.LabeledCover
import HilbertModality.GapPencil

/-! A free part beside a fixed set of points with three collinear marks. -/
noncomputable section
namespace HilbertModality.Rows.Cut
open Module Fibers TopLayer Lex
variable {H : HF} {r n d : ℕ} {q t : ℕ}

structure Shape (H : HF) (n d q t : ℕ) : Prop where
  adm : Admissible H
  depth : 2 ≤ d
  len : d < lastDegree H
  pos : 2 ≤ n
  upper : n ≤ embDim H
  space : monomialCount n (d-1) ≤ coeff H (d-1)
  marked : 3 ≤ q
  tail : q ≤ d+1
  rank : coeff H d = q+t
  after : coeff H (d+1) = q
  bound : q+t ≤ monomialCount n d

def family (q : ℕ) (x : Coeff n d t) : Fin q ⊕ Fin t → Row :=
  Sum.elim (fun i ↦ point (Line.pt 0 i.val) d) (free x)

def good (n d q t : ℕ) := {x : Coeff n d t | Full d (family q x)}

def data (H : HF) (q : ℕ) (x : Coeff n d t) :=
  extend H (place (lex H) d (Set.range (family q x))) d (Line.pt 0)

theorem bound (hn : 2 ≤ n) (x : Coeff n d t) (i : Fin q ⊕ Fin t) :
    Supported d (family q x i) ∧ Bounded n (family q x i) := by
  rcases i with i|i
  · exact ⟨point_support _ _,((Line.active 0 i.val).mono hn).bound _⟩
  exact free_hom x i

theorem poly (i : Fin q ⊕ Fin t) (a : W) : PolyOn id (fun x : Coeff n d t ↦ family q x i a) := by
  rcases i with i|i
  · exact PolyOn.const id _
  exact free_poly _ _

theorem locus (n d q t) : ConstructibleSet (good n d q t) := by
  simpa [good] using (full_open (poly (n := n) (d := d) (q := q) (t := t)) d).constructible.compl

section
variable (h : Shape H n d q t)
include h

theorem dim : affineDim (good n d q t) = natDim (t * monomialCount n d) := by
  have hh := (Line.distinct 0 q).full (by rw [Fintype.card_fin];exact h.tail)
  have hx : (good n d q t).Nonempty :=
    complete_rows hh (fun i ↦ ((Line.active 0 i.val).mono h.pos).bound _) h.bound
  rw [good,Quad.dim_of_algebraic_compl (full_open poly d) hx,Fintype.card_prod,
    Fintype.card_fin,box_count]

theorem at_d (x : Coeff n d t) : data H q x d = Set.range (family q x) := by
  rw [data,initial h.len.le le_rfl,place,if_pos rfl]

theorem low (x : Coeff n d t) : data H q x 1 = plain (box (embDim H) 1) := by
  have := h.depth
  rw [data,initial h.len.le (by omega),place,if_neg (by omega),lex_first]

theorem high (x : Coeff n d t) : data H q x (d+1) = points (Line.pt 0) (d+1) q := by
  rw [data,later h.len (by omega),h.after]

end

section
variable (h : Shape H n d q t)
include h

theorem layered {x : Coeff n d t} (hx : x ∈ good n d q t) :
    Layered H (lastDegree H)
      (join H (place (lex H) d (Set.range (family q x))) d (Line.pt 0)) := by
  have hd := h.depth
  have ht := h.after.trans_le h.tail
  apply join_layered h.adm (by omega) ht
  · apply lex_insert h.adm hd h.space _ (by
      rintro _ ⟨i,rfl⟩;exact bound h.pos x i)
    exact sized _ (by simp [h.rank]) hx
  · intro i hi
    rw [h.after] at hi
    rw [hull,place,if_pos rfl]
    exact Submodule.subset_span ⟨.inl ⟨i,hi⟩,rfl⟩
  intro k l hk hl
  exact ⟨_,rfl,(Line.distinct 0 l).full (by rw [Fintype.card_fin];omega)⟩

theorem valid {x : Coeff n d t} (hx : x ∈ good n d q t) : Valid H (data H q x) :=
  (layered h hx).valid h.adm.wellFormed

theorem variation : Vary H (good n d q t) (data H q) := by
  intro k hk he
  by_cases hc : k = d
  · subst k
    exact Listable.range (family q) (by simp [h.rank]) poly (fun x _ ↦ (at_d h x).symm)
  apply fixed (fun x ↦ valid h) hk he
  intro x y
  rcases le_or_gt k d with hlu|hlu
  · rw [data,initial h.len.le hlu,data,initial h.len.le hlu,place,if_neg hc,place,if_neg hc]
  rw [data,later he hlu,data,later he hlu]

end

abbrev Slots (n q t : ℕ) := (Fin n × Fin (n-2)) ⊕ (Fin t × (Fin q ⊕ Fin t))

def matrix (z : Slots n q t → ℂ) : Subst n := fun i j ↦
  if h : i < n then
    if g : j.val < 2 then axis j.val i
    else z (.inl (⟨i,h⟩,⟨j.val-2,by omega⟩))
  else 0

def realize (y : Coeff n d t) (z : Slots n q t → ℂ) : Coeff n d t :=
  fun a ↦ ∑ j, z (.inr (a.1,j)) * pull (matrix z) a.2.val (family q y j)

theorem image_dim (y : Coeff n d t) (q) :
    affineDim (realize (q := q) y '' Set.univ) ≤ natDim (n*(n-2) + t*(q+t)) := by
  have hm (i : ℕ) (j : Fin n) : PolyOn id fun z : Slots n q t → ℂ ↦ matrix z i j := by
    by_cases h : i < n
    · by_cases hh : j.val < 2
      · simp only [matrix,dif_pos h,dif_pos hh];exact PolyOn.const _ _
      simp only [matrix,dif_pos h,dif_neg hh];exact PolyOn.coord id _
    simp only [matrix,dif_neg h];exact PolyOn.const _ _
  have hp (a) : PolyOn id fun z : Slots n q t → ℂ ↦ realize y z a := by
    exact PolyOn.sum (f := fun z j ↦ z (.inr (a.1,j)) *
      pull (matrix z) a.2.val (family q y j)) (fun i ↦
        (PolyOn.coord _ _).mul (pull_poly hm _ _))
  refine (affineDim_polynomial_image _ hp).trans_eq ?_
  rw [Extra.univ_dim]
  simp [Slots]

theorem pack {m : ℕ} (hu : n ≤ m) {A : Mat m m} {c : ℂ} (hc : c ≠ 0)
    (hh : ∀ i < 2, act (sub A) (axis i) = c • axis i)
    (f : Fin t → Fin q ⊕ Fin t → ℂ) :
    ∃ z : Slots n q t → ℂ, (∀ i j, z (.inr (i,j)) = f i j) ∧
      sub (part hu A) = (fun i ↦ c • matrix z i) := by
  let z : Slots n q t → ℂ := Sum.elim (fun p ↦
    (part hu A) (p.1,⟨p.2.val+2,by omega⟩) / c) (fun p ↦ f p.1 p.2)
  refine ⟨z,fun _ _ ↦ rfl,?_⟩
  funext i j
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hi : i < n
  · rw [matrix,dif_pos hi]
    by_cases hj : j.val < 2
    · rw [dif_pos hj]
      have ha := congrFun (hh j.val hj) i
      rw [← show (j.castLE hu).val = j.val from rfl,act_axis,Pi.smul_apply,smul_eq_mul] at ha
      simpa [sub,hi,part,hi.trans_le hu] using ha
    rw [dif_neg hj,sub,dif_pos hi]
    dsimp [z]
    rw [mul_div_cancel₀ _ hc]
    congr 2
    exact Fin.ext (by dsimp;omega)
  simp [sub,matrix,hi]

variable (h : Shape H n d q t)
include h

theorem lower (hg : n*(n-2) + r ≤ t * (monomialCount n d - (q+t))) :
    ModalityAtLeast H r := by
  let P := good n d q t
  let F := fun (_ : P) (i : Fin q) ↦ Line.pt 0 i.val
  have ha (i) := (Line.active 0 i).mono (h.pos.trans h.upper)
  have hl (s : P) (B : Model H (data H q s.val)) :=
    (layered h s.property).letters (low h s.val) B
  refine labeled_cover (P := P) (locus _ _ _ _) (fun x ↦ valid h) (variation h)
    (k := n*(n-2) + t*(q+t)) ?_ (fun s ↦ low h s.val) hl F (fun _ _ ↦ ha _) F ?_
    (fun y ↦ realize (q := q) y.val '' Set.univ) (fun y ↦ image_dim y.val q) ?_
  · rw [dim h,natDim_le_natDim]
    rw [Nat.mul_sub t] at hg
    have := Nat.mul_le_mul_left t h.bound
    omega
  · intro s t B C u A hA i
    have hp := (Line.distinct 0 q).full (by rw [Fintype.card_fin];exact h.tail)
    apply Arrow.match_point hA (valid h s.property) (low h t.val) (hl _ B) (hl _ C) (high h s.val)
      hp (fun _ ↦ Line.nonzero _ _) (ha _) (Line.nonzero _ _)
    rw [high h]
    exact ⟨i,rfl⟩
  intro x y B C u A hA hm
  obtain ⟨c,hc,hc'⟩ := Gap.rigid (A := sub A) (fun i ↦ hm (i.castLE h.marked))
  have ht := h.depth
  have hmem (i) : free x.val i ∈ reads (data H q x.val) := by
    apply read (k := d) (by omega)
    rw [at_d h]
    exact ⟨.inr i,rfl⟩
  choose b hb using fun i ↦ Arrow.coefficients hA (valid h y.property)
    (by omega : 0 < d) (at_d h y.val) (hmem i) (free_hom x.val i).1
  obtain ⟨z,hz,hz'⟩ := pack h.upper hc hc' (fun i j ↦ b i j * c^d)
  refine ⟨z,Set.mem_univ _,?_⟩
  funext p
  obtain ⟨i,a⟩ := p
  have hw := mem_box.mp a.property
  rw [← free_at x.val i a,hb i a.val hw.1,realize]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [restrict_pull A h.upper _ hw.2 _ (bound h.pos y.val j).2,hz]
  change _ = _ * pull (sub (part h.upper A)) _ _
  rw [hz',pull_smul,hw.1,smul_eq_mul,mul_assoc]
end HilbertModality.Rows.Cut
