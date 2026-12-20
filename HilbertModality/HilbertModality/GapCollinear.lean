import HilbertModality.LineDrop

/-! Projected corrections when at least three collinear points are marked. -/
noncomputable section
namespace HilbertModality.Rows.Gap
open Module Fibers TopLayer Lex
variable {H : HF} {r n d : ℕ} {R : System} {m z t q : ℕ} {w : Fin t → W}

def projection (w : Fin t → W) (y : Vec t) (a : Cut.Slots m 0 1 → ℂ) (j : Fin t) :=
  a (.inr (0,.inr 0)) * ∑ i, y i * pull (Cut.matrix a) (w i) (delta (w j))

theorem projection_dim (w : Fin t → W) (y : Vec t) (m : ℕ) :
    affineDim (projection (m := m) w y '' Set.univ) ≤ natDim (m*(m-2)+1) := by
  have hm (i : ℕ) (j : Fin m) : PolyOn id fun a : Cut.Slots m 0 1 → ℂ ↦ Cut.matrix a i j := by
    by_cases h : i < m
    · by_cases hh : j.val < 2
      · simp only [Cut.matrix,dif_pos h,dif_pos hh];exact PolyOn.const _ _
      simp only [Cut.matrix,dif_pos h,dif_neg hh];exact PolyOn.coord id _
    simp only [Cut.matrix,dif_neg h];exact PolyOn.const _ _
  have hp (j) : PolyOn id fun a : Cut.Slots m 0 1 → ℂ ↦ projection w y a j := by
    exact (PolyOn.coord _ _).mul (PolyOn.sum (f := fun a i ↦
      y i * pull (Cut.matrix a) (w i) (delta (w j))) (fun _ ↦
        (PolyOn.const _ _).mul (pull_poly hm _ _)))
  refine (affineDim_polynomial_image _ hp).trans_eq ?_
  rw [Extra.univ_dim]
  simp [Cut.Slots]

theorem projected (h : Family H R d r m z w) (hi : Function.Injective w)
    (hp : 2 ≤ m) {x y : Vec t}
    {B : Model H (data R d z w x)} {C : Model H (data R d z w y)}
    {u : Arrow B C} {A : Subst (embDim H)} (hu : u.Has A) {b : ℂ} (hb : b ≠ 0)
    (hh : ∀ i < 2, act A (axis i) = b • axis i) :
    x ∈ projection (m := m) w y '' Set.univ := by
  obtain ⟨F,hF⟩ := u.inv.matrix (letters h C) (letters h B)
  have hg (i) (hi : i < 2) : act (sub F) (axis i) = b⁻¹ • axis i := by
    have hv := Arrow.reverse_act hu hF (first h y)
      (axis_active (hi.trans_le (hp.trans h.upper)))
    rw [hh i hi,act_smul] at hv
    exact (inv_smul_smul₀ hb _).symm.trans (congrArg (b⁻¹ • ·) hv)
  obtain ⟨c,hc⟩ := project h hF
  obtain ⟨a,ha,ha'⟩ := Cut.pack h.upper (inv_ne_zero hb) hg
    (q := 0) (t := 1) (fun _ _ ↦ c * (b⁻¹)^r)
  refine ⟨a,Set.mem_univ _,?_⟩
  funext j
  have hd := delta_mem (h.inside j)
  have hs := (box_mem hd).2
  have hx := hc _ (h.room hd) hs
  have he : (∑ i, x i * delta (w j) (w i)) = x j := by simp [delta,hi.eq_iff]
  rw [he] at hx
  rw [hx,projection,ha,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  obtain ⟨hw,hw'⟩ := mem_box.mp (h.inside i)
  rw [restrict_pull F h.upper (w i) hw' _ hs]
  change _ = c * (y i * pull (sub (part h.upper F)) _ _)
  rw [ha',pull_smul,hw,smul_eq_mul];ring

theorem projection_rank (h : Family H R d r m z w) (hi : Function.Injective w)
    (hm : 2 ≤ m) (hq : 3 ≤ q) (ht : q ≤ r+1)
    (hr : R (r+1) = points (Line.pt 0) (r+1) q) (hg : n + (m*(m-2)+1) ≤ t) :
    ModalityAtLeast H n := by
  have hj := h.jump
  have hv : Vary H Set.univ (data R d z w) :=
    vary_data (.const h.valid) _ _ _ (p := id) (PolyOn.coord id)
  let P : Set (Vec t) := Set.univ
  let f := fun (_ : P) (i : Fin q) ↦ Line.pt 0 i.val
  have hp (j) := (Line.active 0 j).mono (hm.trans h.upper)
  refine labeled_cover (P := P) constructible_univ (fun x _ ↦ (h.bend x).valid) hv
    (k := m*(m-2)+1) ?_ (fun s ↦ first h s) (fun _ B ↦ letters h B) f
    (fun _ _ ↦ hp _) f ?_ (fun t ↦ projection (m := m) w t.val '' Set.univ)
    (fun t ↦ projection_dim _ _ _) ?_
  · rw [show P = Set.univ from rfl,Extra.univ_dim,Fintype.card_fin,natDim_le_natDim]
    exact hg
  · intro s t B C u A hA i
    have hs (x) : data R d z w x (r+1) = points (Line.pt 0) (r+1) q :=
      ((h.bend x).same (by omega) (by omega)).trans hr
    have hl := Line.distinct 0 q
    apply Arrow.match_point hA (h.bend s).valid (first h t) (letters h B) (letters h C)
      (hs s) (hl.full (by rw [Fintype.card_fin];exact ht)) hl.nonzero
      (hp _) (Line.nonzero _ _)
    change _ ∈ data R d z w t.val (r+1)
    rw [hs]
    exact ⟨i,rfl⟩
  intro s t B C u A hA hh
  obtain ⟨b,hb,hb'⟩ := rigid (A := sub A) (fun i ↦ hh (i.castLE hq))
  exact projected h hi hm hA hb hb'

theorem collinear (h : Setup H d r m) (hq : 3 ≤ coeff H (r+1))
    (hg : r+1 + (n + (m*(m-2)+1)) ≤ monomialCount m r) : ModalityAtLeast H n := by
  have hx : (box 2 r).card + (n + (m*(m-2)+1)) ≤ monomialCount m r := by
    rwa [← Fintype.card_coe,box_count,binary_monomials]
  obtain ⟨w,hw,he⟩ := outside _ hx
  have hs := shape h (fun i _ ↦ (Line.active 0 i).mono h.pos)
    (fun k q hk hq' ↦ ⟨_,rfl,(Line.distinct _ q).full
      (by rw [Fintype.card_fin];have := h.cap;omega)⟩)
  refine projection_rank ⟨hs,fun j ↦ (he j).1,fun x ↦ bend h hs
    (fun j ↦ (he j).1) ?_⟩ hw h.pos hq h.cap (after h _) le_rfl
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hc := (mem_box.mp (he j).1).1
  have hb := (Line.active 0 i).bound r (w j) (fun ha ↦ (he j).2 (mem_box.mpr ⟨hc,ha⟩))
  rw [point_at _ hc] at hb
  rw [hb,mul_zero]
end HilbertModality.Rows.Gap
