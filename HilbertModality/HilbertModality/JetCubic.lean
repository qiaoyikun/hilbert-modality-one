import HilbertModality.JetBinary

/-! Cubic jets with a quadratic initial term and the upper bound for (1,4,9,16). -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial

theorem binary_cubic {p : Poly 2} (hp : p ∈ B 3) :
    ∃ a c r, Ternary.Bit a ∧ Ternary.Bit c ∧ Same 4 p r ∧ r - trip a 0 c 0 ∈ B 4 := by
  let P : ℂ → ℂ → ℂ → ℂ → Prop :=
    fun a b c d ↦ ∃ r, Same 4 p r ∧ r - trip a b c d ∈ B 4
  obtain ⟨a,b,c,d,h⟩ := degree3' hp
  suffices hh : ∃ i j, Ternary.Bit i ∧ Ternary.Bit j ∧ P i 0 j 0 by
    obtain ⟨i,j,hi,hj,r,hs,hr⟩ := hh
    exact ⟨i,j,r,hi,hj,hs,hr⟩
  refine Ternary.reduce_binary_cubic P ?_ ?_ ?_ (a := a) (b := b) (c := c) (d := d)
    ⟨p,.refl _,h⟩
  · rintro a b c d ⟨r,hh,hr⟩
    refine ⟨_,hh.trans (Same.map _ flip),act hr flip ?_⟩
    simp only [trip,map_add,map_mul,mapC,map_ofNat,map_pow,sub_X,sub_Y]
    ring
  · rintro a b c d ⟨r,hh,hr⟩ t ht
    refine ⟨_,hh.trans (Same.map _ (scale ht)),act hr (scale ht) ?_⟩
    simp only [trip,map_add,map_mul,mapC,map_ofNat,map_pow,sub_X,sub_Y]
    ring
  · rintro a b c d ⟨r,hh,hr⟩ t
    refine ⟨_,hh.trans (Same.map _ (shear t)),act hr (shear t) ?_⟩
    simp only [trip,map_add,map_mul,mapC,map_ofNat,map_pow,sub_X,sub_Y]
    ring

theorem binary_three : Lines 2 3 (· ∈ B 3) := by
  refine ⟨Bool × Bool,inferInstance,fun i ↦ trip (Conics.bit i.1) 0 (Conics.bit i.2) 0,
    fun _ ↦ 0,fun p hp ↦ ?_⟩
  obtain ⟨a,c,r,ha,hc,h,hr⟩ := binary_cubic hp
  obtain ⟨i,rfl⟩ := part a ha
  obtain ⟨j,rfl⟩ := part c hc
  refine ⟨(i,j),0,(h.shorten (show 3 ≤ 4 by decide)).trans ?_⟩
  rw [zero_smul,add_zero]
  exact same hr

theorem ternary_three : Lines 3 3 (· ∈ M 3 3) := by
  choose p q hq using PlaneCubic.linear_poly
  refine ⟨PlaneCubic.Index,inferInstance,p,q,fun r hr ↦ ?_⟩
  obtain ⟨S,hS⟩ := PlaneCubic.lift (homogeneousComponent_mem 3 r)
  obtain ⟨i,u,G,hG⟩ := PlaneCubic.classify S
  refine ⟨i,u,(same (remainder_mem_variable_power hr)).trans (evaluated G ?_)⟩
  intro x
  exact (hS _).trans ((hG x).trans (hq i u x).symm)

/-- The smooth and the singular quadratic strata are covered together,
including the stratum with a residual plane cubic. -/
theorem four_variables : ModalityAtMost [1,4,9,16] 1 := by
  have hr : finrank ℂ (Trunc [1,4,9,16]) = 35 :=
    f1_trunc_rank (H := [1,4,10,20]) (by decide)
  have hs : finrank ℂ (PlaneCubic.power [1,4,9,16] 3) = 20 :=
    PlaneCubic.rank_full (H := [1,4,10,20]) (by decide) 3
  have ht : finrank ℂ (QuotientJet (embDim [1,4,9,16]) 2) = 5 :=
    f1_trunc_rank (H := [1,4]) (by decide)
  apply upper (k := 2) rfl
  · rw [hr,ht];decide
  · rw [hs,hr];decide
  apply Lines.square (by decide)
  exact Lines.step (by decide)
    (Lines.step (by decide) (unary.shorten (by decide)) binary_three) ternary_three
end HilbertModality.Hypersurface
