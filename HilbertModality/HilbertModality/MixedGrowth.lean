import HilbertModality.RadialMarkers

/-! The cubic and quartic cases with at least two continuing binary directions. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {D : ℂ →+ ℂ} {b : ℕ} {a : Vec 2} {q : ℕ}

theorem growing (ha : Admissible H) (h : Profile H 4 q) (hq : q ≤ 5)
    (hc : coeff H 5 ≤ 4) : ModalityAtLeast H 2 := by
  have fit (a) (hd : a ∈ domain 2) :
      Fits H 4 q (nodes a) (radial 4 (nodes a)) :=
    pencil_fits h (by decide) (unique hd (by decide)) _ _
  have hs (a) (hd : a ∈ domain 2) :=
    labels (fit _ hd) ha hq rfl (hc.trans (by decide)) (fun _ hi ↦ radial_zero
      (hi.trans_le hc)) 0
  apply Tangent.lower (domain_set 2) (fun a hd ↦ (hs a hd).valid)
  · apply Tangent.vary (fun _ hk he ↦ listing h (radial_poly 4) hk he) Fork.points_poly
    exact fun _ _ ↦ .const _ _
  intro a hd D hD A hA
  obtain ⟨hn,-⟩ := locks (fit a hd) (by decide) (hs a hd) hD hA
  have hr := close hD (deck_flat (by decide) (hs a hd) hA)
    (fun i hi ↦ hn _ (by omega))
  obtain ⟨_,_,_,h3,h4⟩ := mark a
  intro i
  fin_cases i
  · simpa only [h3] using hr.fixed (hn 3 (by decide))
  simpa only [h4] using hr.fixed (hn _ le_rfl)

def other (H : HF) (q : ℕ) := if height H 0 = 2*q then 0 else 1

def paint (j : ℕ) (a : Vec 2) (i : ℕ) := if i = j then a 1 else 1

theorem painted (hD : Leibniz D) (X : ℂ) (hb : 2 ≤ b)
    (ht : ∀ i, i < b → D (paint (other H q) a i) =
      ((q:ℂ)*(2*X) - height H i*X)*paint (other H q) a i) : D (a 1) = 0 := by
  have h0 := ht 0 (by omega)
  have h1 := ht 1 (by omega)
  by_cases hh : height H 0 = 2*q
  · simpa [paint,other,hh,mul_assoc,mul_left_comm,mul_comm] using h0
  simp only [paint,other,if_neg hh,one_ne_zero.symm,if_false,if_true,hD.one,mul_one]
    at h0 h1
  have he : (height H 0:ℂ) - 2*q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hh)
  have hx : X = 0 := by
    apply (mul_eq_zero.mp (show ((height H 0:ℂ) - 2*q)*X = 0 from ?_)).resolve_left he
    linear_combination h0
  simpa [hx] using h1

theorem several (ha : Admissible H) (h : Profile H 3 q) (hq : q ≤ 4)
    (hb : 2 ≤ coeff H 4) (hc : coeff H 4 ≤ 3) : ModalityAtLeast H 2 := by
  have fit (a) (hd : a ∈ domain 2) :
      Fits H 3 q (nodes a) (radial 3 (nodes a)) :=
    pencil_fits h (by decide) (unique hd (by decide)) _ _
  have hs (a) (hd : a ∈ domain 2) :=
    labels (fit _ hd) ha hq rfl (hc.trans (by decide)) (fun _ hi ↦ radial_zero
      (hi.trans_le hc)) (paint (other H q) a)
  apply Tangent.lower (domain_set 2) (fun a hd ↦ (hs a hd).valid)
  · apply Tangent.vary (fun _ hk he ↦ listing h (radial_poly 3) hk he) Fork.points_poly
    intro i w
    simp only [label,paint,Pi.smul_apply,smul_eq_mul]
    split
    · exact (PolyOn.coord id _).mul (.const _ _)
    exact .const _ _
  intro a hd D hD A hA
  obtain ⟨hn,he⟩ := locks (fit a hd) (by decide) (hs a hd) hD hA
  have hr := close hD (deck_flat (by decide) (hs a hd) hA)
    (fun i hi ↦ hn _ (by omega))
  have hz : lin A 2 2 = 2*lin A 0 0 := by
    rw [hr.xy] at he
    push_cast at he
    linear_combination -he
  intro i
  fin_cases i
  · simpa only [(mark a).2.2.2.1] using hr.fixed (hn _ le_rfl)
  apply painted (H := H) (q := q) hD (lin A 0 0) hb
  intro i hi
  simpa [hr.xy,hz] using (label_test (fit _ hd) (by decide) (hs a hd) hD hA hi).2

theorem four (ha : Admissible H) (h : Profile H 3 q) (hq : q ≤ 4)
    (hc : coeff H 4 = 4) : ModalityAtLeast H 2 := by
  have fit (a) (hd : a ∈ domain 2) :
      Fits H 3 q (nodes a) (pencil 0 0) :=
    pencil_fits h (by decide) (unique hd (by decide)) _ _
  have hs (a) (hd : a ∈ domain 2) :=
    labels (fit _ hd) ha hq hc le_rfl (fun _ _ ↦ by simp [pencil,cross]) (paint 1 a)
  apply Tangent.lower (domain_set 2) (fun a hd ↦ (hs a hd).valid)
  · apply Tangent.vary (fun _ hk he ↦ listing h (G := fun _ ↦ pencil 0 0)
      (fun _ _ ↦ .const _ _) hk he) Fork.points_poly
    intro i w
    simp only [label,paint,Pi.smul_apply,smul_eq_mul]
    split
    · exact (PolyOn.coord id _).mul (.const _ _)
    exact .const _ _
  intro a hd D hD A hA
  have ht := hs a hd
  have he (i) (hi : i < 4) := label_test (fit a hd) (by decide) ht hD hA hi
  have hr := close hD (deck_flat (by decide) ht hA)
    (fun i hi ↦ (he i (by omega)).1)
  intro i
  fin_cases i
  · simpa only [(mark a).2.2.2.1] using hr.fixed (he 3 (by decide)).1
  have h0 := (he 0 (by decide)).2
  have h1 := (he 1 (by decide)).2
  have h3 := (he 3 (by decide)).2
  simp [paint,hD.one,hr.xy] at h0 h1 h3
  have hz : (((height H 0:ℂ)-height H 3)*lin A 0 0) = 0 := by
    linear_combination h0 - h3
  rcases mul_eq_zero.mp hz with e|e
  · have hh : height H 0 = height H 3 := by exact_mod_cast sub_eq_zero.mp e
    have hu := le_height (show 0 < coeff H (height H 1) from
      Nat.zero_lt_of_lt (ht.index (by decide : 1 < 4)))
    have hv := le_height (show 1 < coeff H (height H 3) from
      lt_trans (by decide : 1 < 3) (ht.index (by decide : 3 < 4)))
    simpa [show height H 1 = height H 0 by omega,h0.symm] using h1
  simpa [e,show (q:ℂ)*lin A 2 2 = 0 by simpa [e] using h0.symm] using h1

theorem cubic (ha : Admissible H) (h : Profile H 3 q) (hq : q ≤ 4)
    (hb : 2 ≤ coeff H 4) (hc : coeff H 4 ≤ 4) : ModalityAtLeast H 2 := by
  rcases hc.eq_or_lt with he|he
  · exact four ha h hq he
  exact several ha h hq hb (by omega)
end HilbertModality.Rows.Tangent.Strand.Panel
