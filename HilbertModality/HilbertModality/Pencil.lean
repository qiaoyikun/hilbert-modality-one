import HilbertModality.PencilDefs

/-!
# A one-parameter pencil of laws

The products of the first two coordinate vectors with themselves give a
basis of the radical square for every parameter, including 0 and 1.
-/

noncomputable section
namespace HilbertModality.Pencil

theorem p_mem (t : ℂ) (i : Fin 4) : p t i ∈ Submodule.span ℂ {a,b} := by
  have ha : a ∈ Submodule.span ℂ {a,b} := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℂ {a,b} := Submodule.subset_span (by simp)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact Submodule.add_mem _ ha hb
  · exact Submodule.add_mem _ ha (Submodule.smul_mem _ t hb)

theorem law_mem_span (t : ℂ) (u v : Vec 6) : law t u v ∈ Submodule.span ℂ {a,b} := by
  rw [law_apply]
  exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (p_mem t i))

theorem law_zero (t : ℂ) (u v : Vec 6) (hv : v ∈ Submodule.span ℂ {a,b}) :
    law t u v = 0 := by
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hv
  rw [law_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h4 : idx i ≠ 4 := Fin.ne_of_val_ne (show i.val ≠ 4 by omega)
  have h5 : idx i ≠ 5 := Fin.ne_of_val_ne (show i.val ≠ 5 by omega)
  simp [a, b, basisVector, Pi.single_apply, h4, h5]

theorem square (t : ℂ) : powerFromOne (law t) 1 = Submodule.span ℂ {a,b} := by
  rw [powerFromOne]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,v,_,rfl⟩
    exact law_mem_span t u v
  · have h (i : Fin 4) :
        p t i ∈ Submodule.span ℂ {z | ∃ x y, y ∈ powerFromOne (law t) 0 ∧ z = law t x y} := by
      refine Submodule.subset_span ⟨basisVector (idx i), basisVector (idx i), Submodule.mem_top, ?_⟩
      rw [law_basis]
      simp [basisVector]
    exact Submodule.span_le.mpr (Set.insert_subset (h 0) (Set.singleton_subset_iff.mpr (h 1)))

theorem span_rank : Module.finrank ℂ (Submodule.span ℂ {a,b}) = 2 := by
  have h : LinearIndependent ℂ ![a,b] := by
    refine linearIndependent_fin2.mpr ⟨?_, fun c hc ↦ ?_⟩
    · intro he
      have := congrFun he 5
      simp [b, basisVector] at this
    · have := congrFun hc 4
      simp [a, b, basisVector] at this
  have he : Set.range ![a,b] = {a,b} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
      rcases hi with rfl | rfl <;> simp
    · rintro (rfl | hx)
      · exact ⟨0,rfl⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩
  rw [← he, finrank_span_eq_card h, Fintype.card_fin]

theorem cube (t : ℂ) : powerFromOne (law t) 2 = ⊥ := by
  rw [powerFromOne, square, eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,v,hv,rfl⟩
  exact law_zero t u v hv

theorem law_mem (t : ℂ) : law t ∈ X [1,4,2] := by
  refine ⟨rfl, law_comm t, ?_, cube t, ?_⟩
  · change ∀ u v w : Vec 6, law t (law t u v) w = law t u (law t v w)
    intro u v w
    rw [law_comm t _ w, law_zero t _ _ (law_mem_span t u v),
      law_zero t _ _ (law_mem_span t v w)]
  · intro r hr
    change r ≤ 2 at hr
    change Module.finrank ℂ (powerFromOne (law t) r) = _
    have hi : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp [powerFromOne, Vec]
    · rw [square, span_rank]
      rfl
    · rw [cube]
      simp

open MvPolynomial in
private theorem p_poly (i : Fin 4) (k : Fin 6) :
    ∃ q : Poly 1, ∀ x : Vec 1, p (x 0) i k = eval x q := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨C (a k), fun x ↦ (eval_C _).symm⟩
  · exact ⟨C (b k), fun x ↦ (eval_C _).symm⟩
  · exact ⟨C ((a + b) k), fun x ↦ (eval_C _).symm⟩
  · exact ⟨C (a k) + MvPolynomial.X 0 * C (b k), fun x ↦ by simp [p]⟩

open MvPolynomial in
theorem law_poly (c : LawIndex 6) :
    ∃ q : Poly 1, ∀ x : Vec 1, lawCoordinates (law (x 0)) c = eval x q := by
  obtain ⟨i,j,k⟩ := c
  choose q hq using fun r ↦ p_poly r k
  refine ⟨∑ r : Fin 4, C (basisVector i (idx r) * basisVector j (idx r)) * q r, ?_⟩
  intro x
  simp only [lawCoordinates, law_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    eval_sum, map_mul, eval_C, hq]

end HilbertModality.Pencil
