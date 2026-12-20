import HilbertModality.CubicPatchProjection

/-! Two-parameter lower bounds for small cubic layers in four variables. -/
noncomputable section
namespace HilbertModality.Rows.CubicPatch
open Module Fibers TopLayer Lex Gap
variable {H : HF} {t : ℕ} {A : Subst 4}

theorem enumerate (s : Finset W) (h : s.card = t) :
    ∃ f : Fin t → W, Function.Injective f ∧ ∀ i, f i ∈ s := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = t by
    rw [Fintype.card_coe,h])).symm
  exact ⟨fun i ↦ (e i).val,fun _ _ he ↦ e.injective (Subtype.ext he),fun _ ↦ (e _).property⟩

theorem nine (h : TopShape H) (hb : coeff H 3 = 9) : ModalityAtLeast H 2 := by
  obtain ⟨w,hi,hw⟩ := enumerate (seg 3 9) (seg_card _ _ (by omega))
  have hs (i) := seg_bounded (by rw [Nat.multichoose_eq];decide : 9 ≤ Nat.multichoose 3 3) (hw i)
  let D := Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1.val ≠ 2 ∨ p.2.val = 2)
  apply lower h hs (by rw [hb];exact hw) hi D (by unfold D;decide)
  intro s t B C u A hA i j hij
  simp [D] at hij
  have hj : j.val < 2 := by omega
  rw [hij.1]
  apply (change h hs s).axis_zero (change h hs t) hA (by decide : 0 < 3)
  · intro p hp
    rw [initialRows.at_level h.len.ge] at hp
    exact lex_miss hp (missing (by decide : 0 < 3) (by decide)
      (by rw [hb];decide))
  rw [initialRows.at_level h.len.ge,point_axis]
  exact lex_cover (H := H) (n := 2) (k := 3) (by decide) (by rw [hb];decide)
    (delta_mem (axis_box _ hj))

theorem wide (h : TopShape H) (hb : 10 ≤ coeff H 3) (i j : Fin 3)
    (hz : ∀ (w : Fin 10 → W), (∀ i, w i ∈ box 3 3) →
      Motion.Changes H Set.univ (system H w)
        (fun _ _ (A : Subst 4) ↦ A i.val (j.castLE (by decide)) = 0)) :
    ModalityAtLeast H 2 := by
  obtain ⟨w,hi,hw⟩ := enumerate (box 3 3) (show (box 3 3).card = 10 by
    rw [← Fintype.card_coe,box_count];rfl)
  have hs (i) : w i ∈ seg 3 (coeff H 3) := by
    apply seg_mono 3 hb
    rw [show 10 = monomialCount 3 3 from rfl,seg_full (by decide)]
    exact hw i
  let D := Finset.univ.erase (i,j)
  apply lower h hw hs hi D (by
    unfold D;rw [Finset.card_erase_of_mem (Finset.mem_univ _)];decide)
  intro s t B C u A hA l m hl
  have he : (l,m) = (i,j) := by simpa [D] using hl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hz w hw s t B C u A hA

theorem second (i : ℕ) (hi : i = 7 ∨ i = 8) :
    (3 ::ₘ {0}) ∈ seg 2 i ∧ (3 ::ₘ {2}) ∉ seg 2 i := by
  have hb : base 1 i = 3 := base_eq
    (by rw [Nat.multichoose_eq];rcases hi with rfl|rfl <;> decide)
    (by rw [Nat.multichoose_eq];rcases hi with rfl|rfl <;> decide)
  have hr : rem 1 i = i-6 := by rw [rem,hb,Nat.multichoose_eq];rfl
  have hu : seg 1 (i-6) = box (i-6) 1 := by
    have he : monomialCount (i-6) 1 = i-6 := by simp [monomialCount]
    simpa only [he] using seg_full (n := i-6) (by decide : 0 < 1)
  rw [seg,hb,hr,hu,Finset.mem_union,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  refine ⟨.inr ⟨{0},mem_box.mpr (by simp;omega),rfl⟩,?_⟩
  rintro (ha|⟨w,hw,he⟩)
  · exact (lt_irrefl 3) ((mem_box.mp ha).2 3 (by simp))
  have he' : w = {2} := (Multiset.cons_inj_right _).mp he
  subst w
  have := (mem_box.mp hw).2 2 (by simp)
  omega

theorem third : (3 ::ₘ 0 ::ₘ {0}) ∈ seg 3 15 ∧ (3 ::ₘ 2 ::ₘ {2}) ∉ seg 3 15 := by
  have hb : base 2 15 = 3 :=
    base_eq (by rw [Nat.multichoose_eq];decide) (by rw [Nat.multichoose_eq];decide)
  have hr : rem 2 15 = 5 := by rw [rem,hb,Nat.multichoose_eq];rfl
  rw [seg,hb,hr,Finset.mem_union,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  have hx : pure 0 2 ∈ seg 2 5 := by
    apply seg_mono _ (show monomialCount 1 2 ≤ 5 by decide)
    rw [seg_full (by decide)]
    exact axis_box _ (by decide)
  refine ⟨.inr ⟨_,hx,rfl⟩,?_⟩
  rintro (ha|⟨w,hw,he⟩)
  · exact (lt_irrefl 3) ((mem_box.mp ha).2 3 (by simp))
  have he' : w = 2 ::ₘ {2} := (Multiset.cons_inj_right _).mp he
  subst w
  exact missing (H := [1,3,5]) (by decide : 0 < 3) (by decide : 0 < 2) (by decide) hw

theorem cube (ha : ∀ j : Fin 4, j.val < 3 → A 3 j = 0) :
    pull A (3 ::ₘ 2 ::ₘ {2}) (delta (3 ::ₘ 0 ::ₘ {0})) = A 3 3 * (A 2 0)^2 := by
  rw [pull_cons,Finset.sum_eq_single_of_mem (3 : Fin 4) (Finset.mem_univ _)]
  · have he : (fun a ↦ delta (3 ::ₘ 0 ::ₘ {0}) ((3 : Fin 4).val ::ₘ a)) =
        point (axis 0) 2 := by
      rw [point_axis]
      funext a
      change delta (3 ::ₘ 0 ::ₘ {0}) (3 ::ₘ a) = delta (0 ::ₘ {0}) a
      simp [delta]
    rw [he,smul_eq_mul,pull_point _ _ (by simp)]
    change _ * ev (act A (axis (0 : Fin 4).val)) (pure 2 2) = _
    rw [ev_pure,act_axis]
  intro j _ hj
  rw [ha j (by have : j.val ≠ 3 := fun e ↦ hj (Fin.ext e);omega),zero_smul]

theorem middle (h : TopShape H) (hb : 10 ≤ coeff H 3)
    (hc : coeff H 2 = 7 ∨ coeff H 2 = 8 ∨ coeff H 3 = 15) : ModalityAtLeast H 2 := by
  apply wide h hb 2 0
  intro w hw s t B C u A hA
  have h3 := nz h hw hA
  by_cases hh : coeff H 2 = 7 ∨ coeff H 2 = 8
  · have ht := second _ hh
    have hl := initialRows.at_level (show 2 ≤ lastDegree H by rw [h.len];decide)
    have hz := (change h hw s).constraint (change h hw t) hA (by decide : 0 < 2)
      (by simp : (3 ::ₘ {2} : W).card = 2)
      (fun _ hp ↦ lex_miss (hl ▸ hp) ht.2)
      (hl.symm ▸ (show delta (3 ::ₘ {0}) ∈ lex H 2 from delta_mem ht.1))
    erw [pull_pair (sub A) 3 2 (by decide : (3:Fin 4) ≠ 0),transverse h hw hA 0 (by decide),
      zero_mul,add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left h3
  have hl := initialRows.at_level h.len.ge
  have ht : (3 ::ₘ 0 ::ₘ {0}) ∈ seg 3 (coeff H 3) ∧
      (3 ::ₘ 2 ::ₘ {2}) ∉ seg 3 (coeff H 3) := by rw [show coeff H 3 = 15 by omega];exact third
  have hz := (change h hw s).constraint (change h hw t) hA (by decide : 0 < 3)
    (by simp : (3 ::ₘ 2 ::ₘ {2} : W).card = 3)
    (fun _ hp ↦ lex_miss (hl ▸ hp) ht.2)
    (hl.symm ▸ (show delta (3 ::ₘ 0 ::ₘ {0}) ∈ lex H 3 from delta_mem ht.1))
  rw [cube (transverse h hw hA)] at hz
  exact not_ne_iff.mp fun he ↦ mul_ne_zero h3 (pow_ne_zero 2 he) hz
end HilbertModality.Rows.CubicPatch
