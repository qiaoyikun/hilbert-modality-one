import HilbertModality.Statements

/-!
# A generator for stretched algebras

When every layer from the square on is one-dimensional, polarization gives
a square that generates the first such layer. Associativity makes the
successive powers of the same element generate all the remaining layers.
-/

noncomputable section
namespace HilbertModality

open Module

variable {d n s : ℕ}

theorem law_mul_mem {β : Law d} (x : Vec d) {t : ℕ} {y : Vec d}
    (hy : y ∈ powerFromOne β t) : β x y ∈ powerFromOne β (t + 1) :=
  Submodule.subset_span ⟨x, y, hy, rfl⟩

theorem law_pow_mem {β : Law d} (x : Vec d) {t : ℕ} {y : Vec d}
    (hy : y ∈ powerFromOne β t) (k : ℕ) :
    ((β x : Module.End ℂ (Vec d)) ^ k) y ∈ powerFromOne β (t + k) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact law_mul_mem x ih

theorem powerFromOne_succ_le (β : Law d) (t : ℕ) :
    powerFromOne β (t + 1) ≤ powerFromOne β t := by
  induction t with
  | zero => exact le_top
  | succ t ih =>
    apply Submodule.span_le.mpr
    rintro z ⟨x, y, hy, rfl⟩
    exact law_mul_mem x (ih hy)

namespace Stretched

variable {β : Law d}

private theorem exists_square (hc : ∀ u v, β u v = β v u)
    (hd : finrank ℂ (powerFromOne β 2) + 1 = finrank ℂ (powerFromOne β 1)) :
    ∃ x, β x x ∉ powerFromOne β 2 := by
  by_contra! h
  have hle : powerFromOne β 1 ≤ powerFromOne β 2 := by
    apply Submodule.span_le.mpr
    rintro z ⟨x, y, _, rfl⟩
    apply ((powerFromOne β 2).smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    have he : (2 : ℂ) • β x y = β (x + y) (x + y) - β x x - β y y := by
      rw [two_smul ℂ]
      simp only [map_add, LinearMap.add_apply, hc y x]
      abel
    rw [he]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (h _) (h _)) (h _)
  have := Submodule.finrank_mono hle
  omega

private theorem first_layer {x : Vec d} (hx : β x x ∉ powerFromOne β 2)
    (hd : finrank ℂ (powerFromOne β 2) + 1 = finrank ℂ (powerFromOne β 1)) :
    powerFromOne β 1 = Submodule.span ℂ {β x x} ⊔ powerFromOne β 2 := by
  have hz : β x x ≠ 0 := by
    intro h
    exact hx (h ▸ Submodule.zero_mem _)
  have hp := (Submodule.disjoint_span_singleton' hz).mpr hx
  rw [sup_comm]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (powerFromOne_succ_le β 1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (law_mul_mem x Submodule.mem_top))
  · have he := Submodule.finrank_sup_add_finrank_inf_eq (powerFromOne β 2)
      (Submodule.span ℂ {β x x})
    rwa [hp.eq_bot, finrank_bot, add_zero, finrank_span_singleton hz, hd] at he

theorem commute_pow (hc : ∀ u v, β u v = β v u)
    (ha : ∀ u v w, β (β u v) w = β u (β v w)) (x y z : Vec d) (k : ℕ) :
    β y (((β x : Module.End ℂ (Vec d)) ^ k) z) =
      ((β x : Module.End ℂ (Vec d)) ^ k) (β y z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ha, hc y x, ha, ih]

private theorem all_layers (hc : ∀ u v, β u v = β v u)
    (ha : ∀ u v w, β (β u v) w = β u (β v w)) {x : Vec d}
    (h : powerFromOne β 1 = Submodule.span ℂ {β x x} ⊔ powerFromOne β 2)
    (k : ℕ) : powerFromOne β (k + 1) ≤
      Submodule.span ℂ {((β x : Module.End ℂ (Vec d)) ^ (k + 1)) x} ⊔ powerFromOne β (k + 2) := by
  induction k with
  | zero => simpa only [pow_one] using h.le
  | succ k ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨y, z, hz, rfl⟩
    obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp (ih hz)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha'
    have hyx : β y x ∈ powerFromOne β 1 := law_mul_mem y Submodule.mem_top
    obtain ⟨a', ha', b', hb', he⟩ := Submodule.mem_sup.mp (h ▸ hyx)
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp ha'
    rw [map_add, map_smul, commute_pow hc ha, ← he, map_add, map_smul, smul_add,
      smul_smul, add_assoc (_ : Vec d) _ _]
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩
    · rw [pow_succ _ (k + 1), Module.End.mul_apply]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · apply Submodule.add_mem _ _ (law_mul_mem y hb)
      apply Submodule.smul_mem
      simpa only [show 2 + (k + 1) = k + 1 + 2 by omega] using law_pow_mem x hb' (k + 1)

end Stretched

open Stretched in
theorem exists_stretched_generator {β : Law (n+s)} (hs : 1 ≤ s)
    (hc : ∀ u v, β u v = β v u) (ha : ∀ u v w, β (β u v) w = β u (β v w))
    (hz : powerFromOne β (s+1) = ⊥)
    (hd : ∀ t ≤ s + 1, finrank ℂ (powerFromOne β t) = if t = 0 then n+s else s+1-t) :
    ∃ x, LinearMap.range (β x) = powerFromOne β 1 ∧
      ((β x : Module.End ℂ (Vec (n+s))) ^ s) x ≠ 0 := by
  have hdim : finrank ℂ (powerFromOne β 2) + 1 = finrank ℂ (powerFromOne β 1) := by
    rw [hd 2 (by omega), hd 1 (by omega), if_neg (by decide), if_neg (by decide)]
    omega
  obtain ⟨x, hx⟩ := exists_square hc hdim
  have hall := all_layers hc ha (first_layer hx hdim)
  refine ⟨x, le_antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact law_mul_mem x Submodule.mem_top
  · apply Nat.decreasingInduction' (P := fun k ↦ powerFromOne β k ≤ LinearMap.range (β x))
      (n := s + 1) _ (by omega)
    · rw [hz]
      exact bot_le
    · intro k _ hpos ih
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      apply (hall i).trans
      apply sup_le _ ih
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨_, rfl⟩
  · intro hzero
    have hle : powerFromOne β s ≤
        Submodule.span ℂ {((β x : Module.End ℂ (Vec (n+s))) ^ s) x} ⊔
          powerFromOne β (s + 1) := by
      simpa only [Nat.sub_add_cancel hs, show s - 1 + 2 = s + 1 by omega] using hall (s - 1)
    simp [hzero, hz] at hle
    have he := hd s (by omega)
    rw [hle, finrank_bot, if_neg (show s ≠ 0 by omega)] at he
    omega

end HilbertModality
