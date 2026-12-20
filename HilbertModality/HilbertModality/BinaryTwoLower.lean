import HilbertModality.BinaryDoubleRates
import HilbertModality.BinaryQuarticBounds

/-! The interval and short exceptional cases complete the complement of row B. -/
noncomputable section
namespace HilbertModality.Tower.BinaryCubic
open Module Infinitesimal Three
variable {d k s : ℕ} {B : Frame (len k s) d} {D : ℂ →+ ℂ} {l A C : ℂ}

theorem interior (hs : 4 ≤ s) (ht : s+8 ≤ 2*k) : ModalityAtLeast (row k s) 2 := by
  let r := (s+3)/2
  let n := 2*r-1
  have hr : 3 ≤ r := by unfold r;omega
  have hk : r+3 ≤ k := by unfold r;omega
  have hu : r < s := by unfold r;omega
  have hn : s < n := by unfold n r;omega
  have he : n+1 = 2*r := by unfold n;omega
  have h4 : 4 ≤ k := by omega
  have h1 : 1 ≤ s := by omega
  have h2 : 2 ≤ r := by omega
  apply lower h4 h1 h2 hn.le (PolyOn.coord id 0) (PolyOn.const id 1)
    (PolyOn.const id 0) (PolyOn.coord id 1)
  intro d B a _ _ D hD v i
  obtain ⟨hx,hl⟩ := lead h4 h1 h2 hn.le v he hu.le (by omega) (.inr rfl)
  fin_cases i
  · exact hl
  have hp := py h4 h1 h2 hn.le v r (.inr ⟨hu,hn⟩)
  have hf := next_coeff h4 h1 h2 hn.le v he hu.le hr hk (.inr rfl)
  rw [hp,hD.one,mul_zero,sub_zero,mul_one,eq_comm,neg_eq_zero] at hf
  have hb := tip h4 h1 h2 hn.le v hn (.inl rfl)
  rw [hx,hf,mul_zero,mul_zero,mul_zero,sub_zero,zero_mul] at hb
  exact hb

theorem triple {l A C : ℂ} (hk : 7 ≤ k) (he : 1+4*l ≠ 0)
    {B : Frame (len k 3) d} (v : Velocity (law B (tbl 3 5 B l 0 A C)) D) :
    D l = 0 ∧
    D A = (7-(k:ℂ))*slot B x 0 (change B (tbl 3 5 B l 0 A C) v x)*A ∧
    D C = (6-(k:ℂ))*slot B x 0 (change B (tbl 3 5 B l 0 A C) v x)*C := by
  have h4 : 4 ≤ k := by omega
  have h1 : 1 ≤ (3:ℕ) := by decide
  have h2 : 2 ≤ (3:ℕ) := by decide
  have hn : 3 ≤ (5:ℕ) := by decide
  obtain ⟨hx,hl⟩ := lead h4 h1 h2 hn v (by decide) le_rfl (by omega) (.inl (by omega))
  have hv := next_coeff h4 h1 h2 hn v (by decide) le_rfl le_rfl (by omega) (.inl (by omega))
  simp [he] at hv
  refine ⟨hl,?_,?_⟩
  · rw [edge h4 h1 h2 hn v,hx]
    push_cast
    ring
  rw [tip h4 h1 h2 hn v (by decide) (.inr ⟨by decide,hv⟩),hx]
  push_cast
  ring

theorem three (hk : 7 ≤ k) : ModalityAtLeast (row k 3) 2 := by
  let f (a : Vec 2) := (a 0-1)*((4:ℂ)⁻¹)
  have hf : PolyOn id f :=
    ((PolyOn.coord id 0).sub (.const id 1)).mul (.const id _)
  apply lower (by omega) (by decide) (by decide : 2 ≤ 3) (by decide : 3 ≤ 5)
    hf (PolyOn.const id 0) (PolyOn.coord id 1) (PolyOn.const id 1)
  intro d B a ha _ D hD v i
  have he : 1+4*f a ≠ 0 := by rw [show 1+4*f a = a 0 by unfold f;ring];exact ha
  obtain ⟨hl,hA,hC⟩ := triple hk he v
  fin_cases i
  · have hh : 4 • f a = a 0 - 1 := by rw [nsmul_eq_mul];unfold f;push_cast;ring
    have hv := congrArg D hh
    rw [map_nsmul,hl,smul_zero,map_sub,hD.one,sub_zero] at hv
    exact hv.symm
  have hu : 6-(k:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 6 ≠ k by omega))
  rw [hD.one,mul_one,eq_comm] at hC
  rw [(mul_eq_zero.mp hC).resolve_left hu,mul_zero,zero_mul] at hA
  exact hA

theorem complement (hk : 4 ≤ k) (hh : bRange k s ≠ true) : ModalityAtLeast (row k s) 2 := by
  simp [bRange] at hh
  by_cases he : k = 2*s+3
  · exact off_lower (by omega) he
  by_cases he : s = 2*k-6
  · exact scaled (by omega : 2 ≤ k-2) (by omega) (by omega) (by omega)
  by_cases h5 : k = 5
  · subst k;exact five (by omega) (by omega)
  by_cases h3 : s = 3
  · subst s
    by_cases h6 : k = 6
    · exact scaled (by decide : 2 ≤ 3) (by omega) le_rfl (by omega)
    exact three (by omega)
  exact interior (by omega) (by omega)
end HilbertModality.Tower.BinaryCubic

namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {k d : ℕ}

theorem Defect.binary_two (h : Defect H 3) (hn : embDim H = 2)
    (hp : coeff H 3 = 2) (ho : ¬OneTemplate H) : ModalityAtLeast H 2 := by
  obtain ⟨t,s,he⟩ := tail_after_two h.adm (by decide) hp
  have h2 := h.full 2 (by decide) (by decide)
  rw [hn] at h2
  rw [take_three h.adm (by have := h.len;omega),hn,h2] at he
  change H = [1,2,3] ++ block 2 (t+1) ++ block 1 s at he
  have hh : bRange (t+3) s ≠ true := by
    intro hb
    apply ho
    apply one_rows_split.mpr
    right;left
    rw [he]
    simpa [rowB,block,List.count_replicate] using hb
  rw [he]
  by_cases ht : t = 0
  · subst t
    simp [bRange] at hh
    have hs : s = 2 ∨ 4 ≤ s := by omega
    exfalso
    apply h.outside
    rw [he]
    have hf : f7 ([1,2,3] ++ block 2 (0+1) ++ block 1 s) = true := by
      simpa [f7,block] using hs
    simp only [FiniteTemplate,finiteTests,List.any_cons,hf,Bool.true_or,Bool.or_true]
  exact Tower.BinaryCubic.complement (by omega) hh

end HilbertModality.Rows
