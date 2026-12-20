import HilbertModality.BinaryPenultimate
import HilbertModality.CubicSixth

/-! Row B with all allowed lengths of the binary and scalar strings. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n k s : ℕ} {a b : ℂ}
local notation (name := phiBTFinal) "φ" => algebraMap ℂ A.carrier

namespace Strip
open Adapt
variable {w V C : A.carrier} {i r : ℕ} {t : ℂ}

theorem solve (f : Base A x y w n s a b) (h : bRange (n+1) s = true)
    (hc : C ∈ series A x) (hv : V ∈ series A x)
    (hy : y^2 = w+x*C*y+x^max 2 (s+1)*V) : OneDirection A := by
  apply reduce f (noResonance h f.big) hc hv hy
  intro x y w a b r U f hr hs hn hu he
  obtain ⟨i,Q,hQ,hq,rfl⟩ := series_term f.gen.left f.vanish hu
  let p := s+1+i
  have ht : y^2 = w+x^r*y+x^p*Q := by unfold p;rw [pow_add,mul_assoc];exact he
  by_cases hp : s+1+r ≤ p
  · exact high f hs hq hp ht
  by_cases he : p = 2*r
  · rw [he] at ht
    obtain ⟨d,U,hu,he'⟩ := split_series hq
    rw [he'] at ht
    by_cases hd : d = -1/4
    · subst d;exact discr f hs hu ht
    have hz : d ≠ 0 := by
      intro hz
      rw [he',hz,map_zero,zero_add] at hQ
      exact (show ¬IsUnit (x*U) from Ideal.mul_mem_right U _ f.gen.left) hQ
    have hh : Branch n s r := ⟨h,f.big,hr,hn,hs,by unfold p at he;omega⟩
    rcases hh.split with ⟨hn',_⟩|⟨hs',hr'⟩|⟨hr',hn',hs'⟩
    · exact normalizeLast f hh hn' hz hu ht
    · exact equal f hh hs' hr' hz (sub_ne_zero.mpr hd) hu ht
    exact Pen.normal f hh hn' hs' hr' hz hu ht
  exact unequal f hs hQ hq he (by omega) ht
end Strip

namespace Adapt
open Pivot
variable {i r : ℕ} {V C : A.carrier}

theorem segment (L R : HF) (h : L.length ≤ i) (hk : i < L.length+k) :
    coeff (L ++ block n k ++ R) i = n := by
  have hi : i < (L ++ block n k).length := by simpa [block] using hk
  rw [coeff,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,
    List.getElem?_append_right h,block,List.getElem?_replicate]
  rw [if_pos (by omega)]
  rfl
end Adapt

namespace Strip
open Adapt
variable {w V C : A.carrier} {i r : ℕ} {t : ℂ}

theorem upper {t : ℕ} (ht : 2 ≤ t) (h : bRange (t+2) s = true) :
    ModalityAtMost ([1,2,3] ++ block 2 t ++ block 1 s) 1 := by
  apply intrinsic
  intro A ha
  have hn : 3 ≤ t+1 := by omega
  have hd : lastDegree ([1,2,3] ++ block 2 t ++ block 1 s) = t+1+s+1 := by
    simp [lastDegree,block];omega
  have he := ha.2.1
  have hz := ha.2.2.1
  rw [hd] at he hz
  have hr (j) (hl : 3 ≤ j) (hj : j ≤ t+2) : layerRank A j = 2 := by
    rw [ha.2.2.2]
    exact Adapt.segment _ _ hl (by simp;omega)
  have hs (hv : t+2 < t+1+s+1) : layerRank A (t+2+1) = 1 := by
    rw [ha.2.2.2,← List.append_nil ([1,2,3] ++ _ ++ _)]
    apply Adapt.segment <;> simp [block]
    omega
  obtain ⟨x,y,g⟩ := generators ha
  obtain ⟨x,y,f⟩ := prepare g he hz ((hr 3 le_rfl (by omega)).trans_le (by decide))
    (by omega : 0 < t+2) (by omega) (hr _ (by omega) le_rfl) hs
  have hf : finrank ℂ A.carrier = (t+1+s+2)+(t+1+1)+1 := by
    rw [ha.finrank_sum];simp [block,List.sum_replicate];omega
  obtain ⟨w,a,b,C,V,f,hc,hv,hy⟩ := setup (n := t+1) f hn hf (hr _ le_rfl (by omega))
  exact solve f h hc hv hy

theorem upperRowB {H : HF} (h : rowB H = true) : ModalityAtMost H 1 := by
  simp only [rowB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,s,hg,rfl⟩ : ∃ t s, bRange (t+2) s = true ∧ H =
      [1,2,3] ++ block 2 t ++ block 1 s := ⟨_,_,h⟩
  by_cases ht : 2 ≤ t
  · exact upper ht hg
  have : t = 1 ∧ (s = 0 ∨ s = 1 ∨ s = 3) := by
    simp only [bRange,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
    omega
  obtain ⟨rfl,rfl|rfl|rfl⟩ := this
  · exact ShortPair.shortUpper
  · exact ShortPair.longUpper
  exact Sixth.upper
end Strip
end HilbertModality.Binary.Lifting
