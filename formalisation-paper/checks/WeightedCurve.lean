import HilbertModality.BinaryLower
import HilbertModality.Line

/-!
# An explicit orbit-injective affine line for row A

The weighted multiplication is the one used to prove infinitude in the
library. Here we check the entire parameter line and calculate the radical
annihilator. These are supplementary theorems for the report.
-/

namespace ModalityPaper.Weighted
open HilbertModality HilbertModality.Binary HilbertModality.Binary.Wt
open Module

variable {e b d r : ℕ} (B : Frame e b d) (c : ℂ)

theorem separated (h : Fits e b r) {c' : ℂ}
    (ho : law B r c' ∈ lawOrbit (law B r c)) : c = c' := by
  by_cases hc : c ≠ 0
  · exact invariant h hc ho
  by_cases hc' : c' ≠ 0
  · exact (invariant h hc' (lawOrbit_symm ho)).symm
  exact (not_ne_iff.mp hc).trans (not_ne_iff.mp hc').symm

theorem linear_formula (r : ℕ) :
    law B r c = law B r 0 + c • (law B r 1 - law B r 0) := by
  apply B.ext
  intro i
  apply B.ext
  intro j
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, on_basis]
  rcases i with i | i <;> rcases j with j | j <;> simp [pair]

theorem curve {t s : ℕ} (hw : wellFormed (H t s) = true)
    (D : Frame (t+2+s) (t+2) (radicalDim (H t s))) (h : Fits (t+2+s) (t+2) r) :
    LawFamily (H t s) Set.univ (fun x : Vec 1 ↦ law D r (x 0)) := by
  refine ⟨affineLine.1, fun x _ ↦ mem_X (x 0) hw D h, ?_, ?_⟩
  · intro i
    refine ⟨MvPolynomial.C (lawCoordinates (law D r 0) i) +
        MvPolynomial.X 0 * MvPolynomial.C
          (lawCoordinates (law D r 1) i - lawCoordinates (law D r 0) i), ?_⟩
    intro x _
    change lawCoordinates (law D r (x 0)) i = _
    rw [linear_formula D (x 0) r]
    simp [lawCoordinates, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  · intro β _
    apply Set.Subsingleton.finite
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩
    have he := separated D (x 0) h (lawOrbit_trans (lawOrbit_symm hx) hy)
    funext i
    fin_cases i
    exact he

theorem independent (h : Fits e b r) {a z : ℂ}
    (hz : a • P B (e-1) + z • M B (b-1) = 0) : a = 0 ∧ z = 0 := by
  have := h.lo
  have := h.mid
  have := h.end_le
  let i : Fin e := ⟨e-1,by omega⟩
  let j : Fin b := ⟨b-1,by omega⟩
  rw [show P B (e-1) = _ from P_fin B i, show M B (b-1) = _ from M_fin B j] at hz
  have ha := congrArg (fun v ↦ B.repr v (.inl i)) hz
  have hb := congrArg (fun v ↦ B.repr v (.inr j)) hz
  exact ⟨by simpa using ha, by simpa using hb⟩

theorem last_p (h : Fits e b r) : law B r c (P B (e-1)) = 0 := by
  have := h.lo
  have := h.mid
  have := h.end_le
  apply B.ext
  rintro (i | j)
  · rw [← P_fin, pp, P_zero B (by omega : e ≤ e-1+i.val+1), LinearMap.zero_apply]
  · rw [← M_fin, pm B c h, M_zero B (by omega : b ≤ e-1+j.val+1), LinearMap.zero_apply]

theorem last_m (h : Fits e b r) (z : ℂ) :
    z • law B r c (M B (b-1)) = 0 ↔ (b+2*r = e+1 → z*c = 0) := by
  have := h.lo
  have := h.mid
  have := h.cut
  have := h.end_le
  constructor
  · intro hz he
    have hh := DFunLike.congr_fun hz (M B 0)
    rw [LinearMap.smul_apply, mm B c h, M_zero B (by omega : b ≤ b-1+0+r), zero_add,
      smul_smul, LinearMap.zero_apply] at hh
    exact (smul_eq_zero.mp hh).resolve_right (P_nonzero B (by omega))
  · intro hz
    apply B.ext
    rintro (i | j)
    · rw [LinearMap.smul_apply, ← P_fin, Wt.mp B c h,
        M_zero B (by omega : b ≤ b-1+i.val+1), smul_zero, LinearMap.zero_apply]
    · rw [LinearMap.smul_apply, ← M_fin, mm B c h,
        M_zero B (by omega : b ≤ b-1+j.val+r), zero_add, smul_smul, LinearMap.zero_apply]
      by_cases he : b+2*r = e+1
      · rw [hz he, zero_smul]
      · rw [P_zero B (by omega : e ≤ b-1+j.val+(2*r-1)), smul_zero]

/-- A vector killed by x is a combination of the last words of the two chains. -/
theorem kernel_x (h : Fits e b r) (v : Vec d) (hv : law B r c (P B 0) v = 0) :
    ∃ a z : ℂ, v = a • P B (e-1) + z • M B (b-1) := by
  let L : Vec d →ₗ[ℂ] Vec d := B.constr ℂ
    (Sum.elim (fun i : Fin e ↦ P B (i.val-1)) (fun j : Fin b ↦ M B (j.val-1)))
  have gen (u : Vec d) (hu : u ∈ Submodule.span ℂ (Set.range B)) :
      ∃ a z : ℂ, u = L (law B r c (P B 0) u) + (a • P B (e-1) + z • M B (b-1)) := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i | j,rfl⟩ := hy
      · rw [← P_fin B i, pp, zero_add]
        by_cases hi : i.val+1 < e
        · refine ⟨0,0,?_⟩
          rw [show P B (i.val+1) = _ from P_fin B ⟨_,hi⟩]
          simp [L]
        · refine ⟨1,0,?_⟩
          rw [P_zero B (le_of_not_gt hi), show i.val = e-1 by omega]
          simp
      · rw [← M_fin B j, pm B c h, zero_add]
        by_cases hj : j.val+1 < b
        · refine ⟨0,0,?_⟩
          rw [show M B (j.val+1) = _ from M_fin B ⟨_,hj⟩]
          simp [L]
        · refine ⟨0,1,?_⟩
          rw [M_zero B (le_of_not_gt hj), show j.val = b-1 by omega]
          simp
    | zero => exact ⟨0,0,by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a,z,ha⟩ := ihx
      obtain ⟨b',w,hb⟩ := ihy
      refine ⟨a+b',z+w,?_⟩
      rw [map_add,map_add,add_smul,add_smul]
      exact (congrArg₂ (· + ·) ha hb).trans (by abel)
    | smul a x _ ih =>
      obtain ⟨g,z,hg⟩ := ih
      refine ⟨a*g,a*z,?_⟩
      rw [map_smul,map_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← hg]
  obtain ⟨a,z,hz⟩ := gen v (by rw [B.span_eq]; exact Submodule.mem_top)
  exact ⟨a,z, by simpa [hv] using hz⟩

theorem annihilator (h : Fits e b r) (v : Vec d) :
    law B r c v = 0 ↔ ∃ a z : ℂ, v = a • P B (e-1) + z • M B (b-1) ∧
      (b+2*r = e+1 → z*c = 0) := by
  constructor
  · intro hv
    obtain ⟨a,z,hz⟩ := kernel_x B c h v (by rw [comm, hv, LinearMap.zero_apply])
    refine ⟨a,z,hz,(last_m B c h z).mp ?_⟩
    rw [hz,map_add,map_smul,map_smul,last_p B c h,smul_zero,zero_add] at hv
    exact hv
  · rintro ⟨a,z,rfl,hz⟩
    rw [map_add,map_smul,map_smul,last_p B c h,smul_zero,zero_add]
    exact (last_m B c h z).mpr hz

/-- A section of the ordinary associated graded algebra would lift the
classes of x^b and z to u and v with both products uv and v^2 zero. -/
theorem no_simultaneous_lifts (h : Fits e b r) (u v : Vec d)
    (hu : u - P B (b-1) ∈ powerFromOne (law B r c) b)
    (hv : v - M B 0 ∈ powerFromOne (law B r c) 1)
    (huv : law B r c u v = 0) : law B r c v v ≠ 0 := by
  have hr := h.lo
  have hb := h.mid
  have he := h.end_le
  rw [powers B c h] at hu hv
  have hi : F B 1 (b+1) ≤ F B r (b+1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    apply basic
    rcases j with j | j <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hj ⊢ <;> omega
  have hp : Lead B r b u (P B (b-1)) := by
    refine ⟨?_,hi hu⟩
    simpa using Submodule.add_mem _ (anti B (Nat.le_succ _) (hi hu))
      (pure_mem B (by omega : b ≤ b-1+1))
  have step (i : ℕ) (hi' : i+1 ≤ r) (hl : v ∈ F B r (i+1)) :
      ∃ z : ℂ, (i+1 ≠ r → z = 0) ∧ Lead B r (i+1) v (z • M B 0) := by
    obtain ⟨a,z,hz,hl'⟩ := peel hi' hl
    have hm := hp.mul hl' c h
    rw [huv, map_add, map_smul, map_smul, pm B c h, show b-1+0+1=b by omega,
      M_zero B le_rfl, smul_zero, add_zero, pp, show b-1+i+1=b+i by omega,
      show b+(i+1)=b+i+1 by omega] at hm
    have ha : a = 0 := P_coeff (by omega) hm.zero
    rw [ha,zero_smul,zero_add] at hl'
    exact ⟨z,hz,hl'⟩
  have high (i : ℕ) (hi' : i+1 ≤ r) : v ∈ F B r (i+1) := by
    induction i with
    | zero => rw [first B (by omega)]; trivial
    | succ i ih =>
      obtain ⟨z,hz,hl⟩ := step i (by omega) (ih (by omega))
      rw [hz (by omega),zero_smul] at hl
      exact hl.eq_zero
  obtain ⟨z,_,hl⟩ := step (r-1) (by omega) (high _ (by omega))
  rw [show r-1+1=r by omega] at hl
  let j : Fin b := ⟨0, by omega⟩
  have h1 := entry B hv (a := .inr j) (by simp [j,wt])
  have h2 := entry B hl.2 (a := .inr j) (by simp [j,wt])
  rw [show M B 0 = _ from M_fin B j] at h1 h2
  simp [sub_eq_zero] at h1 h2
  have hz : z = 1 := h2.symm.trans h1
  rw [hz,one_smul] at hl
  intro hvv
  have hm := hl.mul hl c h
  rw [hvv,mm B c h, zero_add,zero_add,zero_add] at hm
  have ha := entry B hm.zero (a := .inr ⟨r,hb⟩) (by simp only [wt,Sum.elim_inr]; omega)
  rw [show M B r = _ from M_fin B ⟨_,hb⟩,
      show P B (2*r-1) = _ from P_fin B ⟨_,by omega⟩] at ha
  simp at ha

/-- The numerical range in row A, with k = t+2. This produces the
curve directly, without first using the classification. -/
theorem rowA_curve (t s : ℕ) (hs : 2 ≤ s) (ht : s+3 ≤ 2*(t+2))
    (hf : wellFormed (H t s) = true) :
    Fits (t+2+s) (t+2) (s/2+1) ∧
    ((t+2)+2*(s/2+1) = (t+2+s)+1 ↔ s % 2 = 1) ∧
    ∃ D : Frame (t+2+s) (t+2) (radicalDim (H t s)),
      LawFamily (H t s) Set.univ (fun x : Vec 1 ↦ law D (s/2+1) (x 0)) := by
  have h : Fits (t+2+s) (t+2) (s/2+1) := by constructor <;> omega
  have he : Fintype.card (Fin (radicalDim (H t s))) =
      Fintype.card (Words (t+2+s) (t+2)) := by
    simp [Words,radicalDim,H,block,List.sum_replicate]
    omega
  let D := (Pi.basisFun ℂ (Fin (radicalDim (H t s)))).reindex (Fintype.equivOfCardEq he)
  exact ⟨h,by omega,D,curve hf D h⟩

#print axioms separated
#print axioms linear_formula
#print axioms curve
#print axioms independent
#print axioms annihilator
#print axioms no_simultaneous_lifts
#print axioms rowA_curve

end ModalityPaper.Weighted
