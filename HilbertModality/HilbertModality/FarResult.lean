import HilbertModality.FarRows

noncomputable section
namespace HilbertModality.Rows.Twins.Far
open Jets TopLayer Lex
variable {H : HF} {t s v j : ℕ}

def limit (e t : ℕ) := if t = 3 then 3 else e-t+1

section
variable (h : Case H t)
include h

theorem bounds :
    let e := lastDegree H
    let d := limit e t
    e-2 < 2*d ∧ e < 3*d ∧ t-2 < d ∧ (4 ≤ t → e-t < d) := by
  have := h.low;have := h.cut;have := h.special
  dsimp [limit]
  split <;> omega

theorem coefficient (s) (hj : 2 ≤ j) (ht : j < limit (lastDegree H) t) :
    t+j ≤ lastDegree H ∧
    Cap 1 j (t+1) (t+j) (P (lastDegree H) s (t+j)) ∧
    P (lastDegree H) s (t+j) (xy t 1) = 0 ∧ P (lastDegree H) s (t+j) (xy (t+j) 0) = 1 := by
  have := h.low;have := h.high;have := h.special
  unfold limit at ht
  split at ht <;> rename_i ht'
  all_goals
    refine ⟨by omega,?_,?_,?_⟩
    · rw [P]
      apply Cap.add (Cap.single (by omega))
      split
      · exact (Cap.single (by omega)).add ((Cap.single (by omega)).smul _)
      split
      · exact Cap.single (by omega)
      exact fun _ _ _ ↦ rfl
    · rw [P];split_ifs <;> simp [delta]
    · rw [P];split_ifs <;> simp [delta]

variable {B : Model H (rows H t s)} {C : Model H (rows H t v)} {u : Arrow B C} {α β : ℂ}
theorem order (hu : Tangent u α β) : error u β ∈ rest C (limit (lastDegree H) t) := by
  have := h.low
  apply improve hu.right
  intro j hj ht γ hc
  obtain ⟨he,hcap,h1,h0⟩ := coefficient h v hj ht
  obtain ⟨L,hL⟩ := C.observer (pure h v (by omega) he)
  have hh := initialXY hu hL hj hc (by omega : 0 < t) hcap
  rw [vanish h,map_zero,map_zero,h1,h0,mul_one,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hu.fst)

end

section
variable {B : Model H (rows H t s)} {C : Model H (rows H t v)} {u : Arrow B C} {α β : ℂ}
variable (h : Case H t) (hu : Tangent u α β)
include h hu

theorem ignore {L} (hL : C.Records L (P (lastDegree H) v (lastDegree H-1))) :
    c t * L (u.g (B.val (xy (t-1) 1))) = 0 := by
  have := lengths h
  unfold c
  split
  · rename_i ht
    have hd := (bounds h).2.2.2 ht
    rw [readXY hu hL (order h hu) (by decide : 0 < 1) (by omega : 1 < lastDegree H-t)
      (by omega) (by omega : 0 < t-1) ?_,endP _ (by omega)]
    · simp [delta]
    rw [endP _ (by omega)]
    exact (Cap.single (by omega)).add (Cap.single (by omega))
  rw [zero_mul]

theorem first : α * β^2 = α^(lastDegree H-1) := by
  have := lengths h
  have hd := (bounds h).1
  let e := lastDegree H
  have he : 6 ≤ e := this.1
  have hcap : Cap 2 (e-2) 3 (2*(e-1)) (P e v (e-1)) := by
    rw [endP _ (by omega)]
    exact (Cap.single (by omega)).add (Cap.single (by omega))
  obtain ⟨L,hL⟩ := C.observer (pure h v (by omega : 0 < e-1) (by omega))
  have hh := readXYY hu hL (order h hu) (by decide : 0 < 2) (by omega : 2 < e-2) hd
    (hcap.widen le_rfl (by omega))
  rw [square h,map_add,map_smul,map_add,map_smul,smul_eq_mul,ignore h hu hL,zero_add,
    readX hu hL (by decide : 0 < 2) (by omega : 2 < e-2)
      (by omega : 0 < e-1) (hcap.widen (by omega) le_rfl),endP _ (by omega)] at hh
  simpa [delta,e] using hh.symm

theorem second : β^3 * v = (s:ℂ) * α^(lastDegree H) := by
  have := lengths h
  have hd := (bounds h).2.1
  let e := lastDegree H
  have he : 6 ≤ e := this.1
  have hcap : Cap 3 e 3 (3*e) (P e v e) := by
    rw [top]
    exact (Cap.single (by omega)).add
      ((Cap.single (by omega)).add ((Cap.single (by omega)).smul _))
  obtain ⟨L,hL⟩ := C.observer (pure h v (by omega : 0 < lastDegree H) le_rfl)
  have hh := readYYY hL (order h hu) (by decide : 0 < 3) (by omega : 3 ≤ e) hd
    (hcap.widen le_rfl (by omega))
  rw [cube h,map_smul,map_smul,smul_eq_mul,readX hu hL (by decide : 0 < 3)
    (by omega : 3 < e) (by omega : 0 < e) (hcap.widen (by omega) le_rfl),top] at hh
  simpa [delta,e] using hh.symm

end

section
variable {B : Model H (rows H t s)} {C : Model H (rows H t v)} {u : Arrow B C} {α β : ℂ}
variable (h : Case H t) (hu : Tangent u α β)
include h hu

theorem thirdWeight (ht : 4 ≤ t) : α * β^2 = α^(t-1) * β := by
  have := lengths h
  have hd := (bounds h).2.2.1
  have hcap : Cap 1 (t-2) 3 (1+(t-2)+(t-2)) (M t (t-1)) := by
    rw [endM (by omega)]
    exact (Cap.single (by omega)).add ((Cap.single (by omega)).smul _)
  obtain ⟨L,hL⟩ := C.observer (mix h v (show t-1 < t by omega))
  have hh := readXYY hu hL (order h hu) (by decide : 0 < 1) (by omega : 1 < t-2)
    (by omega) hcap
  have hz : L (u.g (B.val (xy (lastDegree H-1) 0))) = 0 := by
    apply C.kills _ (u.mem (B.positive (t := t) (by simp;omega)))
    intro w hw
    rw [hL _ (by omega),endM (by omega),Pi.add_apply,Pi.smul_apply,
      delta_support _ _ (by simp;omega),delta_support _ _ (by simp;omega),smul_zero,add_zero]
  rw [square h,map_add,map_smul,map_add,map_smul,smul_eq_mul,hz,add_zero,
    readXY hu hL (order h hu) (by decide : 0 < 1) (by omega : 1 < t-2)
      (by omega) (by omega : 0 < t-1) (hcap.widen (by omega) (by omega)),endM (by omega)] at hh
  simpa [delta,c,ht] using hh.symm

theorem rigid : s = v := by
  have h1 := first h hu
  have h2 := second h hu
  have ht := h.low
  by_cases hd : 4 ≤ t
  · have h3 := thirdWeight h hu hd
    have hh : β = α^(t-2) := by
      apply mul_left_cancel₀ hu.fst
      apply mul_right_cancel₀ hu.snd
      rw [← pow_succ',show t-2+1 = t-1 by omega,← h3,pow_two,mul_assoc]
    rw [hh,← pow_mul,← pow_succ'] at h1
    rw [hh,← pow_mul,mul_comm (s:ℂ)] at h2
    have := h.cut
    exact scale_nat hu.fst (by omega : (t-2)*2+1 < lastDegree H-1) h1.symm h2.symm
  have he := h.special (by omega)
  rw [he] at h1 h2
  have hh : β^2 = α^4 := by
    apply mul_left_cancel₀ hu.fst
    rw [h1,← pow_succ']
  have hv := congrArg (· ^ 2) h2
  dsimp only at hv
  rw [mul_pow,mul_pow,← pow_mul,show 3*2 = 2*3 from rfl,pow_mul,hh,
    ← pow_mul,← pow_mul] at hv
  apply nat_pow (by decide : 0 < 2)
  apply mul_right_cancel₀ (pow_ne_zero 12 hu.fst)
  linear_combination -hv

end

theorem lower (h : Case H t) : ModalityAtLeast H 1 := by
  have := lengths h
  refine Jets.classify (fun s ↦ data (P (lastDegree H) s) (M t))
    (fun s ↦ pack h.toShape (chart h s)) ((third h.toShape).le.trans (by decide)) ?_ ?_
  · intro s
    rw [← before s (by omega : 3+1 < lastDegree H)]
    exact pure h s (by decide) (by omega)
  intro _ _ _ _ _ _ _ hu
  exact rigid h hu
end HilbertModality.Rows.Twins.Far
