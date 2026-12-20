import HilbertModality.NearRows

noncomputable section
namespace HilbertModality.Rows.Twins.Near
open Jets TopLayer Lex
variable {H : HF} {t s v a b : ℕ}

section
variable {B : Model H (rows H t s)} {C : Model H (rows H t v)} {u : Arrow B C} {α β : ℂ}
variable (h : Case H t) (hu : Tangent u α β)
include h hu

theorem order : error u β ∈ rest C (t-2) := by
  apply improve hu.right
  intro j hj ht c hc
  have hm := mix h v (show j+1 < t by omega)
  rw [M,if_neg (by omega),add_zero] at hm
  obtain ⟨L,hL⟩ := C.observer hm
  have he := initialXYY hu hL hj hc (Cap.single (by omega))
  have hz : L (u.g (B.val (xy t 0))) = 0 := by
    apply C.kills _ (u.mem (B.positive (t := t-1) (by simp;omega)))
    intro w hw
    rw [hL _ (by omega),delta_support _ _ (by simp;omega)]
  rw [square h,hz] at he
  simpa [delta,hu.fst,hu.snd,eq_comm] using he.symm

theorem first : α * β^2 = α^t := by
  have := h.depth
  obtain ⟨L,hL⟩ := C.observer (pure h v (by omega : 0 < t) h.high)
  have hc := (caps h v).1
  have he := readXYY hu hL (order h hu) (by decide : 0 < 2) (by omega : 2 < t-1)
    (by omega) (hc.widen le_rfl (by omega))
  rw [square h,readX hu hL (by decide : 0 < 2) (by omega : 2 < t-1)
    (by omega : 0 < t) (hc.widen (by omega) le_rfl),endP h] at he
  simpa [delta] using he.symm

theorem second : β^3 * v = (s:ℂ) * (α^(t-1)*β) := by
  have := h.depth
  obtain ⟨L,hL⟩ := C.observer (mix h v (show t-1 < t by omega))
  have hc := (caps h v).2
  have he := readYYY hL (order h hu) (by decide : 0 < 2) (by omega : 2 ≤ t-1)
    (by omega) hc
  rw [cube h,map_smul,map_smul,smul_eq_mul,
    readXY hu hL (order h hu) (by decide : 0 < 2) (by omega : 2 < t-1)
      (by omega) (by omega : 0 < t-1) (hc.widen (by omega) (by omega)),endM h] at he
  simpa [delta] using he.symm

end

theorem lower (h : Case H t) : ModalityAtLeast H 1 := by
  have := h.depth
  have := h.high
  refine Jets.classify (fun s ↦ data (P t s) (M t s))
    (fun s ↦ pack h.toShape (chart h s)) ((third h.toShape).le.trans (by decide)) ?_ ?_
  · intro s
    rw [← before h s (by omega : 3 < t)]
    exact pure h _ (by decide) (by omega)
  intro s v B C u α β hu
  have h1 := first h hu
  have h2 := second h hu
  have hh : β^2 = α^(t-1) := by
    apply mul_left_cancel₀ hu.fst
    rw [h1,← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [← hh] at h2
  have he : (v:ℂ) = s := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu.snd)
    linear_combination h2
  exact_mod_cast he.symm
end HilbertModality.Rows.Twins.Near
