import HilbertModality.CubeRows

noncomputable section
namespace HilbertModality.Rows.Cube
open Jets TopLayer Lex
open scoped Classical
variable {H : HF} {s t j : ℕ}

theorem pure3 (s : ℕ) : part s 3 0 = delta (xy 3 0) := by
  funext w
  by_cases hw : w = xy 3 0
  · subst w;rw [term _ _ _ (by decide),delta];simp [rem]
  rw [delta,if_neg hw,part]
  split
  · rename_i hx
    have hh := hx.2.2
    have hd := deg w
    unfold wt at hh
    have hn : yd w ≠ 0 := by
      intro hy
      exact hw ((only_x hy).trans (by rw [show w.card = 3 by omega]))
    rw [small _ (by omega) (by decide),if_neg (by omega)]
  rfl

theorem coeff3 (s n j) (hj : j < 3) :
    part s n j (xy 0 3) = (s:ℂ) * part s n j (xy 4 1) + part s n j (xy 6 0) := by
  rw [term s _ _ (by decide),term s _ _ (by decide),term s _ _ (by decide)]
  interval_cases j <;> norm_num [rem]

section
variable (h : Shape H)
include h

theorem relation (B : Model H (system H (data s))) :
    B.val (xy 0 3) = (s:ℂ) • B.val (xy 4 1) + B.val (xy 6 0) := by
  apply B.test
  rintro k hk _ ⟨j,rfl⟩ M hM
  have he : k ≤ lastDegree H := by
    by_contra! he
    have hj := j.isLt
    have := beyond he
    omega
  have hj := j.isLt
  have := count h hk he
  rw [map_add,map_smul,smul_eq_mul,hM _ (by simp),hM _ (by simp),hM _ (by simp)]
  exact coeff3 _ _ _ (by omega)

theorem compare {B : Model H (system H (data s))} {C : Model H (system H (data t))}
    {u : Arrow B C} {α β γ : ℂ} (hu : Tangent u α β)
    (hc : error u β - γ • C.val (xy 2 0) ∈ rest C 3) (hj : j < 3) :
    let f := part t 6 j
    β^3 * f (xy 0 3) + 3*β^2*γ * f (xy 2 2) + 3*β*γ^2 * f (xy 4 1) +
      γ^3 * f (xy 6 0) =
      s * (α^4 * (β * f (xy 4 1) + γ * f (xy 6 0))) + α^6 * f (xy 6 0) := by
  have := h.len
  obtain ⟨L,hL⟩ := C.observer (listedPart h t hj (by omega : 6 ≤ lastDegree H + j))
  have he := initialCube hL hc (cap t j 3 6)
  rw [relation h,map_add,map_smul,map_add,map_smul,smul_eq_mul,
    initialXY hu hL (by decide : 2 ≤ 2) hc (by decide : 0 < 4) (cap _ _ _ _),
    readX hu hL (by decide : 0 < 1) (by decide : 1 < 2)
      (by decide : 0 < 6) (cap _ _ _ _)] at he
  exact he.symm

end

theorem lower (h : Shape H) : ModalityAtLeast H 1 := by
  have he := h.len
  have hd := h.tail 3 (by decide) (by omega)
  refine classify data (pack h) hd.le ?_ ?_
  · intro s
    rw [← pure3 s]
    exact listedPart h _ (by decide) (by omega)
  intro s t B C u α β hu
  obtain ⟨γ,hc⟩ := Jets.split (show error u β ∈ rest C 2 from hu.right)
  have h0 := compare h hu hc (by decide : 0 < 3)
  have h1 := compare h hu hc (by decide : 1 < 3)
  have h2 := compare h hu hc (by decide : 2 < 3)
  norm_num [part,rem,fits_xy] at h0 h1 h2
  have hz : γ = 0 := by simpa [hu.snd] using h2
  subst γ
  norm_num at h0 h1
  have ha : β^2 * (t:ℂ) = s * α^4 := by
    apply mul_left_cancel₀ hu.snd
    linear_combination h1
  have hb := congrArg (· ^ 3) ha
  dsimp only at hb
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 2*3 = 3*2 from rfl,pow_mul,h0,← pow_mul] at hb
  apply nat_pow (by decide : 0 < 3)
  apply mul_right_cancel₀ (pow_ne_zero 12 hu.fst)
  linear_combination -hb
end HilbertModality.Rows.Cube
