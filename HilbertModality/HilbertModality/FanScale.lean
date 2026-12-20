import HilbertModality.FanCompare

noncomputable section
namespace HilbertModality.Rows
open Lex TopLayer
variable {H : HF} {R : System} {r d b k i n : ℕ} {p : ℕ → Point} {f g : ℕ → Row}

theorem nat_pow {s t k : ℕ} (hk : 0 < k) (he : (s : ℂ) ^ k = (t : ℂ) ^ k) : s = t := by
  apply (Nat.pow_left_inj hk.ne').mp
  exact_mod_cast he

theorem scale_nat {s t m l e r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hm : l < m) (hp : c ^ m = c ^ l)
    (he : c ^ e * s = c ^ r * t) : s = t := by
  have hh : c ^ (m-l) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero l hc)
    rw [← pow_add,Nat.sub_add_cancel hm.le,one_mul,hp]
  have hw := congrArg (· ^ (m-l)) he
  dsimp only at hw
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm e,mul_comm r,pow_mul,pow_mul,
    hh,one_pow,one_pow,one_mul,one_mul] at hw
  exact nat_pow (by omega) hw

theorem line_scalar {A : Subst n} {c : ℂ} (hc : ∀ j, j < 2 → act A (axis j) = c • axis j)
    (i) : act A (Line.pt 0 i) = c • Line.pt 0 i := by
  cases i with
  | zero => exact hc 1 (by decide)
  | succ j =>
    rw [Line.pt,act_add,act_smul,hc 0 (by decide),hc 1 (by decide),smul_add,smul_comm]

namespace Fan
variable (h : Fan H R r d b p)
variable {B : Model H (rays H R r p f)} {C : Model H (rays H R r p g)}
variable {u : Arrow B C} {A : Subst n} (hg : Edit R d b g)
variable (hf : Edit R d b f) {c : ℂ} {L : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (tip H p g (height H i) i))
variable (hi : i < b) (hu : u.Has A) (hc : act A (p i) = c • p i)

include h hg hf hi hu hc

theorem single {w : W} (hw : w.card = d-1) (he : ∀ j, j < b → ev (p j) w = 0)
    (j) (hj : p i j = 0) (hl : r < d) :
    c ^ height H i * f i (j ::ₘ w) = pull A (j ::ₘ w) (g i) := by
  obtain ⟨_,hz⟩ := h.compare hi (e := 0) hu hc hg hf hw hw (fun a ha ↦ by rw [he a ha,zero_mul])
  simpa only [hj,zero_mul,sub_zero,add_zero] using hz j (fun hh ↦ (hl.not_ge hh).elim)

end Fan
end HilbertModality.Rows
