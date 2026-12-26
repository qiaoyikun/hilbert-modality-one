import HilbertModality.BinaryFinite
import HilbertModality.BinaryQuarticTop
import HilbertModality.BinarySpan
import HilbertModality.CubicFinite
import HilbertModality.QuarticFinite
import HilbertModality.Stretched
import HilbertModality.Terminal.Diagram

section WordBasis

/-!
# Multiplication tables in a word basis

The degree index starts at zero, so a word w of degree j+1 has index j.
Power j means the (j+1)-st power of the radical, as in the companion library.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Words

variable {ι : Type} {d : ℕ} (B : Basis ι ℂ (Vec d))

def table (m : ι → ι → Vec d) : Law d :=
  B.constr ℂ fun i ↦ B.constr ℂ (m i)

@[simp] theorem table_apply (m : ι → ι → Vec d) (i j : ι) :
    table B m (B i) (B j) = m i j := by simp only [table, Basis.constr_basis]

theorem comm {β : Law d} (h : ∀ i j, β (B i) (B j) = β (B j) (B i)) (u v : Vec d) :
    β u v = β v u := by
  have e : β = β.flip := B.ext fun i ↦ B.ext fun j ↦ h i j
  exact DFunLike.congr_fun (DFunLike.congr_fun e u) v

theorem assoc [Fintype ι] {β : Law d}
    (h : ∀ i j k, β (β (B i) (B j)) (B k) = β (B i) (β (B j) (B k))) (u v w : Vec d) :
    β (β u v) w = β u (β v w) := by
  rw [← B.sum_repr u, ← B.sum_repr v, ← B.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, h]

def layer (deg : ι → ℕ) (t : ℕ) :=
  Submodule.span ℂ (B '' {i | t ≤ deg i})

theorem word_mem (deg : ι → ℕ) (i : ι) {t : ℕ} (hi : t ≤ deg i) :
    B i ∈ layer B deg t :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem layer_rank [Fintype ι] (deg : ι → ℕ) (t : ℕ) :
    finrank ℂ (layer B deg t) = Nat.card {i : ι // t ≤ deg i} := by
  classical
  have e : B '' {i | t ≤ deg i} =
      Set.range (B ∘ (Subtype.val : {i : ι // t ≤ deg i} → ι)) := by
    ext x
    exact ⟨fun ⟨i,h,e⟩ ↦ ⟨⟨i,h⟩,e⟩, fun ⟨i,e⟩ ↦ ⟨_,i.property,e⟩⟩
  rw [layer, e, finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

theorem powers [Fintype ι] {β : Law d} (deg : ι → ℕ)
    (step : ∀ i j, β (B i) (B j) ∈ layer B deg (deg j+1))
    (reach : ∀ i, ∀ t ≤ deg i, B i ∈ powerFromOne β t) (t : ℕ) :
    powerFromOne β t = layer B deg t := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · induction t with
    | zero =>
      simp only [layer, Nat.zero_le, Set.setOf_true, Set.image_univ, B.span_eq, le_top]
    | succ t ih =>
      rw [powerFromOne]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,hy,rfl⟩
      have ha (j : ι) (hj : t ≤ deg j) : β x (B j) ∈ layer B deg (t+1) := by
        rw [← B.sum_repr x, map_sum, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.span_mono
          (Set.image_mono (show {k | deg j+1 ≤ deg k} ⊆ {k | t+1 ≤ deg k} from
            fun _ hk ↦ (Nat.succ_le_succ hj).trans hk)) (step i j))
      have hs : layer B deg t ≤ (layer B deg (t+1)).comap (β x) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ha j hj
      exact hs (ih hy)
  rintro _ ⟨i,hi,rfl⟩
  exact reach _ _ hi

theorem models [Fintype ι] {A : LocalModel} {β : Law d}
    (f : Vec d →ₗ[ℂ] A.carrier)
    (hr : LinearMap.range f = powerSpace A 1) (hd : finrank ℂ (powerSpace A 1) = d)
    (h : ∀ i j, f (β (B i) (B j)) = f (B i) * f (B j)) :
    ModelsLaw A β := by
  refine ⟨f, ?_, hr, ?_⟩
  · have he := f.finrank_range_add_finrank_ker
    rw [hr, hd, show finrank ℂ (Vec d) = d by simp [Vec]] at he
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  intro u v
  rw [← B.sum_repr u, ← B.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

end TerminalGeometry.Words

end

end WordBasis

section TwoStrings

/-!
# Two strings of monomials

The basis consists of x,...,x^e and y,...,x^(b-1)y. The end relation
is x^b y = c x^(b+1). Each term of y² is either pure or mixed.
The two string lengths need not agree.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.TwoStrings

abbrev Idx (e b : ℕ) := Fin e ⊕ Fin b
abbrev Frame (e b d : ℕ) := Basis (Idx e b) ℂ (Vec d)

inductive Term
  | pure (n : ℕ) (a : ℂ)
  | mixed (n : ℕ) (a : ℂ)

structure Rule where
  tip : ℂ
  terms : List Term

/-- A pure term with index n represents x^(n+1). A mixed one represents x^n y. -/
def Allowed (e b : ℕ) : Term → Prop
  | .pure n _ => 1 ≤ n ∧ e ≤ b+n
  | .mixed n _ => 1 ≤ n

structure Valid (e b : ℕ) (L : Rule) : Prop where
  width : b ≤ e+1
  endRel : L.tip = 0 ∨ e ≤ b+1
  square : ∀ t ∈ L.terms, Allowed e b t

variable {e b d : ℕ} (B : Frame e b d) (L : Rule)

def P (i : ℕ) : Vec d := if hi : i < e then B (.inl ⟨i,hi⟩) else 0

def Y (i : ℕ) : Vec d :=
  if hi : i < b then B (.inr ⟨i,hi⟩) else L.tip • P B i

def value (i : ℕ) : Term → Vec d
  | .pure n a => a • P B (i+n)
  | .mixed n a => a • Y B L (i+n)

def square (i : ℕ) := (L.terms.map (value B L i)).sum

def products : Idx e b → Idx e b → Vec d
  | .inl i, .inl j => P B (i.val+j.val+1)
  | .inl i, .inr j => Y B L (i.val+j.val+1)
  | .inr i, .inl j => Y B L (i.val+j.val+1)
  | .inr i, .inr j => square B L (i.val+j.val)

def law := Words.table B (products B L)

theorem on_basis (i j : Idx e b) : law B L (B i) (B j) = products B L i j :=
  Words.table_apply B _ _ _

theorem comm (u v : Vec d) : law B L u v = law B L v u := by
  apply Words.comm B _ u v
  rintro (i|i) (j|j) <;> simp only [on_basis, products, Nat.add_comm i.val j.val]

theorem P_fin (i : Fin e) : P B i.val = B (.inl i) := by simp [P]

theorem Y_fin (i : Fin b) : Y B L i.val = B (.inr i) := by simp [Y]

theorem P_zero {i : ℕ} (hi : e ≤ i) : P B i = 0 := dif_neg hi.not_gt

theorem Y_end {i : ℕ} (hi : b ≤ i) : Y B L i = L.tip • P B i := dif_neg hi.not_gt

theorem Y_zero (h : Valid e b L) {i : ℕ} (hi : b < i) : Y B L i = 0 := by
  rw [Y_end B L hi.le]
  rcases h.endRel with hz | hd
  · rw [hz, zero_smul]
  · rw [P_zero B (hd.trans hi), smul_zero]

theorem square_zero (h : Valid e b L) {i : ℕ} (hi : b ≤ i) : square B L i = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  have ha := h.square _ ht
  cases t with
  | pure n a =>
    rw [value, P_zero B (ha.2.trans (Nat.add_le_add_right hi _)), smul_zero]
  | mixed n a =>
    change 1 ≤ n at ha
    rw [value, Y_zero B L h (by omega), smul_zero]

theorem pp (i j : ℕ) : law B L (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [P, dif_pos hi, P, dif_pos hj, on_basis]
      rfl
    rw [P_zero B (le_of_not_gt hj), map_zero, P_zero B (by omega)]
  rw [P_zero B (le_of_not_gt hi), map_zero, LinearMap.zero_apply, P_zero B (by omega)]

theorem py (h : Valid e b L) (i j : ℕ) :
    law B L (P B i) (Y B L j) = Y B L (i+j+1) := by
  by_cases hj : j < b
  · by_cases hi : i < e
    · rw [P, dif_pos hi, Y, dif_pos hj, on_basis]
      rfl
    rw [P_zero B (le_of_not_gt hi), map_zero, LinearMap.zero_apply,
      Y_end B L (by have := h.width; omega), P_zero B (by omega), smul_zero]
  rw [Y_end B L (le_of_not_gt hj), map_smul, pp, Y_end B L (by omega)]

theorem yp (h : Valid e b L) (i j : ℕ) :
    law B L (Y B L i) (P B j) = Y B L (i+j+1) := by rw [comm, py B L h, Nat.add_comm j i]

theorem yy (h : Valid e b L) (i j : ℕ) :
    law B L (Y B L i) (Y B L j) = square B L (i+j) := by
  by_cases hi : i < b
  · by_cases hj : j < b
    · rw [Y, dif_pos hi, Y, dif_pos hj, on_basis]
      rfl
    rw [Y_end B L (le_of_not_gt hj), map_smul, yp B L h, Y_zero B L h (by omega),
      smul_zero, square_zero B L h (by omega)]
  rw [Y_end B L (le_of_not_gt hi), map_smul, LinearMap.smul_apply, py B L h,
    Y_zero B L h (by omega), smul_zero, square_zero B L h (by omega)]

theorem sqP (h : Valid e b L) (i j : ℕ) :
    law B L (square B L i) (P B j) = square B L (i+j+1) := by
  have he (t : Term) : law B L (value B L i t) (P B j) = value B L (i+j+1) t := by
    cases t with
    | pure n a =>
      rw [value, map_smul, LinearMap.smul_apply, pp, value, show i+n+j+1 = i+j+1+n by omega]
    | mixed n a =>
      rw [value, map_smul, LinearMap.smul_apply, yp B L h, value, show i+n+j+1 = i+j+1+n by omega]
  change (law B L).flip (P B j) _ = _
  rw [square, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ he t)

theorem sqY (h : Valid e b L) (i j : ℕ) :
    law B L (square B L i) (Y B L j) = law B L (square B L (i+j)) (Y B L 0) := by
  have he (t : Term) : law B L (value B L i t) (Y B L j) =
      law B L (value B L (i+j) t) (Y B L 0) := by
    cases t with
    | pure n a =>
      simp only [value, map_smul, LinearMap.smul_apply, py B L h, Nat.add_zero,
        show i+n+j = i+j+n by omega]
    | mixed n a =>
      simp only [value, map_smul, LinearMap.smul_apply, yy B L h, Nat.add_zero,
        show i+n+j = i+j+n by omega]
  change (law B L).flip (Y B L j) (square B L i) =
    (law B L).flip (Y B L 0) (square B L (i+j))
  simp only [square, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ he t)

theorem assoc (h : Valid e b L) (u v w : Vec d) :
    law B L (law B L u v) w = law B L u (law B L v w) := by
  apply Words.assoc B _ u v w
  intro i j k
  conv_rhs => rw [comm]
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp only [← P_fin B, ← Y_fin B L, pp, py B L h, yp B L h, yy B L h, sqP B L h]
  all_goals try rw [sqY B L h, sqY B L h (j.val+k.val) i.val]
  all_goals simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end TerminalGeometry.TwoStrings

end

end TwoStrings

section StringCurves

/-! Polynomial arcs of tables. A coefficient of y² and the last relation
may vary simultaneously. -/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

def ScalarCurve (c : ℂ → ℂ) := ∃ p : Polynomial ℂ, ∀ t, c t = p.eval t

namespace ScalarCurve

theorem const (a : ℂ) : ScalarCurve (fun _ ↦ a) := ⟨Polynomial.C a, fun _ ↦ by simp⟩

theorem param : ScalarCurve (fun t ↦ t) := ⟨Polynomial.X, fun _ ↦ by simp⟩

theorem add {c f : ℂ → ℂ} (hc : ScalarCurve c) (hf : ScalarCurve f) :
    ScalarCurve (fun t ↦ c t + f t) := by
  obtain ⟨p,hp⟩ := hc
  obtain ⟨q,hq⟩ := hf
  exact ⟨p+q,fun t ↦ by simp only [hp, hq, Polynomial.eval_add]⟩

theorem mul {c f : ℂ → ℂ} (hc : ScalarCurve c) (hf : ScalarCurve f) :
    ScalarCurve (fun t ↦ c t * f t) := by
  obtain ⟨p,hp⟩ := hc
  obtain ⟨q,hq⟩ := hf
  exact ⟨p*q,fun t ↦ by simp only [hp, hq, Polynomial.eval_mul]⟩

theorem pow {c : ℂ → ℂ} (hc : ScalarCurve c) (n : ℕ) :
    ScalarCurve (fun t ↦ c t ^ n) := by
  obtain ⟨p,hp⟩ := hc
  exact ⟨p^n,fun t ↦ by simp only [hp, Polynomial.eval_pow]⟩

end ScalarCurve

variable {d : ℕ}

def VecCurve (F : ℂ → Vec d) := ∀ i, ScalarCurve (fun t ↦ F t i)

namespace VecCurve

theorem const (a : Vec d) : VecCurve (fun _ ↦ a) := fun _ ↦ ScalarCurve.const _

theorem add {F G : ℂ → Vec d} (hF : VecCurve F) (hG : VecCurve G) :
    VecCurve (fun t ↦ F t + G t) := fun _ ↦ (hF _).add (hG _)

theorem smul {c : ℂ → ℂ} {F : ℂ → Vec d} (hc : ScalarCurve c) (hF : VecCurve F) :
    VecCurve (fun t ↦ c t • F t) := fun _ ↦ hc.mul (hF _)

theorem sum {ι : Type} [Fintype ι] {F : ℂ → ι → Vec d}
    (hF : ∀ i, VecCurve (fun t ↦ F t i)) : VecCurve (fun t ↦ ∑ i, F t i) := by
  classical
  suffices ∀ S : Finset ι, VecCurve (fun t ↦ ∑ i ∈ S, F t i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : Vec d)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

end VecCurve

theorem curve_on_basis {ι : Type} [Fintype ι] (B : Basis ι ℂ (Vec d)) {F : ℂ → Law d}
    (h : ∀ i j, VecCurve (fun t ↦ F t (B i) (B j))) : PolynomialCurve F := by
  have hh (x y : Vec d) : VecCurve (fun t ↦ F t x y) := by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    exact VecCurve.sum fun i ↦ VecCurve.sum fun j ↦
      VecCurve.smul (ScalarCurve.const _) (VecCurve.smul (ScalarCurve.const _) (h j i))
  rintro ⟨i,j,k⟩
  exact hh (basisVector i) (basisVector j) k

namespace TwoStrings

variable {e b : ℕ} (B : Frame e b d)

theorem Y_curve {L : ℂ → Rule} (ht : ScalarCurve (fun t ↦ (L t).tip)) (i : ℕ) :
    VecCurve (fun t ↦ Y B (L t) i) := by
  by_cases h : i < b
  · simp only [Y, dif_pos h]
    exact VecCurve.const _
  simp only [Y, dif_neg h]
  exact VecCurve.smul ht (VecCurve.const _)

theorem curve {L : ℂ → Rule} (ht : ScalarCurve (fun t ↦ (L t).tip))
    (hs : ∀ i, VecCurve (fun t ↦ square B (L t) i)) :
    PolynomialCurve (fun t ↦ law B (L t)) := by
  apply curve_on_basis B
  rintro (i|i) (j|j) <;> simp only [on_basis, products]
  · exact VecCurve.const _
  · exact Y_curve B ht _
  · exact Y_curve B ht _
  · exact hs _

theorem law_eq {L M : Rule} (ht : L.tip = M.tip)
    (hs : ∀ i, square B L i = square B M i) : law B L = law B M := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  rcases i with i|i <;> rcases j with j|j <;> simp only [on_basis, products, hs, Y, ht]

end TwoStrings

end TerminalGeometry

end

end StringCurves

section ScalarTable

/-!
# Full binary growth followed by a scalar tail

Basis words are x through x^e and all mixed words of degree less than d,
including pure powers of y. In degree d a word with y-exponent q > 0 is
c(q) x^e. Higher words involving y are zero.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.ScalarTail

abbrev Mixed (d : ℕ) := Σ j : Fin (d-1), Fin (j.val+1)
abbrev Idx (e d : ℕ) := Fin e ⊕ Mixed d
abbrev Frame (e d m : ℕ) := Basis (Idx e d) ℂ (Vec m)
abbrev Coeff := ℕ → ℂ

variable {e d m p q r s : ℕ} (B : Frame e d m) (c : Coeff)

def P (p : ℕ) : Vec m := if h : 0 < p ∧ p ≤ e then B (.inl ⟨p-1,by omega⟩) else 0

def mixed (p q : ℕ) (hq : 0 < q) (h : p+q < d) : Mixed d :=
  ⟨⟨p+q-1,by omega⟩,⟨q-1,by dsimp; omega⟩⟩

def W (p q : ℕ) : Vec m :=
  if hq : 0 < q then
    if h : p+q < d then B (.inr (mixed p q hq h))
    else if p+q = d then c q • P B e else 0
  else P B p

def xp : Idx e d → ℕ
  | .inl i => i.val+1
  | .inr ⟨j,i⟩ => j.val-i.val

def yp : Idx e d → ℕ
  | .inl _ => 0
  | .inr ⟨_,i⟩ => i.val+1

def degree : Idx e d → ℕ
  | .inl i => i.val
  | .inr ⟨j,_⟩ => j.val

theorem degree_eq (i : Idx e d) : xp i + yp i = degree i + 1 := by
  rcases i with i | ⟨j,i⟩ <;> simp only [xp,yp,degree]
  omega

theorem pos (i : Idx e d) : 0 < xp i + yp i := by rw [degree_eq]; omega

theorem xp_mixed (hq : 0 < q) (h : p+q < d) :
    xp (.inr (mixed p q hq h) : Idx e d) = p := by simp only [xp,mixed]; omega

theorem yp_mixed (hq : 0 < q) (h : p+q < d) :
    yp (.inr (mixed p q hq h) : Idx e d) = q := by simp only [yp,mixed]; omega

theorem P_basis (i : Fin e) : P B (i.val+1) = B (.inl i) := by
  rw [P,dif_pos ⟨by omega,i.isLt⟩]; rfl

theorem P_stop (h : e < p) : P B p = 0 := dif_neg (by omega)

@[simp] theorem W_zero (p : ℕ) : W B c p 0 = P B p := by simp [W]

theorem W_mixed (hq : 0 < q) (h : p+q < d) :
    W B c p q = B (.inr (mixed p q hq h)) := by simp [W,hq,h]

theorem W_edge (hq : 0 < q) (h : p+q = d) : W B c p q = c q • P B e := by
  simp [W,hq,h]

theorem W_stop (hq : 0 < q) (h : d < p+q) : W B c p q = 0 := by
  simp [W,hq,h.not_ge,h.ne',h.not_gt,show ¬ p+q < d by omega]

theorem W_high (hd : d ≤ e) (h : e < p+q) : W B c p q = 0 := by
  by_cases hq : 0 < q
  · exact W_stop B c hq (hd.trans_lt h)
  rw [show q = 0 by omega,W_zero,P_stop B (by omega)]

theorem W_basis (i : Idx e d) : W B c (xp i) (yp i) = B i := by
  rcases i with i | ⟨j,i⟩
  · exact (W_zero B c _).trans (P_basis B i)
  simp only [xp,yp]
  rw [W_mixed B c (by omega) (by omega)]
  congr 2
  apply Sigma.ext
  · apply Fin.ext
    simp only [mixed]
    omega
  · apply (Fin.heq_ext_iff (by simp only [mixed]; omega)).mpr
    simp [mixed]

def law := Words.table B fun i j ↦ W B c (xp i+xp j) (yp i+yp j)

theorem law_basis (i j) : law B c (B i) (B j) = W B c (xp i+xp j) (yp i+yp j) :=
  Words.table_apply B _ _ _

theorem comm (x y : Vec m) : law B c x y = law B c y x := by
  apply Words.comm B _ x y
  intro i j
  rw [law_basis,law_basis,Nat.add_comm (xp i),Nat.add_comm (yp i)]

theorem shift (hd : 2 ≤ d) (he : d ≤ e) (f : Vec m →ₗ[ℂ] Vec m)
    (hrs : 0 < r+s) (hf : ∀ i, f (B i) = W B c (xp i+r) (yp i+s))
    (hpq : 0 < p+q) : f (W B c p q) = W B c (p+r) (q+s) := by
  have hp (n : ℕ) (hn : 0 < n) (hu : n ≤ e) : f (P B n) = W B c (n+r) s := by
    rw [P,dif_pos ⟨hn,hu⟩,hf,xp,yp,Nat.sub_add_cancel hn,Nat.zero_add]
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero, Nat.zero_add]
    by_cases h : p ≤ e
    · exact hp p hpq h
    rw [P_stop B (by omega),map_zero,W_high B c he (by omega)]
  rcases lt_trichotomy (p+q) d with h|h|h
  · rw [W_mixed B c hq h,hf,xp_mixed,yp_mixed]
  · rw [W_edge B c hq h,map_smul,hp e (by omega) le_rfl,
      W_high B c he (by omega),smul_zero,W_stop B c (by omega) (by omega)]
  rw [W_stop B c hq h,map_zero,W_stop B c (by omega) (by omega)]

theorem mul (hd : 2 ≤ d) (he : d ≤ e) (hpq : 0 < p+q) (hrs : 0 < r+s) :
    law B c (W B c p q) (W B c r s) = W B c (p+r) (q+s) := by
  rw [comm]
  refine shift B c hd he _ hrs ?_ hpq
  intro i
  rw [comm,Nat.add_comm (xp i),Nat.add_comm (yp i)]
  apply shift B c hd he _ (pos i) _ hrs
  intro j
  rw [law_basis,Nat.add_comm (xp i),Nat.add_comm (yp i)]

theorem assoc (hd : 2 ≤ d) (he : d ≤ e) (x y z : Vec m) :
    law B c (law B c x y) z = law B c x (law B c y z) := by
  apply Words.assoc B _ x y z
  intro i j k
  have h := pos i
  have h' := pos j
  have h'' := pos k
  rw [law_basis,law_basis,← W_basis B c i,← W_basis B c k,
    mul B c hd he (by omega) h'',mul B c hd he h (by omega),
    Nat.add_assoc,Nat.add_assoc (yp i)]

theorem word_mem (he : d ≤ e) {t : ℕ} (h : t < p+q) :
    W B c p q ∈ Words.layer B degree t := by
  have hp {i : ℕ} (ht : t < i) : P B i ∈ Words.layer B degree t := by
    rcases le_or_gt i e with hu | hu
    · rw [P,dif_pos ⟨by omega,hu⟩]
      exact Words.word_mem _ _ _ (by simp only [degree]; omega)
    rw [P_stop B hu]
    exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero]; exact hp h
  rcases lt_trichotomy (p+q) d with hl|hl|hl
  · rw [W_mixed B c hq hl]
    exact Words.word_mem _ _ _ (by simp only [degree,mixed]; omega)
  · rw [W_edge B c hq hl]
    exact Submodule.smul_mem _ _ (hp (by omega))
  rw [W_stop B c hq hl]
  exact Submodule.zero_mem _

theorem reach (hd : 2 ≤ d) (he : d ≤ e) {t : ℕ} (h : t < p+q) :
    W B c p q ∈ powerFromOne (law B c) t := by
  induction t generalizing p q with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hh := law_mul_mem (W B c 0 1) (ih (by omega : t < 0+q))
        rw [mul B c hd he (by omega) (by omega), Nat.add_comm 1 q] at hh
        exact hh
    | succ p =>
      have hh := law_mul_mem (W B c 1 0) (ih (by omega : t < p+q))
      rw [mul B c hd he (by omega) (by omega),Nat.add_comm 1 p,Nat.zero_add] at hh
      exact hh

theorem powers (hd : 2 ≤ d) (he : d ≤ e) (t : ℕ) :
    powerFromOne (law B c) t = Words.layer B degree t := by
  apply Words.powers
  · intro i j
    rw [law_basis]
    exact word_mem B c he (by have := pos i; have := degree_eq j; omega)
  intro i t ht
  rw [← W_basis B c i]
  exact reach B c hd he (by rw [degree_eq]; omega)

theorem poly {f : ℂ → Coeff} (hf : ∀ i, ScalarCurve (fun t ↦ f t i)) :
    PolynomialCurve (fun t ↦ law B (f t)) := by
  apply curve_on_basis B
  intro i j
  simp only [law_basis, W]
  split
  · split
    · exact VecCurve.const _
    split
    · exact VecCurve.smul (hf _) (VecCurve.const _)
    exact VecCurve.const _
  exact VecCurve.const _

end TerminalGeometry.ScalarTail

end

end ScalarTable

section ScalarModels

/-! Passing between the monomial basis and generators of a local algebra. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace TerminalGeometry

namespace Words

variable {ι : Type} [Fintype ι] {A : LocalModel} {x y : A.carrier}
  {H : HF} {β : Law (radicalDim H)}

theorem models_pair (ha : HasHilbert A H) (g : Gen A x y)
    (B : Basis ι ℂ (Vec (radicalDim H))) (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier)
    (hx : x ∈ LinearMap.range f) (hy : y ∈ LinearMap.range f)
    (hb : ∀ i, f (B i) ∈ maximal A)
    (hm : ∀ i j, f (β (B i) (B j)) = f (B i)*f (B j)) : ModelsLaw A β := by
  apply models B f _ (by simp [ha.power_rank,radicalDim]) hm
  have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  apply le_antisymm
  · rw [he, Submodule.span_le, powerSpace, pow_one]
    rintro _ ⟨i,rfl⟩
    exact hb i
  apply g.span ha.2.2.1 _ hx hy
  apply Submodule.mul_le.mp
  conv_lhs => rw [he, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  exact ⟨_,hm i j⟩

end Words

namespace ScalarTail

structure Presented (A : LocalModel) (x y : A.carrier) (e d : ℕ) (c : Coeff) : Prop where
  gen : Gen A x y
  nil : maximal A^(e+1) = ⊥
  top : ∀ p q : ℕ, 0 < q → p+q = d → x^p*y^q = c q • x^e

variable {e d m p q : ℕ} {A : LocalModel} {x y : A.carrier} {c : Coeff}
  (B : Frame e d m)

def read (A : LocalModel) (x y : A.carrier) :=
  B.constr ℂ (fun i ↦ x^(xp i)*y^(yp i))

theorem read_basis (A : LocalModel) (x y : A.carrier) (i) :
    read B A x y (B i) = x^(xp i)*y^(yp i) := Basis.constr_basis _ _ _ _

namespace Presented

variable (w : Presented A x y e d c)
include w

theorem vanish (hd : 1 ≤ d) (hq : 0 < q) (hl : d < p+q) : x^p*y^q = 0 := by
  obtain ⟨hx,hy⟩ := w.gen.vanish w.nil
  rcases le_or_gt q d with hi|hi
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : d-q+1 ≤ p)
    rw [hr,pow_add,mul_right_comm,pow_succ,mul_right_comm _ x (y^q),
      w.top _ _ hq (Nat.sub_add_cancel hi),smul_mul_assoc,← pow_succ,hx,smul_zero,zero_mul]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
  have he := w.top 0 d hd (Nat.zero_add _)
  rw [pow_zero,one_mul] at he
  rw [hr,pow_add,pow_succ,he,smul_mul_assoc,hy,smul_zero,zero_mul,mul_zero]

theorem readP (hp : 0 < p) : read B A x y (P B p) = x^p := by
  rcases le_or_gt p e with h|h
  · rw [P,dif_pos ⟨hp,h⟩,read_basis,xp,yp,pow_zero,mul_one,Nat.sub_add_cancel hp]
  rw [P_stop B h,map_zero,pow_eq_zero_of_le h (w.gen.vanish w.nil).1]

theorem readW (hd : 2 ≤ d) (he : d ≤ e) (hp : 0 < p+q) :
    read B A x y (W B c p q) = x^p*y^q := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero,w.readP B (by omega : 0 < p),pow_zero,mul_one]
  rcases lt_trichotomy (p+q) d with h|h|h
  · rw [W_mixed B c hq h,read_basis,xp_mixed,yp_mixed]
  · rw [W_edge B c hq h,map_smul,w.readP B (by omega),w.top _ _ hq h]
  rw [W_stop B c hq h,map_zero,w.vanish (by omega) hq h]

theorem models {H : HF} (B : Frame e d (radicalDim H)) (ha : HasHilbert A H)
    (hd : 2 ≤ d) (he : d ≤ e) : ModelsLaw A (law B c) := by
  refine Words.models_pair ha w.gen B (read B A x y) ?_ ?_ ?_ ?_
  · exact ⟨P B 1, by rw [w.readP B (by decide),pow_one]⟩
  · exact ⟨W B c 0 1,by rw [w.readW B hd he (by decide),pow_zero,pow_one,one_mul]⟩
  · intro i
    rw [read_basis]
    have h : x^(xp i)*y^(yp i) ∈ maximal A^(xp i+yp i) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow w.gen.left _) (Ideal.pow_mem_pow w.gen.right _)
    exact Ideal.pow_le_self (pos i).ne' h
  intro i j
  rw [law_basis,w.readW B hd he (by have := pos i; omega),read_basis,read_basis,
    pow_add,pow_add,mul_mul_mul_comm]

end Presented

/-- A specified realization sends the two coordinate vectors to a presented pair. -/
theorem of_coordinates (hd : 2 ≤ d) (he : d ≤ e) (hn : maximal A^(e+1) = ⊥)
    {f : Vec m →ₗ[ℂ] A.carrier} (hr : LinearMap.range f = powerSpace A 1)
    (hf : ∀ u v, f (law B c u v) = f u * f v) :
    Presented A (f (P B 1)) (f (W B c 0 1)) e d c := by
  rw [← W_zero B c]
  let x := f (W B c 1 0)
  let y := f (W B c 0 1)
  have hw (p q : ℕ) (hpq : 0 < p+q) : f (W B c p q) = x^p*y^q := by
    induction p generalizing q with
    | zero =>
      rw [pow_zero,one_mul]
      have hq : 1 ≤ q := by omega
      clear hpq
      induction q,hq using Nat.le_induction with
      | base => rw [pow_one]
      | succ q hq ih =>
        rw [← mul B c hd he (by omega : 0 < 0+q) (by decide : 0 < 0+1),hf,ih,pow_succ]
    | succ p ih =>
      by_cases h : 0 < p+q
      · rw [show W B c (p+1) q = law B c (W B c p q) (W B c 1 0) from
          (mul B c hd he h (by decide : 0 < 1+0)).symm,hf,ih _ h,pow_succ,mul_right_comm]
      obtain ⟨rfl,rfl⟩ := show p = 0 ∧ q = 0 by omega
      rw [pow_zero,mul_one,pow_one]
  have hm (v : Vec m) : f v ∈ maximal A := by
    have hv : f v ∈ LinearMap.range f := ⟨v,rfl⟩
    rw [hr,powerSpace,pow_one] at hv
    exact hv
  change Presented A x y e d c
  refine ⟨⟨hm _,hm _,?_⟩,hn,?_⟩
  · intro z hz
    apply Ideal.mem_span_pair.mp
    let I := Ideal.span ({x,y} : Set A.carrier)
    have hh : LinearMap.range f ≤ I.restrictScalars ℂ := by
      rw [LinearMap.range_eq_map,← B.span_eq,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [← W_basis B c i,hw _ _ (pos i)]
      by_cases h : xp i = 0
      · have hq : yp i ≠ 0 := by have := pos i; omega
        exact Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I
          (show y ∈ I from Ideal.subset_span (by simp)) _ (Nat.pos_of_ne_zero hq))
      exact Ideal.mul_mem_right _ I (Ideal.pow_mem_of_mem I
        (show x ∈ I from Ideal.subset_span (by simp)) _ (Nat.pos_of_ne_zero h))
    rw [hr,powerSpace,pow_one] at hh
    exact hh hz
  intro p q hq heq
  have hx := hw e 0 (by omega)
  rw [W_zero, pow_zero, mul_one] at hx
  rw [← hw _ _ (by omega : 0 < p+q), W_edge B c hq heq, map_smul, hx]

theorem of_models (hd : 2 ≤ d) (he : d ≤ e) (hn : maximal A^(e+1) = ⊥)
    (h : ModelsLaw A (law B c)) : ∃ x y, Presented A x y e d c := by
  obtain ⟨f,_,hr,hf⟩ := h
  exact ⟨_,_,of_coordinates B hd he hn hr hf⟩

theorem mem_of_one {H : HF} (B : Frame e d (radicalDim H)) (hd : 2 ≤ d) (he : d ≤ e)
    (hm : law B c ∈ X H) (c' : Coeff) : law B c' ∈ X H := by
  obtain ⟨hw,_,_,hn,hr⟩ := hm
  refine ⟨hw,comm _ _,assoc B c' hd he,?_,?_⟩
  · rwa [powers B c' hd he,← powers B c hd he]
  intro t ht
  rw [powers B c' hd he,← powers B c hd he,hr t ht]

end ScalarTail
end TerminalGeometry

end

end ScalarModels

section ScalarFamily

/-! Realization and polynomial arcs for the two binary scalar tails. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module Filter
namespace TerminalGeometry.ScalarTail

variable {e d : ℕ} {A : LocalModel} {H : HF} {a b c : ℂ} {f g : Coeff}

def Form (A : LocalModel) (e d : ℕ) (f : Coeff) := ∃ x y, Presented A x y e d f

theorem Form.scale (w : Form A e d f) (hd : d < e)
    {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : ∀ q, 0 < q → q ≤ d → t^q*f q = u*g q) : Form A e d g := by
  obtain ⟨x,y,w⟩ := w
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < e-d)
  have hr0 : r ≠ 0 := fun he ↦ hu (by rw [← hr,he,zero_pow (by omega)])
  let φ := algebraMap ℂ A.carrier
  have hv := (isUnit_iff_ne_zero.mpr hr0).map φ
  refine ⟨_,_,((w.gen.swap.scale hv).swap.scale
    ((isUnit_iff_ne_zero.mpr (mul_ne_zero hr0 ht)).map φ)),w.nil,?_⟩
  intro p q hq hp
  have hh : r^p*(r*t)^q*f q = g q*r^e := by
    rw [mul_pow,← mul_assoc,← pow_add,hp,mul_assoc,h q hq (by omega),← hr]
    calc
      _ = g q*(r^d*r^(e-d)) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hd.le]
  simp only [φ,mul_pow,mul_mul_mul_comm _ (x^p),w.top p q hq hp,Algebra.smul_def,
    ← map_pow,← mul_assoc,← map_mul]
  rw [← hh,mul_pow r t,← mul_assoc]

def cubic (a b c : ℂ) : Coeff := fun q ↦ if q = 1 then a else if q = 2 then b else c
def quartic (a b c : ℂ) : Coeff := fun q ↦ if q = 1 then 0 else cubic a b c (q-1)

theorem cubic_iff (hn : maximal A^(e+1) = ⊥) :
    Form A e 3 (cubic a b c) ↔ ∃ x y, Gen A x y ∧
      x^2*y = a • x^e ∧ x*y^2 = b • x^e ∧ y^3 = c • x^e := by
  constructor
  · rintro ⟨x,y,w⟩
    exact ⟨x,y,w.gen,by simpa using w.top 2 1 (by decide) rfl,
      by simpa using w.top 1 2 (by decide) rfl,by simpa using w.top 0 3 (by decide) rfl⟩
  rintro ⟨x,y,h,h1,h2,h3⟩
  refine ⟨x,y,h,hn,?_⟩
  intro p q hq hp
  rcases (by omega : p = 2 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 0 ∧ q = 3) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cubic,h1,h2,h3]

theorem quartic_iff (hn : maximal A^(e+1) = ⊥) :
    Form A e 4 (quartic a b c) ↔ Quartic.Form A e a b c := by
  constructor
  · rintro ⟨x,y,w⟩
    refine ⟨x,y,w.gen,?_,?_,?_,?_⟩
    · simpa [quartic] using w.top 3 1 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 2 2 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 1 3 (by decide) rfl
    · simpa [quartic,cubic,Algebra.smul_def] using w.top 0 4 (by decide) rfl
  rintro ⟨x,y,h,h0,h1,h2,h3⟩
  refine ⟨x,y,h,hn,?_⟩
  intro p q hq hp
  rcases (by omega : p = 3 ∧ q = 1 ∨ p = 2 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨ p = 0 ∧ q = 4)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [quartic,cubic,h0,h1,h2,h3,Algebra.smul_def]

structure Family (H : HF) (e d : ℕ) : Prop where
  start : 2 ≤ d
  bound : d ≤ e
  last : lastDegree H = e
  card : e + Fintype.card (Mixed d) = radicalDim H
  exists_model : Realizable H
  normal : ∀ {A}, HasHilbert A H → ∃ a b c, Form A e d
    (if d = 3 then cubic a b c else quartic a b c)

theorem family3 (s : ℕ) : Family (Cubic.F s) (s+3) 3 := by
  refine ⟨by decide,by omega,Cubic.deg _,?_,?_,?_⟩
  · rw [show Fintype.card (Mixed 3) = 3 by decide]
    simp [radicalDim,Cubic.F,block,List.sum_replicate]
    omega
  · have h : f5 (Cubic.F s) = true := by
      simp [f5,Cubic.F,block,List.replicate_succ]
    exact (admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,h]))).realizable
  intro A ha
  obtain ⟨x,y,i,j,k,h,h1,h2,h3⟩ := Cubic.normal ha
  have hn := ha.2.2.1
  rw [Cubic.deg] at hn
  exact ⟨_,_,_,(cubic_iff hn).mpr ⟨x,y,h,h1,h2,h3⟩⟩

theorem family4 (s : ℕ) : Family (Quartic.F s) (s+5) 4 := by
  refine ⟨by decide,by omega,Quartic.deg _,?_,?_,?_⟩
  · rw [show Fintype.card (Mixed 4) = 6 by decide]
    simp [radicalDim,Quartic.F,block,List.sum_replicate]
    omega
  · have h : f6 (Quartic.F s) = true := by
      simp [f6,Quartic.F,block,List.replicate_succ]
    exact (admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,h]))).realizable
  intro A ha
  obtain ⟨i,j,k,h⟩ := Quartic.normal ha
  have hn := ha.2.2.1
  rw [Quartic.deg] at hn
  exact ⟨_,_,_,(quartic_iff hn).mpr h⟩

namespace Family
variable (h : Family H e d) (B : Frame e d (radicalDim H))
include h

theorem frame : Nonempty (Frame e d (radicalDim H)) := by
  have he : Fintype.card (Idx e d) = Fintype.card (Fin (radicalDim H)) := by
    simp only [Idx,Fintype.card_sum,Fintype.card_fin,h.card]
  exact ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq he).symm⟩

theorem mem (f : Coeff) : law B f ∈ X H := by
  obtain ⟨A,ha⟩ := h.exists_model
  obtain ⟨_,_,_,_,_,w⟩ := h.normal ha
  exact mem_of_one B h.start h.bound (ModelsLaw.mem_X (w.models B ha h.start h.bound) ha) f

theorem curve {l : ℂ → Coeff} (hp : ∀ q, ScalarCurve (fun t ↦ l t q))
    (ho : ∀ᶠ t in cofinite, ∀ {A}, HasHilbert A H → Form A e d (l t) → Form A e d f) :
    Degenerates (law B f) (law B (l 0)) := by
  refine closure_of_curve (poly B hp) ?_ 0
  filter_upwards [ho] with t ht
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ (h.mem B (l t))
  have hn := ha.2.2.1
  rw [h.last] at hn
  obtain ⟨x,y,w⟩ := ht ha (of_models B h.start h.bound hn hm)
  exact (isomorphic_iff_lawOrbit (w.models B ha h.start h.bound) hm).mp ⟨AlgEquiv.refl⟩

end Family

theorem Form.nil {A e d f} (w : Form A e d f) : maximal A^(e+1) = ⊥ := by
  obtain ⟨_,_,w⟩ := w
  exact w.nil

theorem poly_cubic {a b c : ℂ → ℂ} (ha : ScalarCurve a) (hb : ScalarCurve b)
    (hc : ScalarCurve c) (q : ℕ) : ScalarCurve (fun t ↦ cubic (a t) (b t) (c t) q) := by
  by_cases h : q = 1
  · simpa only [cubic,if_pos h]
  by_cases h' : q = 2
  · simpa only [cubic,if_neg h,if_pos h']
  simpa only [cubic,if_neg h,if_neg h']

end TerminalGeometry.ScalarTail

end

end ScalarFamily

section TerminalQuartic

/-!
# Presentations of the terminal binary quartic

The five entries are the coefficients of x^4, x³y, x²y², xy³, y^4
in a generator of the socle line m^4. The companion's choice of a
root sets the last entry to zero.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace TerminalGeometry.TerminalQuartic

abbrev H := Lifting.Short

@[ext] structure Q where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ

instance : Zero Q := ⟨⟨0,0,0,0,0⟩⟩

variable {A : LocalModel} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

def Has (A : LocalModel) (q : Q) : Prop :=
  ∃ x y z : A.carrier, Gen A x y ∧
    x^4 = algebraMap ℂ A.carrier q.a*z ∧ x^3*y = algebraMap ℂ A.carrier q.b*z ∧
    x^2*y^2 = algebraMap ℂ A.carrier q.c*z ∧
    x*y^3 = algebraMap ℂ A.carrier q.d*z ∧ y^4 = algebraMap ℂ A.carrier q.e*z

theorem with_root (ha : HasHilbert A H) : ∃ a b c d, Has A ⟨a,b,c,d,0⟩ := by
  obtain ⟨x,y,z,a,b,c,d,h⟩ := Lifting.fourth ha
  exact ⟨a,b,c,d,x,y,z,h.gen,h.h₀,h.h₁,h.h₂,h.h₃,by simpa using h.h₄⟩

theorem nonvanishing (ha : HasHilbert A H) {x y : A.carrier} (h : Gen A x y)
    (h₀ : x^4 = 0) (h₁ : x^3*y = 0) (h₂ : x^2*y^2 = 0)
    (h₃ : x*y^3 = 0) (h₄ : y^4 = 0) : False := by
  obtain ⟨u,v,g,hu⟩ := Quartic.fourth h (e := 4) ha.2.2.1 ha.2.1 le_rfl
  obtain ⟨r,s,rfl⟩ := h.write u g.left
  have hz : (r*x+s*y)^4 = 0 := by
    linear_combination r^4*h₀ + 4*r^3*s*h₁ + 6*r^2*s^2*h₂ + 4*r*s^3*h₃ + s^4*h₄
  exact hu (hz.symm ▸ Ideal.zero_mem _)

theorem Has.ne_zero (h : Has A q) (ha : HasHilbert A H) : q ≠ 0 := by
  rintro rfl
  change Has A ⟨0,0,0,0,0⟩ at h
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  exact nonvanishing ha hg (by simpa using h₀) (by simpa using h₁)
    (by simpa using h₂) (by simpa using h₃) (by simpa using h₄)

def Q.swap (q : Q) : Q := ⟨q.e,q.d,q.c,q.b,q.a⟩

def Q.shear (q : Q) (t : ℂ) : Q :=
  ⟨q.a+4*t*q.b+6*t^2*q.c+4*t^3*q.d+t^4*q.e,
    q.b+3*t*q.c+3*t^2*q.d+t^3*q.e,q.c+2*t*q.d+t^2*q.e,q.d+t*q.e,q.e⟩

theorem Has.swap (h : Has A q) : Has A q.swap := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨y,x,z,hg.swap,h₄,(mul_comm _ _).trans h₃,(mul_comm _ _).trans h₂,
    (mul_comm _ _).trans h₁,h₀⟩

theorem Has.shear (h : Has A q) (t : ℂ) : Has A (q.shear t) := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨_,_,z,Lifting.genAdd hg (φ t),?_,?_,?_,?_,h₄⟩
  all_goals simp only [Q.shear,map_add,map_mul,map_pow,map_ofNat]
  · linear_combination h₀ + 4*φ t*h₁ + 6*φ t^2*h₂ + 4*φ t^3*h₃ + φ t^4*h₄
  · linear_combination h₁ + 3*φ t*h₂ + 3*φ t^2*h₃ + φ t^3*h₄
  · linear_combination h₂ + 2*φ t*h₃ + φ t^2*h₄
  linear_combination h₃ + φ t*h₄

end TerminalGeometry.TerminalQuartic

end

end TerminalQuartic

section QuarticSubstitution

/-!
# Evaluating quartics under arbitrary linear substitutions

The determinant may vanish. This is important for polynomial tests
at arbitrary radical vectors.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

def Q.change (q : Q) (r s t u : ℂ) : Q :=
  ⟨r^4*q.a + 4*r^3*s*q.b + 6*r^2*s^2*q.c + 4*r*s^3*q.d + s^4*q.e,
    r^3*t*q.a + (r^3*u+3*r^2*s*t)*q.b + (3*r^2*s*u+3*r*s^2*t)*q.c + (3*r*s^2*u+s^3*t)*q.d + s^3*u*q.e,
    r^2*t^2*q.a + (2*r*s*t^2+2*r^2*t*u)*q.b +
      (s^2*t^2+4*r*s*t*u+r^2*u^2)*q.c + (2*s^2*t*u+2*r*s*u^2)*q.d + s^2*u^2*q.e,
    r*t^3*q.a + (s*t^3+3*r*t^2*u)*q.b + (3*s*t^2*u+3*r*t*u^2)*q.c + (3*s*t*u^2+r*u^3)*q.d + s*u^3*q.e,
    t^4*q.a + 4*t^3*u*q.b + 6*t^2*u^2*q.c + 4*t*u^3*q.d + u^4*q.e⟩

def Q.times (q : Q) (l : ℂ) : Q := ⟨q.a*l,q.b*l,q.c*l,q.d*l,q.e*l⟩

variable {A : LocalModel} {x y z : A.carrier} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

structure Values {A : LocalModel} (x y z : A.carrier) (q : Q) : Prop where
  h₀ : x^4 = algebraMap ℂ A.carrier q.a*z
  h₁ : x^3*y = algebraMap ℂ A.carrier q.b*z
  h₂ : x^2*y^2 = algebraMap ℂ A.carrier q.c*z
  h₃ : x*y^3 = algebraMap ℂ A.carrier q.d*z
  h₄ : y^4 = algebraMap ℂ A.carrier q.e*z

theorem Values.change (h : Values (A := A) x y z q) (r s t u : ℂ) :
    Values (A := A) (φ r*x+φ s*y) (φ t*x+φ u*y) z (q.change r s t u) := by
  constructor
  all_goals simp only [Q.change,map_add,map_mul,map_pow,map_ofNat]
  · linear_combination φ r^4*h.h₀ +
      4*φ r^3*φ s*h.h₁ +
      6*φ r^2*φ s^2*h.h₂ +
      4*φ r*φ s^3*h.h₃ +
      φ s^4*h.h₄
  · linear_combination φ r^3*φ t*h.h₀ +
      (φ r^3*φ u+3*φ r^2*φ s*φ t)*h.h₁ +
      (3*φ r^2*φ s*φ u+3*φ r*φ s^2*φ t)*h.h₂ +
      (3*φ r*φ s^2*φ u+φ s^3*φ t)*h.h₃ +
      φ s^3*φ u*h.h₄
  · linear_combination φ r^2*φ t^2*h.h₀ +
      (2*φ r*φ s*φ t^2+2*φ r^2*φ t*φ u)*h.h₁ +
      (φ s^2*φ t^2+4*φ r*φ s*φ t*φ u+φ r^2*φ u^2)*h.h₂ +
      (2*φ s^2*φ t*φ u+2*φ r*φ s*φ u^2)*h.h₃ +
      φ s^2*φ u^2*h.h₄
  · linear_combination φ r*φ t^3*h.h₀ +
      (φ s*φ t^3+3*φ r*φ t^2*φ u)*h.h₁ +
      (3*φ s*φ t^2*φ u+3*φ r*φ t*φ u^2)*h.h₂ +
      (3*φ s*φ t*φ u^2+φ r*φ u^3)*h.h₃ +
      φ s*φ u^3*h.h₄
  · linear_combination φ t^4*h.h₀ +
      4*φ t^3*φ u*h.h₁ +
      6*φ t^2*φ u^2*h.h₂ +
      4*φ t*φ u^3*h.h₃ +
      φ u^4*h.h₄

end TerminalGeometry.TerminalQuartic

end

end QuarticSubstitution

section QuarticLeading

/-!
# Only the linear parts contribute in the fourth layer
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace TerminalGeometry.TerminalQuartic

variable {A : LocalModel} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

structure Leading {A : LocalModel} (x u : A.carrier) : Prop where
  left : x ∈ maximal A
  right : u ∈ maximal A
  error : x-u ∈ maximal A ^ 2

variable {x y z w u v r s : A.carrier}

theorem leading (h : Gen A x y) (hu : u ∈ maximal A) :
    ∃ a b : ℂ, Leading (A := A) u (φ a*x+φ b*y) := by
  obtain ⟨p,t,rfl⟩ := h.write u hu
  obtain ⟨a,ha⟩ := A.sub_scalar_mem p
  obtain ⟨b,hb⟩ := A.sub_scalar_mem t
  refine ⟨a,b,hu,Ideal.add_mem _ (Ideal.mul_mem_left _ _ h.left)
    (Ideal.mul_mem_left _ _ h.right),?_⟩
  rw [show p*x+t*y-(φ a*x+φ b*y) = (p-φ a)*x+(t-φ b)*y by ring,sq]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha h.left) (Ideal.mul_mem_mul hb h.right)

theorem kill_error (ha : HasHilbert A H) (hx : x ∈ maximal A ^ 2)
    (hy : y ∈ maximal A) (hz : z ∈ maximal A) (hw : w ∈ maximal A) :
    x*y*z*w = 0 := by
  have h : x*y*z*w ∈ maximal A ^ 5 := by
    rw [pow_succ,pow_succ,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz) hw
  rwa [show maximal A ^ 5 = ⊥ from ha.2.2.1,Ideal.mem_bot] at h

theorem four_congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (hz : Leading (A := A) z r) (hw : Leading (A := A) w s) :
    x*y*z*w = u*v*r*s := by
  linear_combination kill_error ha hx.error hy.left hz.left hw.left +
    kill_error ha hy.error hx.right hz.left hw.left +
    kill_error ha hz.error hx.right hy.right hw.left +
    kill_error ha hw.error hx.right hy.right hz.right

theorem Values.congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (h : Values (A := A) u v z q) : Values (A := A) x y z q := by
  constructor
  · rw [← h.h₀]
    simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hx hx hx hx
  · rw [← h.h₁]
    simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hx hx hx hy
  · rw [← h.h₂]
    simpa only [sq,mul_assoc] using four_congr ha hx hx hy hy
  · rw [← h.h₃]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using four_congr ha hx hy hy hy
  rw [← h.h₄]
  simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hy hy hy hy

theorem Values.evaluate (h : Values (A := A) x y z q) (ha : HasHilbert A H)
    (g : Gen A x y) (hu : u ∈ maximal A) (hv : v ∈ maximal A) :
    ∃ a b c d, Values (A := A) u v z (q.change a b c d) := by
  obtain ⟨a,b,he⟩ := leading g hu
  obtain ⟨c,d,hf⟩ := leading g hv
  exact ⟨a,b,c,d,Values.congr ha he hf (h.change _ _ _ _)⟩

end TerminalGeometry.TerminalQuartic

end

end QuarticLeading

section MovingKernel

/-!
# Lifting vectors in a kernel under specialization

Let S be a polynomial family of linear maps, c the special point, and
K = ker S(c). A polynomial family Q, equal to the identity at c, carries K
into every subspace of ker S(z) of dimension dim K. When the kernel jumps
the constructed map vanishes. This permits rank tests on moving kernels
using just the polynomial rank test on the ambient space.
-/

noncomputable section
open HilbertModality Module Matrix
namespace TerminalGeometry

variable {d : ℕ}

abbrev EndVec (d : ℕ) := Vec d →ₗ[ℂ] Vec d
def PolynomialOperator (S : Law d → EndVec d) :=
  ∀ x i, PolyOn lawCoordinates (fun z ↦ S z x i)

theorem post_linear (f : Law d → Vec d) (h : ∀ i, PolyOn lawCoordinates (fun z ↦ f z i))
    (T : EndVec d) (j : Fin d) : PolyOn lawCoordinates (fun z ↦ T (f z) j) := by
  have he (z) : ∑ i, f z i • basisVector i = f z := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (f z)
  refine (PolyOn.sum (f := fun z i ↦ f z i * T (basisVector i) j)
    fun i ↦ (h i).mul (PolyOn.const _ _)).congr fun z ↦ ?_
  conv_rhs => rw [← he z, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

namespace MovingKernel

theorem generalized_inverse (f : EndVec d) :
    ∃ g : EndVec d, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r, hr⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨s.comp r, fun x ↦ ?_⟩
  have h : r (f x) = f.rangeRestrict x := DFunLike.congr_fun hr (f.rangeRestrict x)
  rw [LinearMap.comp_apply, h]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

/-- Completing a polynomial family of linear constraints by a projection
gives a square matrix with value one at the distinguished point. -/
theorem complete (S : Law d → EndVec d) (hS : PolynomialOperator S) (c : Law d) :
    ∃ T : Law d → EndVec d, PolynomialOperator T ∧ T c = LinearMap.id ∧
      ∀ z, (LinearMap.ker (S z)).map (T z) ≤ LinearMap.ker (S c) := by
  obtain ⟨g,hg⟩ := generalized_inverse (S c)
  let T := fun z ↦ LinearMap.id + g.comp (S z) - g.comp (S c)
  refine ⟨T, ?_, add_sub_cancel_right _ _, ?_⟩
  · intro x j
    exact ((PolyOn.const _ (x j)).add (post_linear (fun z ↦ S z x) (hS x) g j)).sub
      (PolyOn.const _ _)
  intro z y hy
  obtain ⟨x,hx,rfl⟩ := hy
  change S z x = 0 at hx
  rw [LinearMap.mem_ker]
  simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hx, map_zero, add_zero, map_sub, hg, sub_self]

def liftAt (M : Matrix (Fin d) (Fin d) ℂ) (x : Vec d) := M.det • M.adjugate.mulVec x

theorem liftAt_mem (T : EndVec d) {U K : Submodule ℂ (Vec d)}
    (hle : U.map T ≤ K) (hd : finrank ℂ U = finrank ℂ K)
    {x : Vec d} (hx : x ∈ K) : liftAt (LinearMap.toMatrix' T) x ∈ U := by
  let M := LinearMap.toMatrix' T
  have ht (v : Vec d) : M.mulVec v = T v := by
    simp only [← Matrix.toLin'_apply, M, toLin'_toMatrix']
  change liftAt M x ∈ U
  by_cases h : M.det = 0
  · rw [liftAt, h, zero_smul]
    exact U.zero_mem
  have hi : Function.Injective T := by
    intro u v e
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
      ((ht u).trans (e.trans (ht v).symm))
  have he : U.map T = K := Submodule.eq_of_le_of_finrank_eq hle
    ((Submodule.equivMapOfInjective T hi U).finrank_eq.symm.trans hd)
  rw [← he] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [liftAt, ← ht, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  exact U.smul_mem _ (U.smul_mem _ hy)

theorem lift (S : Law d → EndVec d) (hS : PolynomialOperator S) (c : Law d) :
    ∃ Q : Law d → Vec d → Vec d,
      (∀ x j, PolyOn lawCoordinates (fun z ↦ Q z x j)) ∧
      (∀ x, Q c x = x) ∧
      ∀ z (U : Submodule ℂ (Vec d)), U ≤ LinearMap.ker (S z) →
        finrank ℂ U = finrank ℂ (LinearMap.ker (S c)) →
        ∀ x ∈ LinearMap.ker (S c), Q z x ∈ U := by
  obtain ⟨T,hT,ht,hl⟩ := complete S hS c
  let M := fun z ↦ LinearMap.toMatrix' (T z)
  have hm : ∀ i j, PolyOn lawCoordinates (fun z ↦ M z i j) := by
    intro i j
    simp only [M, LinearMap.toMatrix'_apply]
    exact hT _ _
  refine ⟨fun z ↦ liftAt (M z), ?_, ?_, ?_⟩
  · intro x i
    exact (PolyOn.det hm).mul (PolyOn.sum
      (f := fun z j ↦ (M z).adjugate i j * x j)
      fun j ↦ (PolyOn.adjugate hm i j).mul (PolyOn.const _ _))
  · intro x
    simp [M, ht, liftAt]
  intro z U hU hd x hx
  exact liftAt_mem (T z) ((Submodule.map_mono hU).trans (hl z)) hd hx

end MovingKernel
end TerminalGeometry

end

end MovingKernel

section RestrictedProducts

/-!
# Rank tests for products on a moving subspace

At a specialization we can measure the square of a kernel, either by
itself or together with a fixed power of the radical. The source only
needs a subspace of matching dimension killed by every corresponding
operator. No hypothesis on constancy of rank away from the orbits is used.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {d : ℕ} {β γ : Law d} {g : Vec d ≃ₗ[ℂ] Vec d}

theorem map_powers (hg : ∀ x y, g (β x y) = γ (g x) (g y)) (t : ℕ) :
    powerFromOne γ t = (powerFromOne β t).map g.toLinearMap := by
  induction t with
  | zero =>
    rw [powerFromOne, powerFromOne, Submodule.map_top]
    exact (LinearMap.range_eq_top.mpr (show Function.Surjective g.toLinearMap from
      g.surjective)).symm
  | succ t ih =>
    rw [powerFromOne, powerFromOne, ih, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := g.surjective u
      exact ⟨_, ⟨u, y, hy, rfl⟩, hg u y⟩
    · rintro ⟨_, ⟨u, y, hy, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨y, hy, rfl⟩, hg u y⟩

def productsOf (β : Law d) (U : Submodule ℂ (Vec d)) :=
  Submodule.span ℂ (Set.range fun p : U × U ↦ β p.1 p.2)

theorem productsOf_le {U V : Submodule ℂ (Vec d)} :
    productsOf β U ≤ V ↔ ∀ x ∈ U, ∀ y ∈ U, β x y ∈ V := by
  rw [productsOf, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩,fun h z ⟨p,hp⟩ ↦
    hp ▸ h p.1 p.1.property p.2 p.2.property⟩

theorem mul_mem_products {U : Submodule ℂ (Vec d)} {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    β x y ∈ productsOf β U :=
  Submodule.subset_span ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

def PowerTest (x : Vec d) : ℕ → Law d → Vec d
  | 0, _ => x
  | n+1, z => z x (PowerTest x n z)

theorem powerTest_mem (x : Vec d) (n : ℕ) (z : Law d) :
    PowerTest x n z ∈ powerFromOne z n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih => exact law_mul_mem _ ih

theorem poly_powerTest (x : Vec d) (n : ℕ) :
    ∀ i, PolyOn lawCoordinates (fun z ↦ PowerTest x n z i) := by
  induction n with
  | zero => exact fun i ↦ PolyOn.const _ _
  | succ n ih =>
    exact PolyOn.law_apply (β := id) (u := fun _ ↦ x) (v := PowerTest x n)
      (PolyOn.coord _) (fun _ ↦ PolyOn.const _ _) ih

theorem Degenerates.products_le (h : Degenerates β γ)
    (U : Submodule ℂ (Vec d)) (x : Vec d) (n t : ℕ)
    (hβ : ∀ v ∈ powerFromOne β n, U ≤ LinearMap.ker (β v))
    (hγ : LinearMap.ker (γ (PowerTest x n γ)) = U) :
    finrank ℂ (productsOf γ U ⊔ powerFromOne γ t : Submodule ℂ (Vec d)) ≤
    finrank ℂ (productsOf β U ⊔ powerFromOne β t : Submodule ℂ (Vec d)) := by
  let S := fun z : Law d ↦ z (PowerTest x n z)
  have hs : PolynomialOperator S := fun v ↦ PolyOn.law_apply
    (β := id) (u := PowerTest x n) (v := fun _ ↦ v) (PolyOn.coord _)
    (poly_powerTest _ _) (fun _ ↦ PolyOn.const _ _)
  obtain ⟨Q,hQ,hid,hl⟩ := MovingKernel.lift S hs γ
  change LinearMap.ker (S γ) = U at hγ
  rw [hγ] at hl
  let f (z : Law d) := fun p : U × U ↦ z (Q z p.1) (Q z p.2)
  let F (z : Law d) := Sum.elim (f z) (LawSpace.product z t)
  have hp : ∀ a i, PolyOn lawCoordinates (fun z ↦ F z a i) := by
    rintro (p|w)
    · exact PolyOn.law_apply (β := id) (u := fun z ↦ Q z p.1) (v := fun z ↦ Q z p.2)
        (PolyOn.coord _) (hQ _) (hQ _)
    · exact LawSpace.poly_product (β := id) (PolyOn.coord _) t w
  have he (z) : Submodule.span ℂ (Set.range (F z)) =
      Submodule.span ℂ (Set.range (f z)) ⊔ powerFromOne z t := by
    dsimp only [F]
    rw [Set.Sum.elim_range, Submodule.span_union, LawSpace.power_eq_span]
  have hf : f γ = fun p : U × U ↦ γ p.1 p.2 := by simp only [f, hid]
  rw [productsOf, ← hf, ← he]
  apply h.rank_bound F hp
  rintro z ⟨g,hg⟩
  have hu : U.map g.toLinearMap ≤ LinearMap.ker (S z) := by
    intro w hw
    obtain ⟨v,hv,hv'⟩ : PowerTest x n z ∈ (powerFromOne β n).map g.toLinearMap :=
      map_powers hg n ▸ powerTest_mem x n z
    obtain ⟨u,hu,rfl⟩ := hw
    have hh : β v u = 0 := hβ v hv hu
    have hv'' : g v = PowerTest x n z := hv'
    change z (PowerTest x n z) (g u) = 0
    rw [← hv'', ← hg, hh, map_zero]
  have hq := hl z _ hu (g.finrank_map_eq U)
  rw [he, ← g.finrank_map_eq (productsOf β U ⊔ powerFromOne β t), Submodule.map_sup,
    ← map_powers hg]
  apply Submodule.finrank_mono
  refine sup_le_sup (Submodule.span_le.mpr ?_) le_rfl
  rintro _ ⟨p,rfl⟩
  obtain ⟨u,hu,hu'⟩ := hq _ p.1.property
  obtain ⟨v,hv,hv'⟩ := hq _ p.2.property
  refine ⟨β u v,mul_mem_products hu hv,?_⟩
  exact (hg u v).trans (congrArg₂ (fun a b ↦ z a b) hu' hv')

end TerminalGeometry

end

end RestrictedProducts

section PolynomialTests

/-!
# Polynomial identities under specialization

To test a product identity involving an element of the annihilator of a
power, move this element by a polynomial map which is the identity at
the special point. No equivariant choice of a basis is required.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry

variable {m : ℕ} {β γ : Law m} {u v : Law m → Vec m}

def PolyVector (u : Law m → Vec m) :=
  ∀ i, PolyOn lawCoordinates (fun z ↦ u z i)

theorem PolyVector.const (x : Vec m) : PolyVector (fun _ ↦ x) :=
  fun _ ↦ PolyOn.const _ _

theorem PolyVector.mul (hu : PolyVector u) (hv : PolyVector v) :
    PolyVector (fun z ↦ z (u z) (v z)) :=
  PolyOn.law_apply (β := id) (u := u) (v := v) (PolyOn.coord _) hu hv

theorem Degenerates.zero (h : Degenerates β γ) {p : Law m → ℂ}
    (hp : PolyOn lawCoordinates p) (hb : ∀ z ∈ lawOrbit β, p z = 0) : p γ = 0 := by
  obtain ⟨f,hf⟩ := hp
  exact (hf γ).trans (mem_lawClosure.mp h f (mem_equations.mpr
    fun z hz ↦ (hf z).symm.trans (hb z hz)))

theorem Degenerates.vanish (h : Degenerates β γ) (hu : PolyVector u)
    (hb : ∀ z ∈ lawOrbit β, u z = 0) : u γ = 0 := by
  funext i
  exact h.zero (hu i) (fun z hz ↦ by rw [hb z hz]; rfl)

theorem lift_vector (β γ : Law m) (U : Submodule ℂ (Vec m)) (x : Vec m) (n : ℕ)
    (hb : ∀ v ∈ powerFromOne β n, U ≤ LinearMap.ker (β v))
    (hc : LinearMap.ker (γ (PowerTest x n γ)) = U)
    {y : Vec m} (hy : y ∈ U) :
    ∃ f : Law m → Vec m, PolyVector f ∧ f γ = y ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (β a b) = z (g a) (g b)) →
        ∃ v ∈ U, g v = f z := by
  let S := fun z : Law m ↦ z (PowerTest x n z)
  have hs : PolynomialOperator S := fun v ↦
    (PolyVector.mul (u := PowerTest x n) (poly_powerTest x n) (PolyVector.const v))
  obtain ⟨Q,hQ,hid,hl⟩ := MovingKernel.lift S hs γ
  change LinearMap.ker (S γ) = U at hc
  rw [hc] at hl
  refine ⟨fun z ↦ Q z y,hQ y,hid y,?_⟩
  intro z g hg
  have hu : U.map g.toLinearMap ≤ LinearMap.ker (S z) := by
    intro w hw
    obtain ⟨v,hv,hv'⟩ : PowerTest x n z ∈ (powerFromOne β n).map g.toLinearMap :=
      map_powers hg n ▸ powerTest_mem x n z
    obtain ⟨a,ha,rfl⟩ := hw
    have hh : β v a = 0 := hb v hv ha
    have hv'' : g v = PowerTest x n z := hv'
    change z (PowerTest x n z) (g a) = 0
    rw [← hv'', ← hg, hh, map_zero]
  exact hl z _ hu (g.finrank_map_eq U) _ hy

end TerminalGeometry

end

end PolynomialTests

section ScalarKernel

/-! The annihilator of the d-th power, and the first-degree projection. -/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.ScalarTail

variable {e d m : ℕ} (B : Frame e d m) (c : Coeff)

def kept (i : Idx e d) : Prop := 0 < yp i ∨ e < xp i+d
def K := Submodule.span ℂ (B '' {i | kept i})

theorem pp {p q : ℕ} (hd : 2 ≤ d) (he : d ≤ e) (hp : 0 < p) (hq : 0 < q) :
    law B c (P B p) (P B q) = P B (p+q) := by
  simpa using mul B c hd he (show 0 < p+0 from hp) (show 0 < q+0 from hq)

theorem powerTest (hd : 2 ≤ d) (he : d ≤ e) (n : ℕ) :
    PowerTest (P B 1) n (law B c) = P B (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PowerTest,ih,pp B c hd he (by omega) (by omega),Nat.add_comm 1]

theorem annihilate (hd : 2 ≤ d) (he : d ≤ e)
    (u : Vec m) (hu : u ∈ powerFromOne (law B c) (d-1)) :
    K B ≤ LinearMap.ker (law B c u) := by
  rw [powers B c hd he] at hu
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change kept i at hi
  unfold kept at hi
  rw [SetLike.mem_coe,LinearMap.mem_ker,comm]
  suffices Words.layer B degree (d-1) ≤ LinearMap.ker (law B c (B i)) from this hu
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change d-1 ≤ degree j at hj
  rw [SetLike.mem_coe, LinearMap.mem_ker, law_basis]
  have := degree_eq j
  have := pos i
  by_cases h : 0 < yp i+yp j
  · exact W_stop B c h (by omega)
  exact W_high B c he (by omega)

theorem kernel (hd : 2 ≤ d) (he : d ≤ e) :
    LinearMap.ker (law B c (PowerTest (P B 1) (d-1) (law B c))) = K B := by
  apply le_antisymm _ (annihilate B c hd he _ (powerTest_mem _ _ _))
  rw [powerTest B c hd he, Nat.sub_add_cancel (by omega)]
  let R : EndVec m := B.constr ℂ fun i ↦ P B (xp i-d)
  let T : EndVec m := LinearMap.id - R.comp (law B c (P B d))
  have h : ⊤ ≤ (K B).comap T := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    by_cases hi : kept i
    · have hk : B i ∈ K B := Submodule.subset_span ⟨i,hi,rfl⟩
      have hm := annihilate B c hd he (P B d)
        (by rw [← W_zero B c];exact reach B c hd he (by omega)) hk
      rw [LinearMap.mem_ker] at hm
      simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hm,
        map_zero,sub_zero] using hk
    rcases i with i|⟨j,i⟩
    · simp only [kept,xp,yp] at hi
      have hl : d+(i.val+1) ≤ e := by omega
      simp only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
      have hp : law B c (P B d) (B (.inl i)) = P B (d+(i.val+1)) := by
        rw [← P_basis, pp B c hd he (by omega) (by omega)]
      rw [hp]
      have hR : R (P B (d+(i.val+1))) = B (.inl i) := by
        rw [P,dif_pos ⟨by omega,hl⟩]
        simp only [R,Basis.constr_basis,xp]
        rw [show d+(i.val+1)-1+1-d = i.val+1 by omega,P_basis]
      rw [hR,sub_self]
      exact Submodule.zero_mem _
    exact False.elim (hi (.inl (Nat.succ_pos _)))
  intro u hu
  have ht : T u ∈ K B := h Submodule.mem_top
  rw [LinearMap.mem_ker] at hu
  simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hu,
    map_zero,sub_zero] using ht

def Y := W B 0 0 1

theorem W_y (hd : 2 ≤ d) : W B c 0 1 = Y B := by
  rw [Y,W_mixed B c (by omega) (by omega),W_mixed B 0 (by omega) (by omega)]

theorem Y_mem (hd : 2 ≤ d) : Y B ∈ K B := by
  rw [Y,W_mixed B 0 (by omega) (by omega)]
  exact Submodule.subset_span ⟨.inr _,.inl (by rw [yp_mixed];decide),rfl⟩

theorem lift (f : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    ∃ F : Law m → Vec m, PolyVector F ∧ F (law B f) = Y B ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (law B c a b) = z (g a) (g b)) →
        ∃ v ∈ K B, g v = F z :=
  lift_vector _ _ _ _ _ (annihilate B c hd he) (kernel B f hd he) (Y_mem B hd)

def front : EndVec m :=
  B.constr ℂ fun i ↦ if xp i+yp i = 1 then B i else 0

theorem front_basis (i) :
    front B (B i) = if xp i+yp i = 1 then B i else 0 := Basis.constr_basis _ _ _ _

theorem front_decomp (v : Vec m) :
    ∃ a b : ℂ, front B v = a • P B 1 + b • Y B := by
  have hv : v ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    rw [front_basis]
    split
    next hi =>
      rw [← W_basis B 0 i]
      rcases (by omega : xp i = 1 ∧ yp i = 0 ∨ xp i = 0 ∧ yp i = 1) with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact ⟨1,0,by simp [hx,hy]⟩
      exact ⟨0,1,by simp [hx,hy,Y]⟩
    exact ⟨0,0,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,b,hu⟩ := hu
    obtain ⟨r,t,hv⟩ := hv
    exact ⟨a+r,b+t,by rw [map_add,hu,hv,add_smul,add_smul,add_add_add_comm]⟩
  | smul t u _ hu =>
    obtain ⟨a,b,hu⟩ := hu
    exact ⟨t*a,t*b,by rw [map_smul,hu,smul_add,smul_smul,smul_smul]⟩

theorem front_K (he : d < e) {v : Vec m} (hv : v ∈ K B) :
    ∃ b : ℂ, front B v = b • Y B := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    change 0 < yp i ∨ e < xp i+d at hi
    rw [front_basis]
    split
    · exact ⟨1,by rw [← W_basis B 0 i,show xp i = 0 by omega,show yp i = 1 by omega,one_smul];rfl⟩
    exact ⟨0,by simp⟩
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,hu⟩ := hu
    obtain ⟨b,hv⟩ := hv
    exact ⟨a+b,by rw [map_add,hu,hv,add_smul]⟩
  | smul t u _ hu =>
    obtain ⟨a,hu⟩ := hu
    exact ⟨t*a,by rw [map_smul,hu,smul_smul]⟩

end TerminalGeometry.ScalarTail

end

end ScalarKernel

section ScalarProducts

/-!
The d-fold product with two entries in K depends only on the linear
terms of all d arguments. If the tail ends in degree d, K is everything.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.ScalarTail

variable {m e d : ℕ} (B : Frame e d m) (c : Coeff)

theorem K_all (he : e ≤ d) (u : Vec m) : u ∈ K B := by
  suffices (⊤ : Submodule ℂ (Vec m)) ≤ K B from this Submodule.mem_top
  rw [← B.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i,show kept i by unfold kept; have := pos i; omega,rfl⟩

theorem P_ne (he : 0 < e) : P B e ≠ 0 := by
  rw [P,dif_pos ⟨he,le_rfl⟩]
  exact B.ne_zero _

def tri (β : Law m) (u v w : Vec m) := β (β u v) w
def quad (β : Law m) (u v w z : Vec m) := β (β u v) (β w z)

theorem tri_word {a b p q r s : ℕ} (hd : 2 ≤ d) (he : d ≤ e)
    (h : 0 < a+b) (h' : 0 < p+q) (h'' : 0 < r+s) :
    tri (law B c) (W B c a b) (W B c p q) (W B c r s) = W B c (a+p+r) (b+q+s) := by
  rw [tri,mul B c hd he h h',mul B c hd he (by omega) h'']

theorem quad_word {a b p q r s t u : ℕ} (hd : 2 ≤ d) (he : d ≤ e)
    (h : 0 < a+b) (h' : 0 < p+q) (h'' : 0 < r+s) (h''' : 0 < t+u) :
    quad (law B c) (W B c a b) (W B c p q) (W B c r s) (W B c t u) =
      W B c (a+p+(r+t)) (b+q+(s+u)) := by
  rw [quad,mul B c hd he h h',mul B c hd he h'' h''',mul B c hd he (by omega) (by omega)]

private theorem tri_basis (hd : d = 3) (he : d ≤ e) (i j k : Idx e d)
    (hi : kept i) (hj : kept j) :
    tri (law B c) (B i) (B j) (B k) =
      tri (law B c) (front B (B i)) (front B (B j)) (front B (B k)) := by
  have h := pos i
  have h' := pos j
  have h'' := pos k
  rw [front_basis,front_basis,front_basis]
  by_cases hl : xp i+yp i = 1 ∧ xp j+yp j = 1 ∧ xp k+yp k = 1
  · rw [if_pos hl.1,if_pos hl.2.1,if_pos hl.2.2]
  have hh : tri (law B c) (B i) (B j) (B k) = 0 := by
    rw [← W_basis B c i,← W_basis B c j,← W_basis B c k,
      tri_word B c (by omega) he h h' h'']
    unfold kept at hi hj
    by_cases hq : 0 < yp i + yp j + yp k
    · exact W_stop B c hq (by omega)
    exact W_high B c he (by omega)
  rw [hh]
  split_ifs <;> simp [tri]
  omega

private theorem quad_basis (hd : d = 4) (he : d ≤ e) (i j k l : Idx e d)
    (hi : kept i) (hj : kept j) :
    quad (law B c) (B i) (B j) (B k) (B l) =
      quad (law B c) (front B (B i)) (front B (B j)) (front B (B k)) (front B (B l)) := by
  have h := pos i
  have h' := pos j
  have h'' := pos k
  have h''' := pos l
  rw [front_basis,front_basis,front_basis,front_basis]
  by_cases hl : xp i+yp i = 1 ∧ xp j+yp j = 1 ∧ xp k+yp k = 1 ∧ xp l+yp l = 1
  · rw [if_pos hl.1,if_pos hl.2.1,if_pos hl.2.2.1,if_pos hl.2.2.2]
  have hh : quad (law B c) (B i) (B j) (B k) (B l) = 0 := by
    rw [← W_basis B c i,← W_basis B c j,← W_basis B c k,← W_basis B c l,
      quad_word B c (by omega) he h h' h'' h''']
    unfold kept at hi hj
    by_cases hq : 0 < yp i + yp j + (yp k + yp l)
    · exact W_stop B c hq (by omega)
    exact W_high B c he (by omega)
  rw [hh]
  split_ifs <;> simp [quad]
  omega

theorem tri_front (hd : d = 3) (he : d ≤ e) {u v : Vec m} (hu : u ∈ K B) (hv : v ∈ K B)
    (w : Vec m) : tri (law B c) u v w = tri (law B c) (front B u) (front B v) (front B w) := by
  unfold tri
  induction hu using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i u hu
  obtain ⟨i,hi,rfl⟩ := hu
  induction hv using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i v hv
  obtain ⟨j,hj,rfl⟩ := hv
  have h (k) := tri_basis B c hd he i j k hi hj
  unfold tri at h
  rw [← B.sum_repr w]
  simp only [map_sum,map_smul,h]

theorem quad_front (hd : d = 4) (he : d ≤ e) {u v : Vec m} (hu : u ∈ K B) (hv : v ∈ K B)
    (w z : Vec m) : quad (law B c) u v w z =
      quad (law B c) (front B u) (front B v) (front B w) (front B z) := by
  unfold quad
  induction hu using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i u hu
  obtain ⟨i,hi,rfl⟩ := hu
  induction hv using Submodule.span_induction <;>
    try solve | simp_all only [map_add,map_smul,map_zero,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.zero_apply]
  rename_i v hv
  obtain ⟨j,hj,rfl⟩ := hv
  have h (k l) := quad_basis B c hd he i j k l hi hj
  unfold quad at h
  rw [← B.sum_repr w,← B.sum_repr z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,h]

end TerminalGeometry.ScalarTail

end

end ScalarProducts

section QuarticRead

/-!
# Reading the five coefficients in an arbitrary radical basis

Pick one scalar coordinate of a fourfold product. The resulting
quartic comes from a two by two substitution and a scalar.
Conversely a suitable coordinate recovers the original quartic.
-/

noncomputable section
open HilbertModality HilbertModality.Binary TerminalGeometry.ScalarTail
namespace TerminalGeometry.TerminalQuartic

variable {A : LocalModel} {q : Q} {x y z : A.carrier}

theorem Values.line (h : Values (A := A) x y z q) (ha : HasHilbert A H)
    (g : Gen A x y) : z ∈ maximal A ^ 4 ∧ z ≠ 0 := by
  obtain ⟨u,v,hg,hu⟩ := Quartic.fourth g (e := 4) ha.2.2.1 ha.2.1 le_rfl
  obtain ⟨a,b,c,d,hv⟩ := h.evaluate ha g hg.left hg.left
  have hn : u^4 ≠ 0 := fun he ↦ hu (he.symm ▸ Ideal.zero_mem _)
  have hh := hv.h₀
  let s := (q.change a b c d).a
  have hs : s ≠ 0 := by
    intro he
    apply hn
    rw [hh,show (q.change a b c d).a = 0 from he,map_zero,zero_mul]
  have hz : algebraMap ℂ A.carrier s⁻¹ * u^4 = z := by
    rw [hh,← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul]
  refine ⟨hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hg.left 4),?_⟩
  exact fun he ↦ hn (by rw [hh,he,mul_zero])

variable {m : ℕ} {β : Law m} {f : Vec m →ₗ[ℂ] A.carrier}

def extract (β : Law m) (u v : Vec m) (i : Fin m) (l : ℂ) : Q :=
  ⟨quad β u u u u i*l,quad β u u u v i*l,quad β u u v v i*l,
   quad β u v v v i*l,quad β v v v v i*l⟩

theorem extract_eq (hi : Function.Injective f)
    (hm : ∀ u v, f (β u v) = f u * f v) {u v w : Vec m}
    (h : Values (A := A) (f u) (f v) (f w) q) (i : Fin m) (l : ℂ) :
    extract β u v i l = q.times (w i*l) := by
  have he (a b c d : Vec m) : f (quad β a b c d) = f a * f b * f c * f d := by
    rw [quad,hm,hm,hm,mul_assoc]
    ring
  have hh (r : Vec m) (s : ℂ) (h : f r = algebraMap ℂ A.carrier s*f w) :
      r i*l = s*(w i*l) := by
    have hr : r = s • w := hi (by rw [map_smul,Algebra.smul_def,h])
    rw [hr,Pi.smul_apply,smul_eq_mul,mul_assoc]
  ext <;> simp only [extract,Q.times] <;> apply hh <;> rw [he]
  · simpa only [pow_succ,pow_zero,one_mul] using h.h₀
  · simpa only [pow_succ,pow_zero,one_mul] using h.h₁
  · simpa only [sq,mul_assoc] using h.h₂
  · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h.h₃
  simpa only [pow_succ,pow_zero,one_mul] using h.h₄


theorem read (ha : HasHilbert A H) (h : Has A q) (hm : ModelsLaw A β) :
    (∃ u v i l, extract β u v i l = q) ∧
    ∀ u v i l, ∃ a b c d r, extract β u v i l = (q.change a b c d).times r := by
  obtain ⟨x,y,z,g,h₀,h₁,h₂,h₃,h₄⟩ := h
  have hw : Values (A := A) x y z q := ⟨h₀,h₁,h₂,h₃,h₄⟩
  obtain ⟨hz,hz'⟩ := hw.line ha g
  obtain ⟨f,hi,hr,hf⟩ := hm
  have hh (t : A.carrier) : t ∈ LinearMap.range f ↔ t ∈ maximal A := by
    rw [hr,powerSpace,pow_one]
    rfl
  obtain ⟨u,rfl⟩ := (hh x).mpr g.left
  obtain ⟨v,rfl⟩ := (hh y).mpr g.right
  obtain ⟨w,rfl⟩ := (hh z).mpr (Ideal.pow_le_self (by decide : (4 : ℕ) ≠ 0) hz)
  have hn : w ≠ 0 := fun he ↦ hz' (he ▸ map_zero f)
  obtain ⟨i,he⟩ := Function.ne_iff.mp hn
  change w i ≠ 0 at he
  constructor
  · refine ⟨u,v,i,(w i)⁻¹,?_⟩
    rw [extract_eq hi hf hw,mul_inv_cancel₀ he]
    simp [Q.times]
  intro u' v' j l
  obtain ⟨a,b,c,d,hv⟩ := hw.evaluate ha g ((hh _).mp ⟨u',rfl⟩) ((hh _).mp ⟨v',rfl⟩)
  exact ⟨a,b,c,d,_,extract_eq hi hf hv j l⟩

end TerminalGeometry.TerminalQuartic

end

end QuarticRead

section QuarticTest

/-!
# Specialization of polynomial identities on five coefficients

A test is made on arbitrary pairs of vectors and arbitrary scalar
multiples of one coordinate of the fourth product. All substitutions
on the source are allowed, including singular ones.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

variable {m : ℕ} {F : Law m → Q} {p q : Q} {X Y : Classes H}

structure Poly (F : Law m → Q) : Prop where
  a : PolyOn lawCoordinates (fun β ↦ (F β).a)
  b : PolyOn lawCoordinates (fun β ↦ (F β).b)
  c : PolyOn lawCoordinates (fun β ↦ (F β).c)
  d : PolyOn lawCoordinates (fun β ↦ (F β).d)
  e : PolyOn lawCoordinates (fun β ↦ (F β).e)

theorem extract_poly (u v : Vec m) (i : Fin m) (l : ℂ) :
    Poly (fun β ↦ extract β u v i l) := by
  have a := PolyVector.const u
  have b := PolyVector.const v
  have h := PolyOn.const (lawCoordinates (d := m)) l
  exact ⟨(((a.mul a).mul (a.mul a)) i).mul h,(((a.mul a).mul (a.mul b)) i).mul h,
    (((a.mul a).mul (b.mul b)) i).mul h,(((a.mul b).mul (b.mul b)) i).mul h,
    (((b.mul b).mul (b.mul b)) i).mul h⟩

def PolynomialTest (P : Q → ℂ) : Prop :=
  ∀ {m} {F : Law m → Q}, Poly F → PolyOn lawCoordinates (fun β ↦ P (F β))

theorem specialize (h : Y ≤ X) (hx : Has X.out.val p) (hy : Has Y.out.val q)
    {P : Q → ℂ} (hp : PolynomialTest P)
    (hs : ∀ a b c d r, P ((p.change a b c d).times r) = 0) : P q = 0 := by
  obtain ⟨u,v,i,l,he⟩ := (read Y.out.property hy (rep_models Y)).1
  rw [← he]
  apply ((le_iff Y X).mp h).zero (hp (extract_poly u v i l))
  intro β hβ
  have hm := Parameters.change_model (rep_models X) hβ
  obtain ⟨a,b,c,d,r,hr⟩ := (read X.out.property hx hm).2 u v i l
  exact (congrArg P hr).trans (hs a b c d r)

end TerminalGeometry.TerminalQuartic

end

end QuarticTest

section QuarticInvariants

/-!
# Relative invariants of a binary quartic

Use binomially normalized coordinates. A change of variables
multiplies I and J by the fourth and sixth determinant powers.
The additional polynomials test fourth powers and squared
quadratics in arbitrary coordinates.
-/

noncomputable section
namespace TerminalGeometry.TerminalQuartic

def Q.I (q : Q) := q.a*q.e - 4*q.b*q.d + 3*q.c^2

def Q.J (q : Q) :=
  q.a*q.c*q.e + 2*q.b*q.c*q.d - q.a*q.d^2 - q.b^2*q.e - q.c^3

def Q.minor (q : Q) := q.a*q.c - q.b^2

def Q.squareTest (q : Q) := q.a^2*q.d - 3*q.a*q.b*q.c + 2*q.b^3

theorem Q.I_times (q : Q) (l : ℂ) : (q.times l).I = l^2*q.I := by
  simp only [I,times]
  ring

theorem Q.J_times (q : Q) (l : ℂ) : (q.times l).J = l^3*q.J := by
  simp only [J,times]
  ring

theorem Q.I_change (q : Q) (a b c d : ℂ) :
    (q.change a b c d).I = (a*d-b*c)^4*q.I := by
  simp only [I,change]
  ring

theorem Q.J_change (q : Q) (a b c d : ℂ) :
    (q.change a b c d).J = (a*d-b*c)^6*q.J := by
  simp only [J,change]
  ring

end TerminalGeometry.TerminalQuartic

end

end QuarticInvariants

section QuarticScaling

/-!
# Diagonal changes and polynomial normalization of a quartic

When the first coefficient is nonzero, multiplying both y and z
by that coefficient makes x^4 the chosen basis of the last layer.
This avoids denominators in families.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace TerminalGeometry.TerminalQuartic

variable {A : LocalModel} {p q : Q} {r s t : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem Has.scale (h : Has A p) (hr : r ≠ 0) (hs : s ≠ 0)
    (ha : r^4*p.a = t*q.a) (hb : r^3*s*p.b = t*q.b)
    (hc : r^2*s^2*p.c = t*q.c) (hd : r*s^3*p.d = t*q.d)
    (he : s^4*p.e = t*q.e) : Has A q := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  have g := ((hg.swap.scale ((isUnit_iff_ne_zero.mpr hr).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr hs).map φ))
  refine ⟨_,_,φ t*z,g,?_,?_,?_,?_,?_⟩
  all_goals simp only [mul_pow]
  · have heq := congrArg φ ha
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^4*h₀ + z*heq
  · have heq := congrArg φ hb
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^3*φ s*h₁ + z*heq
  · have heq := congrArg φ hc
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^2*(φ s)^2*h₂ + z*heq
  · have heq := congrArg φ hd
    simp only [map_mul,map_pow] at heq
    linear_combination φ r*(φ s)^3*h₃ + z*heq
  have heq := congrArg φ he
  simp only [map_mul,map_pow] at heq
  linear_combination (φ s)^4*h₄ + z*heq

def Q.unit (q : Q) : Q := ⟨1,q.b,q.a*q.c,q.a^2*q.d,q.a^3*q.e⟩

theorem unit_iff (ha : q.a ≠ 0) : Has A q.unit ↔ Has A q := by
  constructor
  · intro h
    apply h.scale (t := q.a⁻¹) one_ne_zero (inv_ne_zero ha)
    all_goals simp only [Q.unit]; field_simp <;> ring
  intro h
  apply h.scale (t := q.a) one_ne_zero ha
  all_goals simp only [Q.unit]; ring

theorem shear_iff (t : ℂ) : Has A (q.shear t) ↔ Has A q := by
  have he : (q.shear t).shear (-t) = q := by ext <;> simp only [Q.shear] <;> ring
  exact ⟨fun h ↦ he ▸ h.shear (-t),fun h ↦ h.shear _⟩

theorem nonzero_chart (h : q ≠ 0) : ∃ t : ℂ, (q.shear t).a ≠ 0 := by
  by_contra! he
  apply h
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he (-1)
  have h₃ := he 2
  have h₄ := he (-2)
  simp only [Q.shear] at h₀ h₁ h₂ h₃ h₄
  change q = ⟨0,0,0,0,0⟩
  ext <;> simp only
  · linear_combination h₀
  · linear_combination (8*h₁-8*h₂-h₃+h₄)/48
  · linear_combination (-30*h₀+16*h₁+16*h₂-h₃-h₄)/144
  · linear_combination (-2*h₁+2*h₂+h₃-h₄)/48
  linear_combination (6*h₀-4*h₁-4*h₂+h₃+h₄)/24

end TerminalGeometry.TerminalQuartic

end

end QuarticScaling

section QuarticChart

/-!
# The quartic chart in the scalar-tail monomial basis

Nonzero quartics give actual classes. Whenever the first coefficient
is nonzero, the normalized tuple gives a law in the same fixed basis.
-/

noncomputable section
open HilbertModality TerminalGeometry.ScalarTail
namespace TerminalGeometry.TerminalQuartic

variable {A : LocalModel} {q : Q}

def Q.coeff (q : Q) (i : ℕ) : ℂ :=
  if i = 1 then q.b else if i = 2 then q.a*q.c else if i = 3 then q.a^2*q.d else q.a^3*q.e

theorem form_iff (ha : HasHilbert A H) : Has A q.unit ↔ Form A 4 4 q.coeff := by
  constructor
  · rintro ⟨x,y,z,g,h₀,h₁,h₂,h₃,h₄⟩
    simp only [Q.unit,map_one,one_mul] at h₀
    subst z
    refine ⟨x,y,g,ha.2.2.1,?_⟩
    intro p i hi hp
    simp only [Q.unit] at h₁ h₂ h₃ h₄
    rcases (by omega : p = 3 ∧ i = 1 ∨ p = 2 ∧ i = 2 ∨ p = 1 ∧ i = 3 ∨ p = 0 ∧ i = 4)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Q.coeff,h₁,h₂,h₃,h₄,Algebra.smul_def]
  rintro ⟨x,y,w⟩
  refine ⟨x,y,x^4,w.gen,by simp [Q.unit],?_,?_,?_,?_⟩
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 3 1 (by decide) rfl
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 2 2 (by decide) rfl
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 1 3 (by decide) rfl
  simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 0 4 (by decide) rfl

def frame : Frame 4 4 (radicalDim H) :=
  (Pi.basisFun ℂ _).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Idx 4 4) =
      Fintype.card (Fin (radicalDim H)) by decide)).symm

theorem models (ha : HasHilbert A H) (h : Has A q) (hq : q.a ≠ 0) :
    ModelsLaw A (law frame q.coeff) := by
  obtain ⟨x,y,w⟩ := (form_iff ha).mp ((unit_iff hq).mpr h)
  exact w.models _ ha (by decide) le_rfl

theorem mem (f : Coeff) : law frame f ∈ X H := by
  obtain ⟨A,ha⟩ := (show Admissible H from by unfold Admissible; decide).realizable
  obtain ⟨a,b,c,d,h⟩ := with_root ha
  obtain ⟨t,ht⟩ := nonzero_chart (h.ne_zero ha)
  exact mem_of_one frame (by decide) le_rfl ((models ha (h.shear t) ht).mem_X ha) f

def chart (q : Q) : Locus H := ⟨law frame q.coeff,mem q.coeff⟩

theorem chart_iff (X : Classes H) (hq : q.a ≠ 0) :
    Has X.out.val q ↔ X = ofLaw (chart q) := by
  rw [eq_ofLaw_iff]
  constructor
  · intro h
    exact (isomorphic_iff_lawOrbit (rep_models X) (models X.out.property h hq)).mp ⟨AlgEquiv.refl⟩
  intro h
  apply (unit_iff hq).mp
  apply (form_iff X.out.property).mpr
  exact of_models frame (by decide) le_rfl X.out.property.2.2.1
    (Parameters.change_model (rep_models X) h)

theorem exists_unique (hq : q ≠ 0) : ∃! X : Classes H, Has X.out.val q := by
  obtain ⟨t,ht⟩ := nonzero_chart hq
  have he (X : Classes H) : Has X.out.val q ↔ X = ofLaw (chart (q.shear t)) :=
    (shear_iff t).symm.trans (chart_iff _ ht)
  exact ⟨_,(he _).mpr rfl,fun X ↦ (he X).mp⟩

end TerminalGeometry.TerminalQuartic

end

end QuarticChart

section QuarticVertices

/-!
# The proposed vertices of the infinite quartic diagram

The parameter is B³/A² on tuples (A,B,0,1,0). The exceptional
parameter will have one extra immediate specialization.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

inductive Vertex
  | pure
  | triple
  | double
  | regular (t : Option ℂ)

def special : ℂ := -27/64

theorem special_ne : special ≠ 0 := by norm_num [special]

def normal (a b : ℂ) : Q := ⟨a,b,0,1,0⟩

def Q.regular : Option ℂ → Q
  | none => normal 0 1
  | some t => if t = 0 then normal 1 0 else normal t t

def Vertex.form : Vertex → Q
  | .pure => ⟨1,0,0,0,0⟩
  | .triple => normal 0 0
  | .double => ⟨0,0,1,0,0⟩
  | .regular t => Q.regular t

theorem regular_d (t : Option ℂ) : (Q.regular t).d = 1 := by
  cases t with
  | none => rfl
  | some t => simp only [Q.regular]; split <;> rfl

theorem Vertex.nonzero (v : Vertex) : v.form ≠ 0 := by
  intro h
  have hx (f : Q → ℂ) : f v.form = f 0 := congrArg f h
  cases v with
  | pure => exact one_ne_zero (hx Q.a)
  | triple => exact one_ne_zero (hx Q.d)
  | double => exact one_ne_zero (hx Q.c)
  | regular t => exact one_ne_zero ((regular_d t).symm.trans (hx Q.d))

def Vertex.algebra (v : Vertex) : Classes H := (exists_unique v.nonzero).exists.choose

theorem Vertex.has (v : Vertex) : Has v.algebra.out.val v.form :=
  (exists_unique v.nonzero).exists.choose_spec

theorem Vertex.eq_iff (v : Vertex) (X : Classes H) :
    X = v.algebra ↔ Has X.out.val v.form :=
  ⟨by rintro rfl; exact v.has,fun h ↦ (exists_unique v.nonzero).unique h v.has⟩

variable {A : LocalModel} {a b d r : ℂ}

theorem Has.weight (h : Has A (normal a b)) (hr : r ≠ 0) :
    Has A (normal (r^3*a) (r^2*b)) := by
  apply h.scale (t := r) hr one_ne_zero
  all_goals simp only [normal]; ring

theorem normalize_regular (h : Has A (normal a b)) : ∃ v : Vertex, Has A v.form := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b; exact ⟨.triple,h⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ (by decide : 0 < 2)
    have hn : r ≠ 0 := by rintro rfl; simp at hr; exact hb hr.symm
    refine ⟨.regular none,?_⟩
    simpa [hr,hb] using h.weight hn
  by_cases hb : b = 0
  · subst b
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 3)
    have hn : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr.symm
    refine ⟨.regular (some 0),?_⟩
    simpa [Vertex.form,Q.regular,hr,ha] using h.weight hn
  let r := b/a
  let t := b^3/a^2
  have hn : t ≠ 0 := div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha)
  have he : r^3*a = t := by unfold t r; field_simp; ring
  have hf : r^2*b = t := by unfold t r; field_simp; ring
  refine ⟨.regular (some t),?_⟩
  have hs := h.weight (show r ≠ 0 from div_ne_zero hb ha)
  rw [he,hf] at hs
  rwa [Vertex.form,Q.regular,if_neg hn]

end TerminalGeometry.TerminalQuartic

end

end QuarticVertices

section QuarticObstructions

/-!
# Four polynomial tests for the terminal quartic order
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

open Vertex

theorem poly_I : PolynomialTest Q.I := by
  intro m F h
  exact ((h.a.mul h.e).sub (((PolyOn.const _ 4).mul h.b).mul h.d)).add
    ((PolyOn.const _ 3).mul (h.c.pow 2))

theorem poly_J : PolynomialTest Q.J := by
  intro m F h
  exact (((((h.a.mul h.c).mul h.e).add ((((PolyOn.const _ 2).mul h.b).mul h.c).mul h.d)).sub
    (h.a.mul (h.d.pow 2))).sub ((h.b.pow 2).mul h.e)).sub (h.c.pow 3)

theorem poly_minor : PolynomialTest Q.minor := by
  intro m F h
  exact (h.a.mul h.c).sub (h.b.pow 2)

theorem poly_squareTest : PolynomialTest Q.squareTest := by
  intro m F h
  exact (((h.a.pow 2).mul h.d).sub ((((PolyOn.const _ 3).mul h.a).mul h.b).mul h.c)).add
    ((PolyOn.const _ 2).mul (h.b.pow 3))

def Null (q : Q) := q.I = 0 ∧ q.J = 0

def Aligned (p q : Q) := p.I^3*q.J^2 = q.I^3*p.J^2

variable {v w : Vertex}

theorem null_below (h : v.algebra ≤ w.algebra) (hn : Null w.form) : Null v.form := by
  refine ⟨specialize h w.has v.has poly_I ?_,specialize h w.has v.has poly_J ?_⟩
  · intros
    rw [Q.I_times,Q.I_change,hn.1,mul_zero,mul_zero]
  intros
  rw [Q.J_times,Q.J_change,hn.2,mul_zero,mul_zero]

theorem aligned_below (h : v.algebra ≤ w.algebra) : Aligned v.form w.form := by
  let P (q : Q) := q.I^3*w.form.J^2 - w.form.I^3*q.J^2
  have hp : PolynomialTest P := fun {_ _} f ↦
    (((poly_I f).pow 3).mul (.const _ _)).sub ((PolyOn.const _ _).mul ((poly_J f).pow 2))
  refine sub_eq_zero.mp (specialize h w.has v.has hp ?_)
  intro a b c d r
  simp only [P,Q.I_times,Q.J_times,Q.I_change,Q.J_change]
  ring

theorem pure_test (h : v.algebra ≤ pure.algebra) : v.form.swap.minor = 0 := by
  apply specialize h pure.has v.has.swap poly_minor
  intros
  simp only [Vertex.form,Q.minor,Q.times,Q.change]
  ring

theorem double_test (h : v.algebra ≤ double.algebra) : v.form.swap.squareTest = 0 := by
  apply specialize h double.has v.has.swap poly_squareTest
  intros
  simp only [Vertex.form,Q.squareTest,Q.times,Q.change]
  ring

end TerminalGeometry.TerminalQuartic

end

end QuarticObstructions

section QuarticParameter

/-!
# Recovering the projective parameter

The ratio is normalized to B³/A² on the simple-root chart.
One parameter is shared with the double-double form.
-/

noncomputable section
namespace TerminalGeometry.TerminalQuartic

open Vertex

def Q.parameter (q : Q) : Option ℂ :=
  if q.J = 0 then none else some (-(q.I^3)/(64*q.J^2))

theorem Aligned.eq {p q : Q} (h : Aligned p q) (hp : ¬ Null p) (hq : ¬ Null q) :
    p.parameter = q.parameter := by
  unfold Aligned at h
  have he : p.J = 0 ↔ q.J = 0 := by
    constructor
    · intro hj
      have hi : p.I ≠ 0 := fun h₀ ↦ hp ⟨h₀,hj⟩
      by_contra hn
      exact mul_ne_zero (pow_ne_zero 3 hi) (pow_ne_zero 2 hn)
        (h.trans (by rw [hj]; ring))
    intro hj
    have hi : q.I ≠ 0 := fun h₀ ↦ hq ⟨h₀,hj⟩
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 3 hi) (pow_ne_zero 2 hn)
      (h.symm.trans (by rw [hj]; ring))
  by_cases hj : p.J = 0
  · simp [Q.parameter,hj,he.mp hj]
  have hj' := mt he.mpr hj
  rw [Q.parameter,Q.parameter,if_neg hj,if_neg hj',Option.some.injEq]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj'))).mpr
  linear_combination -64*h

theorem parameter_regular (t : Option ℂ) : (Q.regular t).parameter = t := by
  cases t with
  | none => norm_num [Q.parameter,Q.regular,Q.J,normal]
  | some s =>
    by_cases hs : s = 0
    · subst s; norm_num [Q.parameter,Q.regular,Q.J,Q.I,normal]
    norm_num [Q.parameter,Q.regular,Q.J,Q.I,normal,hs]
    field_simp
    ring

theorem parameter_double : double.form.parameter = some special := by
  norm_num [Q.parameter,Q.J,Q.I,Vertex.form,special]

theorem null_iff (v : Vertex) : Null v.form ↔ v = Vertex.pure ∨ v = triple := by
  cases v with
  | pure => norm_num [Null,Q.I,Q.J,Vertex.form]
  | triple => norm_num [Null,Q.I,Q.J,Vertex.form,normal]
  | double => norm_num [Null,Q.I,Q.J,Vertex.form]; simp
  | regular t =>
    cases t with
    | none => norm_num [Null,Q.I,Q.J,Vertex.form,Q.regular,normal]; simp
    | some t =>
      by_cases ht : t = 0 <;> norm_num [Null,Q.I,Q.J,Vertex.form,Q.regular,normal,ht] <;> simp

theorem aligned_regular {s t : Option ℂ} (h : (regular t).algebra ≤ (regular s).algebra) :
    t = s := by
  have he := (aligned_below h).eq (by simp [null_iff]) (by simp [null_iff])
  simpa only [Vertex.form,parameter_regular] using he

theorem aligned_double {t : Option ℂ} (h : double.algebra ≤ (regular t).algebra) :
    t = some special := by
  have he := (aligned_below h).eq (by simp [null_iff]) (by simp [null_iff])
  rw [parameter_double] at he
  simpa only [Vertex.form,parameter_regular] using he.symm

end TerminalGeometry.TerminalQuartic

end

end QuarticParameter

section QuarticReduction

/-!
# Exhaustion of the terminal quartics

A root at y separates simple, double, triple and quadruple roots.
For an ordinary double root, one constant change of coordinates
identifies the exceptional parameter.
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

variable {A : LocalModel} {a b c d : ℂ}

theorem simple_root (h : Has A ⟨a,b,c,d,0⟩) (hd : d ≠ 0) :
    ∃ v : Vertex, Has A v.form := by
  let t := -c/(2*d)
  have hz : c + 2*t*d = 0 := by unfold t; field_simp; ring
  have he := h.shear t
  simp only [Q.shear,mul_zero,add_zero,hz] at he
  refine normalize_regular (a := (a+4*t*b+6*t^2*c+4*t^3*d)/d)
    (b := (b+3*t*c+3*t^2*d)/d) ?_
  apply he.scale (t := d) one_ne_zero one_ne_zero
  all_goals simp [normal,hd,mul_div_cancel₀]

theorem ordinary_double (h : Has A ⟨a,0,c,0,0⟩) (ha : a ≠ 0) (hc : c ≠ 0) :
    Has A (Vertex.regular (some special)).form := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-a/(6*c)) (by decide : 0 < 2)
  have hn : s ≠ 0 := by
    rintro rfl
    exact div_ne_zero (neg_ne_zero.mpr ha) (mul_ne_zero (by norm_num) hc)
      (hs.symm.trans (by norm_num))
  have g : Has A ⟨1,0,-1/6,0,0⟩ := by
    apply h.scale (t := a) one_ne_zero hn
    all_goals simp
    rw [hs]
    field_simp
    ring
  have g' := ((g.swap.shear 1).swap.shear (-5/6))
  rw [Vertex.form,Q.regular,if_neg special_ne]
  apply g'.scale (t := 9/8) (r := 9/4) (by norm_num) one_ne_zero
  all_goals norm_num [Q.swap,Q.shear,normal,special]

theorem double_root (h : Has A ⟨a,b,c,0,0⟩) (hc : c ≠ 0) :
    ∃ v : Vertex, Has A v.form := by
  let t := -b/(3*c)
  have hz : b + 3*t*c = 0 := by unfold t; field_simp; ring
  have he := h.shear t
  simp only [Q.shear,mul_zero,add_zero,hz] at he
  by_cases hu : a+4*t*b+6*t^2*c = 0
  · rw [hu] at he
    refine ⟨.double,?_⟩
    apply he.scale (t := c) one_ne_zero one_ne_zero
    all_goals simp [Vertex.form]
  exact ⟨_,ordinary_double he hu hc⟩

theorem triple_root (h : Has A ⟨a,b,0,0,0⟩) (hb : b ≠ 0) :
    Has A Vertex.triple.form := by
  let t := -a/(4*b)
  have hz : a + 4*t*b = 0 := by unfold t; field_simp; ring
  have he := (h.shear t).swap
  simp only [Q.swap,Q.shear,mul_zero,add_zero,hz] at he
  apply he.scale (t := b) one_ne_zero one_ne_zero
  all_goals simp [Vertex.form,normal]

theorem exhaustive (ha : HasHilbert A H) : ∃ v : Vertex, Has A v.form := by
  obtain ⟨a,b,c,d,h⟩ := with_root ha
  by_cases hd : d = 0
  · subst d
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · subst b
        refine ⟨.pure,?_⟩
        apply h.scale (t := a) one_ne_zero one_ne_zero
        all_goals simp [Vertex.form]
      exact ⟨.triple,triple_root h hb⟩
    exact double_root h hc
  exact simple_root h hd

theorem algebra_surjective : Function.Surjective Vertex.algebra := by
  intro X
  obtain ⟨v,h⟩ := exhaustive X.out.property
  exact ⟨v,((v.eq_iff X).mpr h).symm⟩

end TerminalGeometry.TerminalQuartic

end

end QuarticReduction

section TerminalArcs

/-!
# Polynomial families of terminal quartics in a common chart

The hypothesis on the leading coefficient is required only at
the special point, and can always be arranged by a fixed shear.
-/

noncomputable section
open HilbertModality Filter
namespace TerminalGeometry.TerminalQuartic

structure Curve (f : ℂ → Q) : Prop where
  a : ScalarCurve (fun t ↦ (f t).a)
  b : ScalarCurve (fun t ↦ (f t).b)
  c : ScalarCurve (fun t ↦ (f t).c)
  d : ScalarCurve (fun t ↦ (f t).d)
  e : ScalarCurve (fun t ↦ (f t).e)

variable {f : ℂ → Q} {X Y : Classes H}

theorem Curve.shear (h : Curve f) (s : ℂ) : Curve (fun t ↦ (f t).shear s) :=
  ⟨(((h.a.add ((ScalarCurve.const (4*s)).mul h.b)).add
    ((ScalarCurve.const (6*s^2)).mul h.c)).add ((ScalarCurve.const (4*s^3)).mul h.d)).add
    ((ScalarCurve.const (s^4)).mul h.e),
   ((h.b.add ((ScalarCurve.const (3*s)).mul h.c)).add ((ScalarCurve.const (3*s^2)).mul h.d)).add
    ((ScalarCurve.const (s^3)).mul h.e),
   (h.c.add ((ScalarCurve.const (2*s)).mul h.d)).add ((ScalarCurve.const (s^2)).mul h.e),
   h.d.add ((ScalarCurve.const s).mul h.e),h.e⟩

theorem Curve.coeff (h : Curve f) (i : ℕ) : ScalarCurve (fun t ↦ (f t).coeff i) := by
  by_cases h₁ : i = 1
  · simpa only [Q.coeff,if_pos h₁] using h.b
  by_cases h₂ : i = 2
  · simpa only [Q.coeff,if_neg h₁,if_pos h₂] using h.a.mul h.c
  by_cases h₃ : i = 3
  · simpa only [Q.coeff,if_neg h₁,if_neg h₂,if_pos h₃] using (h.a.pow 2).mul h.d
  simpa only [Q.coeff,if_neg h₁,if_neg h₂,if_neg h₃] using (h.a.pow 3).mul h.e

theorem Curve.nonzero (h : Curve f) (ha : (f 0).a ≠ 0) :
    ∀ᶠ t in cofinite, (f t).a ≠ 0 := by
  obtain ⟨p,hp⟩ := h.a
  have hn : p ≠ 0 := fun he ↦ ha ((hp 0).trans (by rw [he,Polynomial.eval_zero]))
  rw [eventually_cofinite]
  exact (Polynomial.finite_setOf_isRoot hn).subset fun x hx ↦ (hp x).symm.trans (not_ne_iff.mp hx)

theorem Curve.specializes (h : Curve f)
    (hs : ∀ t ≠ 0, Has X.out.val (f t)) (ht : Has Y.out.val (f 0)) : Y ≤ X := by
  obtain ⟨s,h₀⟩ := nonzero_chart (ht.ne_zero Y.out.property)
  have hg := h.shear s
  have hy := (chart_iff Y h₀).mp (ht.shear s)
  rw [hy,← ofLaw_rep X,ofLaw_le_iff]
  apply closure_of_curve (ScalarTail.poly frame hg.coeff) _ 0
  filter_upwards [hg.nonzero h₀,eventually_cofinite_ne 0] with t ht' ht
  exact (eq_ofLaw_iff X _).mp ((chart_iff X ht').mp ((hs t ht).shear s))

theorem pure_below (X : Classes H) : Has Y.out.val ⟨1,0,0,0,0⟩ → Y ≤ X := by
  intro hy
  obtain ⟨a,b,c,d,h⟩ := with_root X.out.property
  obtain ⟨s,hs⟩ := nonzero_chart (h.ne_zero X.out.property)
  let q := Q.unit ((⟨a,b,c,d,0⟩ : Q).shear s)
  have hq : Has X.out.val q := (unit_iff hs).mpr (h.shear _)
  let f (t : ℂ) : Q := ⟨1,t*q.b,t^2*q.c,t^3*q.d,t^4*q.e⟩
  have hf : Curve f := ⟨ScalarCurve.const _,ScalarCurve.param.mul (.const _),
    (ScalarCurve.param.pow 2).mul (.const _),(ScalarCurve.param.pow 3).mul (.const _),
    (ScalarCurve.param.pow 4).mul (.const _)⟩
  apply hf.specializes _ (by simpa [f] using hy : Has Y.out.val (f 0))
  intro t ht
  apply hq.scale (t := 1) one_ne_zero ht
  all_goals simp [f,q,Q.unit]

end TerminalGeometry.TerminalQuartic

end

end TerminalArcs

section QuarticSpecializations

/-!
# All the required degenerations for the terminal quartic
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

open Vertex

theorem triple_limit {X : Classes H} {a b : ℂ} (h : Has X.out.val (normal a b)) :
    triple.algebra ≤ X := by
  let f (t : ℂ) := normal (t^3*a) (t^2*b)
  have hf : Curve f := ⟨(ScalarCurve.param.pow 3).mul (.const _),
    (ScalarCurve.param.pow 2).mul (.const _),.const _,.const _,.const _⟩
  apply hf.specializes (fun _ ht ↦ h.weight ht)
  simpa [f] using (show Has _ (normal 0 0) from triple.has)

theorem triple_below (t : Option ℂ) : triple.algebra ≤ (regular t).algebra := by
  have h := (regular t).has
  change Has _ (Q.regular t) at h
  cases t with
  | none => exact triple_limit (a := 0) (b := 1) h
  | some t =>
    rw [Q.regular] at h
    split at h <;> exact triple_limit h

theorem double_below : double.algebra ≤ (regular (some special)).algebra := by
  let f (t : ℂ) : Q := ⟨t^2,0,1,0,0⟩
  have hf : Curve f := ⟨ScalarCurve.param.pow 2,.const _,.const _,.const _,.const _⟩
  apply hf.specializes _ (by simpa [f,Vertex.form] using double.has)
  intro t ht
  have hn : f t ≠ 0 := fun h ↦ one_ne_zero (congrArg Q.c h)
  obtain ⟨X,hX,_⟩ := exists_unique hn
  have he := ((regular (some special)).eq_iff X).mpr
    (ordinary_double (a := t^2) (c := 1) hX (pow_ne_zero 2 ht) one_ne_zero)
  rwa [← he]

theorem bottom (X : Classes H) : pure.algebra ≤ X := pure_below X pure.has

/-- The proposed weak order, with the special class first. -/
def Below (v w : Vertex) : Prop :=
  v = w ∨ v = pure ∨ (v = triple ∧ ∃ t, w = regular t) ∨
    (v = double ∧ w = regular (some special))

theorem Below.le {v w : Vertex} (h : Below v w) : v.algebra ≤ w.algebra := by
  rcases h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  · exact bottom _
  · exact triple_below t
  exact double_below

end TerminalGeometry.TerminalQuartic

end

end QuarticSpecializations

section QuarticOrder

/-!
# A complete order isomorphism for H = (1,2,3,4,1)

All comparisons have been proved in the unmarked specialization
order. Separation of the parameters follows by antisymmetry.
-/

noncomputable section
namespace TerminalGeometry.TerminalQuartic

open Vertex

theorem only_pure {v : Vertex} (h : v.algebra ≤ Vertex.pure.algebra) :
    v = Vertex.pure := by
  rcases (null_iff v).mp (null_below h ((null_iff _).mpr (.inl rfl))) with h'|rfl
  · exact h'
  have hm := pure_test h
  norm_num [Q.minor,Q.swap,Vertex.form,normal] at hm

theorem below_double {v : Vertex} (h : v.algebra ≤ double.algebra) :
    v = Vertex.pure ∨ v = double := by
  have hs := double_test h
  cases v with
  | pure => exact Or.inl rfl
  | double => exact Or.inr rfl
  | triple => norm_num [Q.squareTest,Q.swap,Vertex.form,normal] at hs
  | regular t =>
    have he : (Q.regular t).e = 0 := by
      cases t with
      | none => rfl
      | some t => simp only [Q.regular]; split <;> rfl
    norm_num [Q.squareTest,Q.swap,Vertex.form,regular_d,he] at hs

theorem order_iff {v w : Vertex} : v.algebra ≤ w.algebra ↔ Below v w := by
  refine ⟨fun h ↦ ?_,Below.le⟩
  cases w with
  | pure => exact Or.inl (only_pure h)
  | triple =>
    rcases (null_iff v).mp (null_below h ((null_iff _).mpr (.inr rfl))) with hv|hv
    · exact Or.inr (Or.inl hv)
    exact Or.inl hv
  | double =>
    rcases below_double h with hv|hv
    · exact Or.inr (Or.inl hv)
    exact Or.inl hv
  | regular t =>
    cases v with
    | pure => exact Or.inr (Or.inl rfl)
    | triple => exact Or.inr (Or.inr (Or.inl ⟨rfl,t,rfl⟩))
    | double => exact Or.inr (Or.inr (Or.inr ⟨rfl,congrArg regular (aligned_double h)⟩))
    | regular s => exact Or.inl (congrArg regular (aligned_regular h))

theorem Below.antisymm {v w : Vertex} (h : Below v w) (h' : Below w v) : v = w := by
  rcases h with h|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (only_pure h'.le).symm
  · simp [Below] at h'
  simp [Below] at h'

theorem algebra_injective : Function.Injective Vertex.algebra :=
  fun _ _ h ↦ (order_iff.mp h.le).antisymm (order_iff.mp h.ge)

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h k := order_iff.mp (h.le.trans k.le)
  le_antisymm _ _ h k := h.antisymm k

def diagram : Vertex ≃o Classes H :=
  ⟨Equiv.ofBijective Vertex.algebra ⟨algebra_injective,algebra_surjective⟩,order_iff⟩

theorem diagram_has (v : Vertex) : Has (diagram v).out.val v.form := v.has

end TerminalGeometry.TerminalQuartic

end

end QuarticOrder

section QuarticHasse

/-!
# Covers and endpoints of the terminal binary quartic diagram
-/

noncomputable section
namespace TerminalGeometry.TerminalQuartic

open Vertex

theorem le_def (v w : Vertex) : v ≤ w ↔ Below v w := Iff.rfl

def level : Vertex → ℕ
  | .pure => 0
  | triple | double => 1
  | regular _ => 2

theorem level_strict : StrictMono level := by
  intro v w
  cases v <;> cases w <;> simp [lt_iff_le_and_ne,le_def,Below,level]

/-- Source first, as in the finite diagrams. -/
def edge : Vertex → Vertex → Prop
  | triple, .pure | double, .pure | regular _, triple => True
  | regular t, double => t = some special
  | _, _ => False

theorem edge_iff (v w : Vertex) :
    edge v w ↔ w < v ∧ level w + 1 = level v := by
  cases v <;> cases w <;> simp [edge,lt_iff_le_and_ne,le_def,Below,level]

theorem cover_iff (v w : Vertex) : w ⋖ v ↔ edge v w := by
  constructor
  · intro h
    have h₁ := h.lt
    cases v <;> cases w <;> simp [edge,lt_iff_le_and_ne,le_def,Below] at h₁ ⊢
    · exact h.2 (show Vertex.pure < triple by simp [lt_iff_le_and_ne,le_def,Below])
        (by simp [lt_iff_le_and_ne,le_def,Below])
    exact h₁
  intro h
  obtain ⟨hlt,he⟩ := (edge_iff v w).mp h
  refine ⟨hlt,fun u h₁ h₂ ↦ ?_⟩
  have h₃ := level_strict h₁
  have h₄ := level_strict h₂
  omega

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (apply_covBy_apply_iff diagram).trans (cover_iff v w)

theorem closed_iff (a : Classes H) : ClosedOrbit a ↔ a = diagram Vertex.pure := by
  rw [closedOrbit_iff]
  refine ⟨fun h ↦ le_antisymm (h (bottom a)) (bottom a),?_⟩
  rintro rfl b _
  exact bottom b

theorem maximal_iff (v : Vertex) : IsMax (diagram v) ↔ ∃ t, v = regular t := by
  constructor
  · intro hm
    cases v with
    | pure => exact (hm.not_lt (diagram.strictMono (show Vertex.pure < triple by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | triple => exact (hm.not_lt (diagram.strictMono (show triple < regular none by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | double => exact (hm.not_lt (diagram.strictMono (show double < regular (some special) by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | regular t => exact ⟨t,rfl⟩
  rintro ⟨t,rfl⟩ a h
  obtain ⟨w,rfl⟩ := diagram.surjective a
  simp [le_def,Below] at h
  exact le_of_eq (congrArg diagram h.symm)

end TerminalGeometry.TerminalQuartic

end

end QuarticHasse
