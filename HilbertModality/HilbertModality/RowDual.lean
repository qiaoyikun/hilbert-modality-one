import HilbertModality.RowProduct

/-! Recovering products by testing coordinates, including on the associated graded. -/
noncomputable section
namespace HilbertModality.Rows
open Module

variable {H : HF} {R : System} {d : ℕ}

theorem linear_eq {v : W → Vec d} (ht : words v 0 = ⊤)
    {l p : Vec d →ₗ[ℂ] ℂ} (h : ∀ a : W, 0 < a.card → l (v a) = p (v a)) : l = p := by
  have hb : words v 0 ≤ LinearMap.ker (l - p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact sub_eq_zero.mpr (h a ha)
  rw [ht,top_le_iff,LinearMap.ker_eq_top] at hb
  exact sub_eq_zero.mp hb

namespace Model
variable (B : Model H R)

def Records (L : Space H →ₗ[ℂ] ℂ) (f : Row) : Prop :=
  ∀ a : W, 0 < a.card → L (B.val a) = f a

theorem gen : words B.val 0 = ⊤ := (B.powers 0).symm

theorem observer {f : Row} (hf : f ∈ reads R) :
    ∃ L, B.Records L f := B.coords.observed f hf

theorem pick {f : Row} {k : ℕ} (hk : 0 < k) (hf : f ∈ R k) :
    ∃ L, B.Records L f := B.observer (read hk hf)

theorem test {x y : Space H}
    (h : ∀ k, 0 < k → ∀ f ∈ R k, ∀ L, B.Records L f → L x = L y) : x = y := by
  funext i
  obtain ⟨f,hf,he⟩ := B.coords.complete (LinearMap.proj i)
  suffices ∀ L, B.Records L f → L x = L y from this _ (fun a _ ↦ he a)
  clear he
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hf
    exact h _ (by omega) f hk
  | zero =>
    intro L hL
    have : L = 0 := linear_eq B.gen (fun a ha ↦ hL a ha)
    simp [this]
  | add f g hf hg ih ig =>
    intro L hL
    obtain ⟨P,hP⟩ := B.observer hf
    obtain ⟨Q,hQ⟩ := B.observer hg
    have : L = P+Q := linear_eq B.gen fun a ha ↦ by simp [hL a ha,hP a ha,hQ a ha]
    simp [this,ih P hP,ig Q hQ]
  | smul c f hf ih =>
    intro L hL
    obtain ⟨P,hP⟩ := B.observer hf
    have : L = c • P := linear_eq B.gen fun a ha ↦ by simp [hL a ha,hP a ha]
    simp [this,ih P hP]

theorem vanishes {a : W} (ha : 0 < a.card)
    (h : ∀ k, 0 < k → ∀ f ∈ R k, f a = 0) : B.val a = 0 := by
  apply B.test
  intro k hk f hf L hL
  rw [hL _ ha,h k hk f hf,map_zero]

theorem kills {L : Space H →ₗ[ℂ] ℂ} {t : ℕ}
    (h : ∀ a : W, t < a.card → L (B.val a) = 0) {x} (hx : x ∈ powerFromOne B.law t) :
    L x = 0 := by
  rw [B.powers] at hx
  exact Observes.zero h hx

theorem component {L : Space H →ₗ[ℂ] ℂ} {t : ℕ}
    (h : ∀ a : W, t < a.card → L (B.val a) = 0) {x y}
    (hx : x-y ∈ powerFromOne B.law t) : L x = L y := by
  simpa [sub_eq_zero] using B.kills h hx

theorem positive {a : W} {t : ℕ} (ha : t < a.card) :
    B.val a ∈ powerFromOne B.law t := by
  rw [B.powers];exact word_mem _ ha

end Model
end HilbertModality.Rows

/-! Substitution on symmetric tensors, with all words indexed by multisets. -/
namespace HilbertModality.Rows
open TopLayer

variable {n : ℕ}
abbrev Subst (n : ℕ) := ℕ → Vec n

section
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def pull (A : Subst n) (w : W) : (W → E) → E :=
  Multiset.recOn (C := fun _ ↦ (W → E) → E) w (fun f ↦ f 0)
    (fun i _ p f ↦ ∑ j, A i j • p (fun a ↦ f (j.val ::ₘ a))) (by
      intro i l w p
      apply heq_of_eq
      funext f
      dsimp only
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm];simp_rw [Multiset.cons_swap j.val k.val])

variable (A : Subst n) (f : W → E)
@[simp] theorem pull_zero : pull A 0 f = f 0 := rfl
theorem pull_cons (i : ℕ) (w : W) :
    pull A (i ::ₘ w) f = ∑ j, A i j • pull A w (fun a ↦ f (j.val ::ₘ a)) := by
  unfold pull
  rw [Multiset.recOn_cons]

theorem pull_map (L : E →ₗ[ℂ] F) (w : W) :
    L (pull A w f) = pull A w (fun a ↦ L (f a)) := by
  induction w using Multiset.induction_on generalizing f with
  | empty => rfl
  | cons i w ih => simp only [pull_cons,map_sum,map_smul,ih]

def fits (n : ℕ) (a : W) := ∀ i ∈ a, i < n

theorem pull_congr {g : W → E} {w : W}
    (h : ∀ a : W, a.card = w.card → fits n a → f a = g a) :
    pull A w f = pull A w g := by
  induction w using Multiset.induction_on generalizing f g with
  | empty => exact h 0 rfl (by simp [fits])
  | @cons i w ih =>
    rw [pull_cons,pull_cons]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (A i j • ·) (ih _ ?_)
    intro a ha hf
    apply h
    · simp [ha]
    · simpa [fits] using And.intro j.isLt hf

theorem pull_smul (w : W) (c : ℂ) :
    pull (fun i ↦ c • A i) w f = c^w.card • pull A w f := by
  induction w using Multiset.induction_on generalizing f with
  | empty => simp
  | cons i w ih =>
    simp only [pull_cons,Pi.smul_apply,ih,smul_eq_mul,Multiset.card_cons,pow_succ,
      Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm _ (c^_),← mul_assoc]

end

def sub (A : Mat n n) : Subst n := fun i j ↦ if h : i < n then A (⟨i,h⟩,j) else 0

theorem pull_poly {Ω ι : Type} {x : Ω → ι → ℂ} {A : Ω → Subst n}
    (h : ∀ i j, PolyOn x (fun z ↦ A z i j)) (w : W) (f : Row) :
    PolyOn x (fun z ↦ pull (A z) w f) := by
  induction w using Multiset.induction_on generalizing f with
  | empty => exact PolyOn.const x _
  | cons i w ih =>
    simp only [pull_cons,smul_eq_mul]
    exact PolyOn.sum (f := fun z j ↦ A z i j * pull (A z) w (fun a ↦ f (j.val ::ₘ a)))
      (fun j ↦ (h i j).mul (ih _))

theorem sub_poly (i : ℕ) (j : Fin n) : PolyOn id (fun A : Mat n n ↦ sub A i j) := by
  by_cases hi : i < n
  · simpa only [sub,dif_pos hi] using
      (PolyOn.coord (id : Mat n n → Mat n n) (⟨i,hi⟩,j))
  · simp only [sub,dif_neg hi]; exact PolyOn.const id _

end HilbertModality.Rows
