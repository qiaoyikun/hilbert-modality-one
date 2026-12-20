import HilbertModality.QuadraticChanges

/-! Comparison equations for corrections one degree above the given relations. -/
noncomputable section
namespace HilbertModality.Rows.Bend
open Module Fibers TopLayer Lex Motion
variable {H : HF} {ι κ : Type} {r k n d : ℕ}
variable [Fintype ι] [Fintype κ] {w : ι → W} {c : ι → Row} {v : κ → W} {b : κ → Row}
variable {R S : System} {m i j : ℕ} {A : Subst n}
variable {B : Model H (changed R w c)} {C : Model H (changed S v b)} {u : Arrow B C}
variable {p : Row} {a : W} {D : ℕ → Quadratic m}

theorem recover (h : Bend H R d r w c) (g : Bend H S d r v b)
    (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hp : p ∈ S r) (hb : Bounded m p)
    (hw : ∀ i, fits m (w i)) (hc : ∀ i, Bounded m (b i))
    (ha : a.card = d) (hx : ∀ f ∈ R d, f a = 0) :
    ∃ L, C.Records L (bend v b p) ∧ Bounded m (bend v b p) ∧
      (∀ y : W, r < y.card → bend v b p y = 0) ∧
      L (u.g (B.val a)) = ∑ i, c i a * p (w i) ∧
      bend v b p a = ∑ i, b i a * p (v i) := by
  have hd := h.depth
  have hr := h.jump
  obtain ⟨L,hl⟩ := reader (by omega : 0 < r) hp C
  have hh : Bounded m (bend v b p) := by
    intro y hy
    simp [bend_at,hb _ hy,fun j ↦ hc j y hy]
  have he (y : W) (hy : r < y.card) : bend v b p y = 0 := by
    rw [g.high _ (by omega),g.hom r (by omega) _ hp _ hy.ne']
  refine ⟨L,hl,hh,he,?_,?_⟩
  · rw [h.rel B ha hx,vector,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := h.card i
    rw [map_smul,map_smul,smul_eq_mul,fix_eval hu hf hm (by omega) hl hh (hw i)
      (by rw [hi];exact he),g.high _ (by omega)]
  rw [bend_at,g.hom _ (by omega) _ hp _ (by omega),zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem pair_change (h : Bend H R 2 3 w c) (g : Bend H S 2 3 v b)
    (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hp : p ∈ S 3) (hb : Bounded m p) (hw : ∀ i, fits m (w i)) (hc : ∀ i, Bounded m (b i))
    (hi : i < m) (hj : j < m) (hx : ∀ f ∈ R 2, f (i ::ₘ {j}) = 0) :
    ∑ l, c l (i ::ₘ {j}) * p (w l) =
      (∑ l, b l (i ::ₘ {j}) * p (v l)) +
      (∑ z : Box m 2, D j z * p (i ::ₘ z.val)) +
      (∑ z : Box m 2, D i z * p (j ::ₘ z.val)) := by
  obtain ⟨L,hl,hh,he,hu',ha⟩ := h.recover g hu hf hm hp hb hw hc (by simp) hx
  rw [← hu',pair hu hf hm hD hl hh hi hj he,ha]
  have hz (z : Box m 2) := (mem_box.mp z.property).1
  have hj (z : Box m 2) := g.high p
    (a := i ::ₘ z.val) (by simp [hz])
  have hi (z : Box m 2) := g.high p
    (a := j ::ₘ z.val) (by simp [hz])
  simp only [hj,hi]

theorem triple_change (h : Bend H R 3 4 w c) (g : Bend H S 3 4 v b)
    (hu : u.Has A) (hf : Fix A m) (hm : m ≤ n) (hD : expansion u A D)
    (hp : p ∈ S 4) (hb : Bounded m p) (hw : ∀ i, fits m (w i)) (hc : ∀ i, Bounded m (b i))
    (hi : i < m) (hj : j < m) (hk : k < m) (hx : ∀ f ∈ R 3, f (i ::ₘ j ::ₘ {k}) = 0) :
    ∑ l, c l (i ::ₘ j ::ₘ {k}) * p (w l) =
      (∑ l, b l (i ::ₘ j ::ₘ {k}) * p (v l)) +
      (∑ z : Box m 2, D k z * p (i ::ₘ j ::ₘ z.val)) +
      (∑ z : Box m 2, D j z * p (i ::ₘ k ::ₘ z.val)) +
      (∑ z : Box m 2, D i z * p (j ::ₘ k ::ₘ z.val)) := by
  obtain ⟨L,hl,hh,he,hu',ha⟩ := h.recover g hu hf hm hp hb hw hc (by simp) hx
  rw [← hu',triple hu hf hm hD hl hh hi hj hk he,ha]
  have hz (z : Box m 2) := (mem_box.mp z.property).1
  have hk (z : Box m 2) := g.high p
    (a := i ::ₘ j ::ₘ z.val) (by simp [hz])
  have hj (z : Box m 2) := g.high p
    (a := i ::ₘ k ::ₘ z.val) (by simp [hz])
  have hi (z : Box m 2) := g.high p
    (a := j ::ₘ k ::ₘ z.val) (by simp [hz])
  simp only [hk,hj,hi]
end HilbertModality.Rows.Bend
