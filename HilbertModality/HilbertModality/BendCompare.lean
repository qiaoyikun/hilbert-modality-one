import HilbertModality.BendChange

noncomputable section
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {R : System} {n d r : ℕ} {ι : Type} [Fintype ι] {w : ι → W} {c : ι → Row}

def Misses (A : Subst n) (m : ℕ) (a : W) : Prop :=
  ∃ i ∈ a, ∀ j : Fin n, j.val < m → A i j = 0

variable {m : ℕ} {A : Subst n} {a : W}

theorem Misses.vanish (h : Misses A m a) {p : Row} (hp : Bounded m p) :
    pull A a p = 0 := by
  obtain ⟨i,hi,hz⟩ := h
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [pull_cons]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < m
  · rw [hz j hj,zero_smul]
  rw [pull_vanish A (f := fun x ↦ p (j.val ::ₘ x))
    (fun _ _ _ ↦ hp _ (fun hf ↦ hj (hf _ (Multiset.mem_cons_self _ _)))),smul_zero]

namespace Bend
variable (h : Bend H R d r w c)
include h

theorem hidden {B : Model H (changed R w c)} {L} {p : Row} (hl : B.Records L (bend w c p))
    (hp : Bounded m p) {j} (ha : 0 < a.card) (hd : d ≤ j + a.card)
    (hz : Misses A m a) : Invisible B L (pull A a B.val) j := by
  apply invisible
  intro b hb
  rw [B.mem.2.1,← LinearMap.comp_apply,pull_map]
  have he := hz.vanish (p := fun x ↦ p (b+x))
    (fun x hx ↦ hp _ (fun hf ↦ hx fun i hi ↦ hf i (Multiset.mem_add.mpr (.inr hi))))
  rw [← he]
  apply pull_congr
  intro x hx _
  rw [LinearMap.comp_apply,B.tab _ _ (by omega) (by omega),hl _ (by simp;omega),
    h.high _ (by rw [Multiset.card_add];omega)]

end Bend

end HilbertModality.Rows

/-! The comparison equation, tested on a specified homogeneous coordinate p.
The unobserved factors kill all higher-order corrections to the generators. -/
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {R : System} {n d r : ℕ} {ι : Type} [Fintype ι] {w : ι → W} {c : ι → Row}

namespace Bend
variable (h : Bend H R d r w c)
include h

variable {B : Model H (changed R w c)} {κ : Type} [Fintype κ] {v : κ → W} {b : κ → Row}
variable {C : Model H (changed R v b)} {u : Arrow B C} {A : Subst n}
variable (g : Bend H R d r v b)

include g in
theorem compare (hu : u.Has A) {p : Row} (hp : p ∈ R r)
    {i : ℕ} {a : W} (ha : (i ::ₘ a).card = d)
    (hx : ∀ f ∈ R d, f (i ::ₘ a) = 0)
    (hhide : ∀ L, C.Records L (bend v b p) →
      Invisible C L (C.lin (A i)) a.card ∧ Invisible C L (pull A a C.val) 1) :
    ∑ j, pull A (i ::ₘ a) (b j) * p (v j) = ∑ j, c j (i ::ₘ a) * pull A (w j) p := by
  have hd := h.depth
  have ht := h.jump
  have ha' := ha
  rw [Multiset.card_cons] at ha'
  have hb : 0 < a.card := by omega
  obtain ⟨L,hL⟩ := C.pick (k := r) (by omega) (show bend v b p ∈ changed R v b r from
    ⟨p,hp,rfl⟩)
  have hz (x : W) (hx : r < x.card) : L (C.val x) = 0 := by
    rw [hL _ (by omega),g.high _ (by omega),g.hom _ (by omega) _ hp _ hx.ne']
  obtain ⟨J,hJ,hF⟩ := u.functional (h.change B) L (fun _ ↦ C.kills hz)
  obtain ⟨hX,hY⟩ := hhide L hL
  have hy := u.leading hu hb
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [hk] at hy hX
  have hh := hF {i} a 0 k _ _ (by simp) hk (by omega) (hu i) hy hY hX
  rw [← C.pull_mul _ _ _ hb,h.leading_rel g hu ha hx,Multiset.singleton_add,
    correction,map_smul,map_smul,smul_eq_mul] at hh
  have hl (j) : L (u.g (B.val (w j))) = pull A (w j) p := by
    have hm := u.leading hu (show 0 < (w j).card by rw [h.card];omega)
    rw [h.card] at hm
    rw [C.component hz hm,Model.record_pull hL _ (by rw [h.card];omega)]
    exact pull_congr _ _ fun _ ht' _ ↦ g.high _ (by rw [h.card] at ht';omega)
  have hr (j) : J (C.val (v j)) = ((r:ℂ)-d) * p (v j) := by
    rw [hJ _ (C.positive (by rw [g.card];omega)),hL _ (by rw [g.card];omega),
      g.high _ (by rw [g.card];omega)]
  have hn : (r:ℂ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.jump.ne')
  apply mul_left_cancel₀ hn
  simp only [vector,map_sum,map_smul,hr,hl,smul_eq_mul] at hh
  rw [← hh,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

include g in
theorem compare_box (hu : u.Has A) {p : Row} (hp : p ∈ R r) {m : ℕ} (hm : Bounded m p)
    {i : ℕ} {a : W} (ha : (i ::ₘ a).card = d)
    (hx : ∀ f ∈ R d, f (i ::ₘ a) = 0)
    (hi : ∀ j : Fin n, j.val < m → A i j = 0) (hz : Misses A m a) :
    ∑ j, pull A (i ::ₘ a) (b j) * p (v j) = ∑ j, c j (i ::ₘ a) * pull A (w j) p := by
  apply h.compare g hu hp ha hx
  intro L hl
  rw [Multiset.card_cons] at ha
  have := h.depth
  rw [← pull_one]
  exact ⟨g.hidden hl hm (by simp) (by simp;omega) ⟨i,by simp,hi⟩,
    g.hidden hl hm (by omega) (by omega) hz⟩

end Bend

end HilbertModality.Rows
