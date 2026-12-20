import HilbertModality.RowGraph
import HilbertModality.RowCount

/-! Simultaneous changes of relations in degree d with values in the socle of
degree r. In the inverse system they change each degree-r row by a degree-d row. -/
noncomputable section
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {R : System} {n d r k : ℕ}
variable {ι : Type} [Fintype ι] {w : ι → W} {c : ι → Row}

def bend (w : ι → W) (c : ι → Row) : Row →ₗ[ℂ] Row where
  toFun p := p + ∑ i, p (w i) • c i
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib];abel
  map_smul' a f := by simp [smul_add,Finset.smul_sum,smul_smul]

theorem bend_at (p : Row) (a : W) :
    bend w c p a = p a + ∑ i, p (w i) * c i a := by
  simp [bend,Finset.sum_apply]

def changed (R : System) (w : ι → W) (c : ι → Row) : System :=
  fun k ↦ bend w c '' R k

structure Bend (H : HF) (R : System) (d r : ℕ) (w : ι → W) (c : ι → Row) : Prop where
  base : Valid H R
  hom : ∀ k, 0 < k → ∀ f ∈ R k, Supported k f
  depth : 2 ≤ d
  jump : d < r
  card : ∀ i, (w i).card = r
  supp : ∀ i, Supported d (c i)
  step : ∀ i j, shift j (c i) ∈ hull R (d-1)
  socle : ∀ k, r < k → ∀ p ∈ R k, ∀ a : W, 0 < a.card →
    ∑ i, p (a + w i) • c i = 0

namespace Bend
variable (h : Bend H R d r w c)
include h

theorem off {p : Row} (hp : Supported k p) (hk : k ≠ r) : bend w c p = p := by
  have hz (i) := hp (w i) (by rw [h.card];exact hk.symm)
  simp [bend,hz]

theorem same (hk : 0 < k) (hr : k ≠ r) : changed R w c k = R k := by
  ext f
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [h.off (h.hom k hk p hp) hr]
  exact fun hf ↦ ⟨f,hf,h.off (h.hom k hk f hf) hr⟩

theorem high (p : Row) {a : W} (ha : a.card ≠ d) : bend w c p a = p a := by
  simp [bend_at,fun i ↦ h.supp i a ha]

theorem leading (hk : 0 < k) {p : Row} (hp : p ∈ R k) {a : W} (ha : a.card = k) :
    bend w c p a = p a := by
  by_cases hr : k = r
  · exact h.high _ (by have := h.jump;omega)
  rw [h.off (h.hom _ hk _ hp) hr]

theorem annihilate (hk : 0 < k) {p : Row} (hp : p ∈ R k) (a : W) (ha : 0 < a.card) :
    ∑ i, p (a + w i) • c i = 0 := by
  by_cases he : r < k
  · exact h.socle k he p hp a ha
  have hz (i) := h.hom _ hk _ hp (a + w i) (by rw [Multiset.card_add,h.card];omega)
  simp [hz]

theorem shift_eq (hk : 0 < k) {p : Row} (hp : p ∈ R k) (i) :
    bend w c (shift i p) = shift i p := by
  have hz := h.annihilate hk hp {i} (by simp)
  have hn (j) := Multiset.card_pos.mp (show 0 < (w j).card by rw [h.card];have := h.jump;omega)
  simp only [Multiset.singleton_add] at hz
  simp [bend,shift_eval,hn,hz]

omit h in
theorem read_map {p : Row} (hp : p ∈ reads R) : bend w c p ∈ reads (changed R w c) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    exact read (k := k+1) (by omega) ⟨x,hk,rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx

theorem valid : Valid H (changed R w c) where
  wf := h.base.wf
  size := by
    intro k hk he
    obtain ⟨p,hp,hs⟩ := h.base.size _ hk he
    refine ⟨bend w c ∘ p,by rw [changed,← hp,Set.range_comp],hs.congr ?_⟩
    intro i a ha
    exact h.leading hk (hp ▸ Set.mem_range_self i) ha
  cut := by
    intro k hk he
    simp [changed,h.base.cut _ hk he]
  support := by
    rintro k hk _ ⟨p,hp,rfl⟩ a ha
    by_cases hr : k = r
    · rw [h.high _ (by have := h.jump;omega),h.base.support _ hk _ hp _ ha]
    rw [h.off (h.hom _ hk _ hp) hr,h.base.support _ hk _ hp _ ha]
  step := by
    rintro k hk _ ⟨p,hp,rfl⟩ i
    have hg := read_map (w := w) (c := c) (h.base.step k hk p hp i)
    rw [h.shift_eq hk hp] at hg
    change shift i (p + ∑ j, p (w j) • c j) ∈ _
    rw [map_add,map_sum]
    refine Submodule.add_mem _ hg (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [map_smul]
    apply Submodule.smul_mem
    have hd := h.depth
    have hr := h.jump
    apply hull_read (k := d-1) (by omega)
    rw [hull,h.same (by omega) (by omega)]
    exact h.step _ _

theorem letters (hr : R 1 = plain (Lex.box n 1)) (B : Model H (changed R w c)) :
    B.letters n := by
  have hd := h.depth
  have ht := h.jump
  apply letters_box B ((h.same (by decide) (by omega)).trans hr)
  rintro k hk _ ⟨p,hp,rfl⟩ _ _
  rw [h.high _ (by simp;omega),h.hom _ (by omega) _ hp _ (by simp;omega)]

omit h in
theorem reader (hk : 0 < k) {p : Row} (hp : p ∈ R k) (B : Model H (changed R w c)) :
    ∃ L, B.Records L (bend w c p) :=
  B.pick hk ⟨p,hp,rfl⟩
end Bend
end HilbertModality.Rows
