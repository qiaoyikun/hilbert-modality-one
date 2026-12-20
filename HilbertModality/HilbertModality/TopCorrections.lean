import HilbertModality.TangentRestriction
import HilbertModality.FanParameters

/-! Deformations into the socle via a chosen list of top words. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {r k n d : ℕ}
open Lex

section
variable [Fintype ι] [Fintype κ] {w : ι → W} {c : ι → Row} {v : κ → W} {b : κ → Row}

def initialRows (H : HF) := stop H (lex H)

theorem initialRows.at_level (he : k ≤ lastDegree H) : initialRows H k = lex H k := if_pos he

theorem initialRows.first (he : 1 ≤ lastDegree H) (hn : embDim H = n) :
    initialRows H 1 = plain (box n 1) := by rw [at_level he,lex_first,hn]

theorem initialRows.valid (ha : Admissible H) : Valid H (initialRows H) :=
  (lex_layered ha _).valid ha.wellFormed

theorem top_edit (ha : Admissible H) (hd : 2 ≤ d) (he : r = lastDegree H) (hr : d < r)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hw : ∀ i, (w i).card = r) (hc : ∀ i, InBox n d (c i)) :
    Bend H (initialRows H) d r w c := by
  refine ⟨initialRows.valid ha,(lex_layered ha _).hom,hd,hr,hw,
    fun i ↦ (hc i).supp,?_,?_⟩
  · intro i j
    rw [hull,initialRows.at_level (by omega : d-1 ≤ lastDegree H)]
    apply in_box (R := lex H) (lex_cover (by omega : 0 < d-1) hm)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      exact (hc i).supp.shifted _
    exact (hc i).bound.shifted _
  intro k hk f hf
  rw [(initialRows.valid ha).cut _ (by omega) (by omega)] at hf
  contradiction

theorem Bend.constraint {R T : System} (h : Bend H R d r w c) (g : Bend H T d r v b)
    {B : Model H (changed R w c)} {C : Model H (changed T v b)}
    {u : Arrow B C} {A : Subst n}
    (hu : u.Has A) (hk : 0 < k) {a : W} (ha : a.card = k) (hx : ∀ p ∈ R k, p a = 0)
    {p} (hp : p ∈ T k) : pull A a p = 0 := by
  have he : ∀ p ∈ changed R w c k, p a = 0 := by
    rintro _ ⟨q,hq,rfl⟩
    rw [h.leading hk hq ha,hx q hq]
  have he' := Arrow.constraint hu h.valid g.valid hk ha he (Set.mem_image_of_mem _ hp)
  rw [← he']
  exact pull_congr _ _ (fun x h' _ ↦ (g.leading hk hp (h'.trans ha)).symm)

end

variable {R : System}
variable [Fintype ι] {w : ι → W} {c : (κ → ℂ) → ι → Row} {P : Set (κ → ℂ)}

theorem Bend.family (hr : Valid H R) (hp : ConstructibleSet P)
    (hl : R 1 = plain (box n 1)) (h : ∀ x ∈ P, Bend H R d r w (c x))
    (hc : ∀ i a, PolyOn id fun x ↦ c x i a) :
    Motion.Family H P (fun x ↦ changed R w (c x)) n := by
  refine ⟨hp,fun x hx ↦ (h x hx).valid,(Vary.const hr).changed w hc,?_,
    fun x B ↦ (h x x.property).letters hl B⟩
  intro x
  have h' := h x x.property
  exact (h'.same (by decide) (by have := h'.jump;have := h'.depth;omega)).trans hl

theorem Bend.axis_zero {v t : ι → Row} (h : Bend H R d r w v) (g : Bend H R d r w t)
    {B : Model H (changed R w v)} {C : Model H (changed R w t)}
    {u : Arrow B C} {A : Subst n} (hu : u.Has A)
    (hk : 0 < k) {i} (hz : ∀ f ∈ R k, f (pure i k) = 0)
    {j : Fin n} (hj : point (axis j.val) k ∈ R k) : A i j = 0 := by
  have hh := h.constraint g hu hk (pure_card i k) hz hj
  rw [pull_point _ _ (pure_card _ _),ev_pure,act_axis] at hh
  exact not_ne_iff.mp fun hn ↦ pow_ne_zero _ hn hh
end HilbertModality.Rows
