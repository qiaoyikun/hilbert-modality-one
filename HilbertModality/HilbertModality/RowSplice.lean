import HilbertModality.RowVelocities
import HilbertModality.RowJoin

/-! Filtered presentations with a variable middle layer and evaluation tail. -/
noncomputable section
namespace HilbertModality.Rows.Tangent
open Module Fibers TopLayer Infinitesimal
variable {H : HF} {ι : Type} {k d : ℕ} {R : System} {f g : Row}

section
variable {Q : System} {S : Set Row} {p : ℕ → Point}

def splice (H : HF) (d : ℕ) (Q : System) (S : Set Row) (p : ℕ → Point) : System :=
  fun k ↦ if k < d then Q k else if k = d then S else points p k (coeff H k)

structure Links (H : HF) (d : ℕ) (Q : System) (S : Set Row) (p : ℕ → Point) : Prop where
  start : 2 ≤ d
  base : Layered H (d-1) Q
  size : Sized d (coeff H d) S
  support : ∀ f ∈ S, Supported d f
  step : ∀ f ∈ S, ∀ i, shift i f ∈ hull Q (d-1)
  attach : ∀ i, i < coeff H (d+1) → point (p i) d ∈ Submodule.span ℂ S
  tail : ∀ k, d < k → k ≤ lastDegree H → Sized k (coeff H k) (points p k (coeff H k))
  decrease : ∀ k, d < k → k < lastDegree H → coeff H (k+1) ≤ coeff H k

theorem Links.layered (h : Links H d Q S p) :
    Layered H (lastDegree H) (splice H d Q S p) := by
  constructor
  · intro k hk he
    rw [splice]
    split
    · exact h.base.size _ hk (by omega)
    split
    · subst k;exact h.size
    exact h.tail _ (by omega) he
  · intro k hk he
    rw [splice]
    split
    · exact h.base.homogeneous _ hk (by omega)
    split
    · subst k;exact h.support
    rintro _ ⟨i,rfl⟩;exact point_support _ _
  intro k hk he f hf i
  rw [splice] at hf
  rw [hull,splice]
  split at hf
  · rw [if_pos (by omega)]
    exact h.base.step _ hk (by omega) _ hf i
  split at hf
  · subst d
    rw [if_pos (by omega)]
    exact h.step _ hf _
  obtain ⟨l,rfl⟩ := hf
  rw [point_shift _ hk,if_neg (by omega)]
  apply Submodule.smul_mem
  split
  · subst k;exact h.attach l l.isLt
  exact Submodule.subset_span ⟨⟨l.val,l.isLt.trans_le (h.decrease _ (by omega) he)⟩,rfl⟩

def build (H : HF) (d : ℕ) (Q : System) (S : Set Row) (p : ℕ → Point) :=
  stop H (splice H d Q S p)

theorem Links.valid (h : Links H d Q S p) (ha : Admissible H) :
    Valid H (build H d Q S p) := h.layered.valid ha.wellFormed

theorem below (he : d ≤ lastDegree H) (hk : k < d) :
    build H d Q S p k = Q k := by
  simp [build,stop,splice,hk,hk.le.trans he]

theorem level (he : d ≤ lastDegree H) : build H d Q S p d = S := by
  simp [build,stop,splice,he]

theorem above (he : k ≤ lastDegree H) (hk : d < k) :
    build H d Q S p k = points p k (coeff H k) := by
  simp [build,stop,splice,he,hk.not_gt,hk.ne']

theorem Links.hom (h : Links H d Q S p) (k) (hk : 0 < k)
    (f : Row) (hf : f ∈ build H d Q S p k) : Supported k f := by
  by_cases he : k ≤ lastDegree H
  · simp only [build,stop,if_pos he] at hf
    exact h.layered.homogeneous k hk he f hf
  simp [build,stop,he] at hf

theorem varying {P : Set (ι → ℂ)} {U : (ι → ℂ) → Set Row} {p : (ι → ℂ) → ℕ → Point}
    (he : d ≤ lastDegree H)
    (hv : ∀ x ∈ P, Valid H (build H d Q (U x) (p x)))
    (hu : Listable P (coeff H d) U)
    (hp : ∀ i j, PolyOn id (fun x ↦ p x i j)) :
    Vary H P (fun x ↦ build H d Q (U x) (p x)) := by
  intro k hk hd
  rcases lt_trichotomy k d with h|rfl|h
  · apply Rows.fixed hv hk hd
    intro x y;rw [below he h,below he h]
  · simpa only [level he] using hu
  exact ⟨fun x i ↦ point (p x i.val) k,fun i ↦ point_poly (p := fun x ↦ p x i.val) (hp _)
    _,fun x _ ↦ (above hd h).symm⟩

end

theorem decompose {t : ℕ} {w : Unit → W}
    (h : Bend H R d t w (fun _ ↦ f)) (hg : g ∈ reads (changed R w (fun _ ↦ f))) :
    ∃ u ∈ hull R d, ∃ b : ℂ, ∀ a : W, a.card = d → g a = u a + b*f a := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,⟨v,hv,rfl⟩⟩ := Set.mem_iUnion.mp hg
    by_cases he : k+1 = d
    · refine ⟨v,Submodule.subset_span (he ▸ hv),v (w ()),?_⟩
      intro a _;simp [bend_at]
    refine ⟨0,Submodule.zero_mem _,v (w ()),?_⟩
    intro a ha;simp [bend_at,h.hom _ (by omega) v hv a (by omega)]
  | zero => exact ⟨0,Submodule.zero_mem _,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,b,hb⟩ := hx
    obtain ⟨v,hv,c,hc⟩ := hy
    refine ⟨u+v,Submodule.add_mem _ hu hv,b+c,fun a ha ↦ ?_⟩
    rw [Pi.add_apply,hb a ha,hc a ha,Pi.add_apply];ring
  | smul c x _ hx =>
    obtain ⟨u,hu,b,hb⟩ := hx
    refine ⟨c • u,Submodule.smul_mem _ c hu,c*b,fun a ha ↦ ?_⟩
    rw [Pi.smul_apply,hb a ha,Pi.smul_apply,smul_eq_mul,smul_eq_mul];ring

theorem lower {P : Set (Vec 2)} {S : Vec 2 → System}
    (hc : ConstructibleSet P ∧ natDim 2 ≤ affineDim P)
    (hv : ∀ a ∈ P, Valid H (S a)) (hp : Vary H P S)
    (ht : ∀ a ∈ P, ∀ D, Leibniz D → ∀ A, Moves (S a) A D → ∀ i, D (a i) = 0) :
    ModalityAtLeast H 2 := by
  apply Infinitesimal.lower hc.1 hv hp hc.2
  intro a ha B D hD v
  obtain ⟨A,hA⟩ := moves hD v
  exact ht a ha D hD A hA
end HilbertModality.Rows.Tangent
