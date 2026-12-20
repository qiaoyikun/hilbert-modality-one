import HilbertModality.RowGraph
import HilbertModality.RowCount

noncomputable section
namespace HilbertModality.Rows
open TopLayer

variable {H : HF} {R S T : System} {n : ℕ}
variable {B : Model H R} {C : Model H S} {D : Model H T}
variable {u : Arrow B C} {v : Arrow C D} {A F : Subst n}

def Active (n : ℕ) (p : Point) := ∀ i, n ≤ i → p i = 0

theorem Active.bound {p : Point} (hp : Active n p) (d : ℕ) :
    Bounded n (point p d) := by
  intro a ha
  by_cases h : a.card = d
  · rw [point_at _ h]
    exact not_ne_iff.mp fun hx ↦ ha fun i hi ↦
      lt_of_not_ge fun h' ↦ ev_ne hx hi (hp _ h')
  exact point_support _ _ _ h

theorem act_smul (A : Subst n) (c : ℂ) (p : Point) : act A (c • p) = c • act A p := by
  funext i
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem act_add (A : Subst n) (p q : Point) : act A (p+q) = act A p + act A q := by
  funext i; simp [act,mul_add,Finset.sum_add_distrib]

theorem act_zero (A : Subst n) : act A 0 = 0 := by funext i;simp [act]

def Arrow.thenMap (u : Arrow B C) (v : Arrow C D) : Arrow B D :=
  ⟨u.g.trans v.g,fun x y ↦ by simp [u.mult,v.mult]⟩

theorem action {p : Point} {L : Space H →ₗ[ℂ] ℂ} (hu : u.Has A)
    (hL : ∀ i, L (C.val {i}) = p i) (hl : ∀ z ∈ powerFromOne C.law 1, L z = 0) (i : ℕ) :
    L (u.g (B.val {i})) = act A p i := by
  have h := hl _ (hu i)
  rw [map_sub,sub_eq_zero] at h
  simp only [h,Model.lin,map_sum,map_smul,hL,act,smul_eq_mul]

theorem point_read (hr : S 1 = plain (Lex.box n 1)) {p : Point} (hp : Active n p)
    (C : Model H S) :
    ∃ L : Space H →ₗ[ℂ] ℂ, (∀ i, L (C.val {i}) = p i) ∧
      ∀ z ∈ powerFromOne C.law 1, L z = 0 := by
  obtain ⟨L,hL⟩ := C.observer (read_box (k := 1) (by decide) hr.ge
    (point_support _ _) (hp.bound _))
  refine ⟨L,fun i ↦ ?_,fun _ hz ↦ C.kills (fun a ha ↦
    (hL a (by omega)).trans (point_support _ _ _ ha.ne')) hz⟩
  rw [hL _ (by simp),point_at _ (by simp)]
  simp [ev]

theorem Arrow.reverse_act (hu : u.Has A) (hf : u.inv.Has F)
    (hs : S 1 = plain (Lex.box n 1)) {p : Point} (hp : Active n p) :
    act F (act A p) = p := by
  obtain ⟨L,hL,hl⟩ := point_read hs hp C
  have h := action (L := L.comp u.g.toLinearMap) hf (action hu hL hl)
    (fun _ hz ↦ hl _ (u.mem hz))
  funext i
  rw [← h]
  simp [Arrow.inv,hL]

theorem Arrow.act_ne (hu : u.Has A) (hb : B.letters n) (hc : C.letters n)
    (hs : S 1 = plain (Lex.box n 1)) {p : Point} (hp : Active n p) (hn : p ≠ 0) :
    act A p ≠ 0 := by
  obtain ⟨F,hf⟩ := u.inv.matrix hc hb
  intro he
  apply hn
  rw [← Arrow.reverse_act hu hf hs hp,he,act_zero]

theorem Arrow.comp_act {G : Subst n} (hu : u.Has A) (hv : v.Has F)
    (hg : (u.thenMap v).Has G) (ht : T 1 = plain (Lex.box n 1))
    {p : Point} (hp : Active n p) : act G p = act A (act F p) := by
  obtain ⟨L,hL,hl⟩ := point_read ht hp D
  have h := action (L := L.comp v.g.toLinearMap) hu (action hv hL hl)
    (fun _ hz ↦ hl _ (v.mem hz))
  funext i
  rw [← h,← action hg hL hl]
  rfl

end HilbertModality.Rows

/-! Passing to a common ordering of a finite set of points. -/
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem collision (R : ℕ → System) (hv : ∀ t, Valid H (R t))
    (label : ∀ s t, ∀ B : Model H (R s), ∀ C : Model H (R t), Arrow B C → κ)
    (hi : ∀ r s t, ∀ B : Model H (R r), ∀ C : Model H (R s), ∀ D : Model H (R t),
      ∀ (u : Arrow B C) (v : Arrow B D), label r s B C u = label r t B D v → s = t) :
    ModalityAtLeast H 1 := by
  classical
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have := hS.to_subtype
  have hh (s) : ∃ β : S, ∃ B : Model H (R s), B.law ∈ lawOrbit β.val := by
    obtain ⟨B⟩ := (hv s).model
    obtain ⟨β,hβ,hb⟩ := hc _ B.mem
    exact ⟨⟨β,hβ⟩,B,hb⟩
  choose f B hB using hh
  let I := Set.range f
  have := (Set.toFinite I).to_subtype
  choose r hr using (show ∀ i : I, ∃ r, f r = i.val from fun i ↦ i.property)
  let j (s) : I := ⟨f s,s, rfl⟩
  have ar (s) : Nonempty (Arrow (B (r (j s))) (B s)) := by
    have h := hB (r (j s))
    rw [hr] at h
    obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm h) (hB s)
    exact ⟨⟨g,hg⟩⟩
  let u := fun s ↦ Classical.choice (ar s)
  let map := fun s ↦ (j s,label _ _ _ _ (u s))
  have hin : Function.Injective map := by
    intro s t h
    have he : j s = j t := congrArg Prod.fst h
    have hh := congrArg Prod.snd h
    change label _ _ _ _ (u s) = label _ _ _ _ (u t) at hh
    generalize hu : u s = a at hh
    clear hu
    revert a
    rw [he]
    exact fun a ↦ hi _ _ _ _ _ _ a (u t)
  have := Finite.of_injective map hin
  exact not_finite ℕ

theorem labeled (R : ℕ → System) (hv : ∀ t, Valid H (R t))
    (hr : ∀ t, R t 1 = plain (Lex.box n 1))
    (hl : ∀ t, ∀ B : Model H (R t), B.letters n)
    (p : ℕ → ι → Point) (hp : ∀ t i, Active n (p t i))
    (q : ℕ → κ → Point)
    (mark : ∀ s t, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Subst n, u.Has A → ∀ i, ∃ j, ∃ c : ℂ, c ≠ 0 ∧ act A (p t i) = c • q s j)
    (hi : ∀ s t, ∀ B : Model H (R s), ∀ C : Model H (R t), ∀ u : Arrow B C,
      ∀ A : Subst n, u.Has A → (∀ i, ∃ c : ℂ, c ≠ 0 ∧ act A (p t i) = c • p s i) → s = t) :
    ModalityAtLeast H 1 := by
  classical
  have pick (r s) (B : Model H (R r)) (C : Model H (R s)) (u : Arrow B C) :=
    u.matrix (hl r B) (hl s C)
  choose A hA using pick
  choose f hf using (fun r s B C u ↦ mark r s B C u _ (hA r s B C u))
  refine collision R hv f ?_
  intro r s t B C D u v he
  let w := u.inv.thenMap v
  have hm := hA s r C B u.inv
  have hu := hA r s B C u
  have hv' := hA r t B D v
  have hw := hA s t C D w
  apply hi _ _ _ _ _ _ hw
  intro i
  obtain ⟨a,ha,ha'⟩ := hf r s B C u i
  obtain ⟨b,hb,hb'⟩ := hf r t B D v i
  rw [← he] at hb'
  have he' := Arrow.reverse_act hu hm (hr s) (hp s i)
  rw [ha',act_smul] at he'
  refine ⟨b/a,div_ne_zero hb ha,?_⟩
  rw [Arrow.comp_act hm hv' hw (hr t) (hp t i),hb',act_smul]
  nth_rw 1 [← he']
  rw [smul_smul,div_mul_cancel₀ _ ha]
end HilbertModality.Rows
