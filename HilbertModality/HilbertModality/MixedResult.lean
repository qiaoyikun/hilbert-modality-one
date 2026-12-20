import HilbertModality.MixedRows
import HilbertModality.StemMatrix

noncomputable section
namespace HilbertModality.Rows.Mixed
open Lex TopLayer
variable {H : HF} {i s t : ℕ} {B : Model H (data H s)} {C : Model H (data H t)}
variable {u : Arrow B C} {A : Subst 3}
variable (h : Shape H)

section
variable {p : Point} {L M : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (bend w (terms t) (point p 3)))

def rho (p : Point) := p 0 * p 1 * (p 0 - p 1)

theorem lowEval (p : Point) {a : W} (ha : a.card = 2) :
    bend w (terms t) (point p 3) a = rho p * pair t a := by
  rw [bend_at,Fin.sum_univ_two]
  simp [terms,point,atDeg,ev,w,ha,rho]
  ring

theorem pullPair (A : Subst 3) (i j : ℕ) (t) : pull A {i,j} (pair t) =
    A i 2 * (A j 0 + coeffs t * A j 1) + A j 2 * (A i 0 + coeffs t * A i 1) := by
  norm_num [pull_cons,Stem.pull_one,Fin.sum_univ_succ,pair,delta,Stem.two_eq]
  ring

include hL

theorem two (A : Subst 3) (i j) : L (C.law (C.lin (A i)) (C.lin (A j))) =
    rho p * (A i 2 * (A j 0 + coeffs t * A j 1) + A j 2 * (A i 0 + coeffs t * A i 1)) := by
  rw [← pull_one C A j,← C.pull_mul _ _ _ (by simp),Model.record_pull hL _ (by simp),
    ← pullPair,← pull_coeff]
  exact pull_congr _ _ (fun _ ha _ ↦ lowEval p (by simpa using ha))

include h

theorem cap (a : W) (ha : 3 < a.card) : L (C.val a) = 0 := by
  rw [hL _ (by omega),(change h t).high _ (by omega),point_support _ _ _ (by omega)]

theorem three (hu : u.Has A) {a : W} (ha : a.card = 3) :
    L (u.g (B.val a)) = ev (act A p) a := by
  have hv := u.leading hu (a := a) (by omega)
  rw [ha] at hv
  rw [C.component (cap h hL) hv,Model.record_pull hL _ (by omega),← pull_point A p ha]
  exact pull_congr _ _ (fun _ hb _ ↦ (change h t).high _ (by omega))

theorem source (hu : u.Has A) (hi : i < 2) :
    L (u.g (B.val {2,i})) = pair s {2,i} * rho (act A p) := by
  rw [rel h B hi,map_smul,map_smul,map_sub,map_sub,
    three h hL hu (by simp [w]),three h hL hu (by simp [w])]
  rw [smul_eq_mul]
  congr 1
  simp [w,ev,rho]
  ring

end

section
variable {p : Point} {L M : Space H →ₗ[ℂ] ℂ}
variable (hL : C.Records L (bend w (terms t) (point p 3)))

include h hL

theorem cross (hM : C.Records M (point p 2)) (A : Subst 3) (i : ℕ)
    {x} (hx : x ∈ powerFromOne C.law 1) :
    L (C.law (C.lin (A i)) x) = act A p i * M x := by
  apply sub_eq_zero.mp
  apply C.kills (L := L.comp (C.law (C.lin (A i))) - act A p i • M) _ hx
  intro a ha
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,hM _ (by omega)]
  apply sub_eq_zero.mpr
  rw [Model.lin,map_sum,LinearMap.sum_apply,map_sum,act,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,
    C.tab _ _ (by simp) (by omega),hL _ (by simp),(change h t).high _ (by simp;omega)]
  simp [point,atDeg,ev_cons,mul_assoc]

theorem target (hu : u.Has A) (hM : C.Records M (point p 2)) (hz : act A p 2 = 0) (i) :
    L (u.g (B.val {2,i})) =
      L (C.law (C.lin (A 2)) (C.lin (A i))) +
        act A p i * M (u.g (B.val {2}) - C.lin (A 2)) := by
  let d := fun j ↦ u.g (B.val {j}) - C.lin (A j)
  have he (j) : u.g (B.val {j}) = C.lin (A j) + d j := (add_sub_cancel _ _).symm
  have hd : L (C.law (d 2) (d i)) = 0 :=
    C.kills (cap h hL) (square_mul C.mem.2.2.1 (hu _) (hu _))
  have hx : B.val {2,i} = B.law (B.val {2}) (B.val {i}) := by
    rw [B.tab _ _ (by simp) (by simp),Multiset.singleton_add]
    rfl
  rw [hx,u.mult,he 2,he i,add_sub_cancel_left,map_add C.law,LinearMap.add_apply,map_add,map_add,
    map_add,map_add,map_add,hd,C.mem.2.1 (d 2),cross h hL hM A 2 (hu i),
    cross h hL hM A i (hu 2),hz,zero_mul,add_zero,add_zero]

end

theorem marked (A : Subst 3) (t) (i : Fin 4) :
    rho (Line.pt t i.val) = 0 ∨
      ∀ j, A j 0 + coeffs t * A j 1 = act A (Line.pt t i.val) j := by
  fin_cases i
  · left;norm_num [rho,Line.pt,axis]
  · left;norm_num [rho,Line.pt,Line.t,axis]
  · left;norm_num [rho,Line.pt,Line.t,axis]
  right
  intro j
  norm_num [coeffs,Line.pt,act,Fin.sum_univ_succ,axis,mul_comm]

section
include h
theorem proportional (hu : u.Has A) (l : Fin 4) (hz : act A (Line.pt t l.val) 2 = 0) :
    ∃ c : ℂ, ∀ i, i < 2 →
      pair s {2,i} * rho (act A (Line.pt t l.val)) = act A (Line.pt t l.val) i * c := by
  let p := Line.pt t l.val
  obtain ⟨L,hL⟩ := cubic h (Line.active t l.val) C
  obtain ⟨M,hM⟩ := C.observer (quadRead h (Line.active t l.val) t)
  refine ⟨rho p * A 2 2 + M (u.g (B.val {2}) - C.lin (A 2)),?_⟩
  intro i hi
  rw [← source h hL hu hi,target h hL hu hM hz,two hL]
  unfold p
  rcases marked A t l with he|he
  · rw [he];ring
  rw [he i,he 2,hz]
  ring

theorem quartic (hu : u.Has A) (l : Fin 4) (hz : act A (Line.pt t l.val) 2 = 0) :
    let q := act A (Line.pt t l.val)
    q 0 * q 1 * (q 0 - q 1) * (q 1 - coeffs s * q 0) = 0 := by
  obtain ⟨c,hc⟩ := proportional h hu l hz
  have h₀ := hc 0 (by decide)
  have h₁ := hc 1 (by decide)
  norm_num [pair,delta,Stem.two_eq] at h₀ h₁
  let q := act A (Line.pt t l.val)
  change rho q * (q 1 - coeffs s * q 0) = 0
  linear_combination q 1 * h₀ - q 0 * h₁

end

def list (s : ℕ) : Fin 4 ⊕ Unit → Point := Sum.elim (fun i ↦ Line.pt s i.val) (fun _ ↦ axis 2)

theorem cover {q : Point} (hq : Active 3 q) (hn : q ≠ 0)
    (hp : ∀ i, i < 2 → q 2 * q i = 0)
    (he : q 2 = 0 → q 0 * q 1 * (q 0 - q 1) * (q 1 - coeffs s * q 0) = 0) :
    ∃ j, ∃ c : ℂ, c ≠ 0 ∧ q = c • list s j := by
  suffices ∃ j, ∃ c : ℂ, q = c • list s j by
    obtain ⟨j,c,hc⟩ := this
    exact ⟨j,c,fun h ↦ hn (by rw [hc,h,zero_smul]),hc⟩
  have ext3 (r : Point) (hr : Active 3 r)
      (h0 : q 0 = r 0) (h1 : q 1 = r 1) (h2 : q 2 = r 2) : q = r := by
    funext i
    by_cases hi : 3 ≤ i
    · rw [hq i hi,hr i hi]
    interval_cases i <;> assumption
  by_cases hz : q 2 = 0
  · specialize he hz
    simp only [mul_eq_zero,sub_eq_zero] at he
    rcases he with ((h0|h1)|h2)|h3
    · refine ⟨.inl 0,q 1,ext3 _ ?_ ?_ ?_ ?_⟩ <;> norm_num [list,Line.pt,axis,h0,hz,Active]
      intro i hi
      simp [show i ≠ 1 by omega]
    · refine ⟨.inl 1,q 0,ext3 _ ?_ ?_ ?_ ?_⟩ <;>
        norm_num [list,Line.pt,Line.t,axis,h1,hz,Active]
      intro i hi
      simp [show i ≠ 0 by omega]
    · refine ⟨.inl 2,q 0,ext3 _ ?_ ?_ ?_ ?_⟩ <;>
        norm_num [list,Line.pt,Line.t,axis,h2,hz,Active]
      intro i hi
      simp [show i ≠ 0 by omega,show i ≠ 1 by omega]
    · unfold coeffs at h3
      refine ⟨.inl 3,q 0,ext3 _ ?_ ?_ ?_ ?_⟩ <;>
        norm_num [list,Line.pt,axis,h3,hz,Active,mul_comm]
      intro i hi
      simp [show i ≠ 0 by omega,show i ≠ 1 by omega]
  have h0 := (mul_eq_zero.mp (hp 0 (by decide))).resolve_left hz
  have h1 := (mul_eq_zero.mp (hp 1 (by decide))).resolve_left hz
  refine ⟨.inr (),q 2,ext3 _ ?_ ?_ ?_ ?_⟩ <;> norm_num [list,axis,h0,h1,Active]
  intro i hi
  simp [show i ≠ 2 by omega]

include h
theorem lower : ModalityAtLeast H 1 := by
  refine labeled (data H) (fun s ↦ (change h s).valid) (first h)
    (fun _ B ↦ letters h B) (fun s (i : Fin 4) ↦ Line.pt s i.val)
    (fun _ _ ↦ (Line.active _ _).mono (by decide)) list ?_ (fun _ _ _ _ _ _ _ ↦ Line.four)
  intro s t B C u A hu i
  have ha := (Line.active t i.val).mono (show 2 ≤ 3 by decide)
  exact cover (Arrow.active hu (letters h B) (first h _) ha)
    (Arrow.act_ne hu (letters h B) (letters h C) (first h _) ha (Line.nonzero _ _))
    (fun _ hi ↦ plane h hu (Line.active _ _) hi) (quartic h hu i)
end HilbertModality.Rows.Mixed
