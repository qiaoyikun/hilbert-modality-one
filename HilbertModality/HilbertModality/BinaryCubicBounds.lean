import HilbertModality.BinaryLastEquations

/-! The terminal two-dimensional layers and the full upper bound in row C. -/
noncomputable section
namespace HilbertModality.Binary.Lifting
open Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {n k : ℕ} {D : ℂ →+ ℂ} {a b c : ℂ}
local notation (name := phiCLShift) "φ" => algebraMap ℂ A.carrier

namespace Obstruction
open Adapt
variable {E : Type} [AddCommGroup E] [Module ℂ E] {J K L M P Q R Z U V W : E} {u v p q : ℂ}

namespace Last
open Tail.Middle2
variable {w : A.carrier} {r : ℂ} {N : ℕ} {F G H : A.carrier →ₗ[ℂ] E}

namespace Main
variable (f : Main A x y w N n v a p u q r)
include f

theorem singleShift {B C D L M : ℂ} (h :
    G (x*(φ B*x^(n+2)))+H (x*diagonal x y w N n a B C D L M) = 0) :
    B • shift x y a G H (n+1)+C • H (x^(N+1)*y)+L • H (x^(N+2)) = 0 := by
  have hh : x*diagonal x y w N n a B C D L M =
      φ B*((y-φ a*x)*x^(n+1))+φ C*(x^(N+1)*y)+φ L*x^(N+2) := by
    unfold diagonal
    linear_combination φ a*f.kill+φ D*f.cross+φ M*f.stop
  rw [hh,show x*(φ B*x^(n+2)) = φ B*x^(n+1+2) by ring] at h
  simp only [map_add H,push] at h
  rw [shift]
  linear_combination (norm := module) h

theorem farShift (hk : Core x y w N n v a p u q r F G H) (hi : n+2 ≤ k) :
    v • shift x y a G H k = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  have h := f.dy hk (x^2*x^i)
  have hh : x^2*x^i*diagonal x y w N n a (2*v) (2*p) (2*u) (3*q) (3*r) =
      φ (2*v)*((y-φ a*x)*x^(n+2+i)) := by
    unfold diagonal
    rw [pow_add x (n+2) i]
    linear_combination x^i*x*φ a*f.kill+x^i*(φ (2*p)+x*φ (2*u))*f.cross+
      x^i*(φ (3*q)+x*φ (3*r))*f.stop
  rw [hh,show x^2*x^i*(φ (2*v)*x^(n+2)) = φ (2*v)*x^(n+2+i+2) by
    rw [pow_add x (n+2+i) 2,pow_add x (n+2) i];ring,push,push] at h
  rw [shift]
  apply vanish (two_ne_zero (α := ℂ))
  linear_combination (norm := module) h

theorem topShift :
    shift x y a G H (N+1) = H (x^(N+1)*y)-a • H (x^(N+2)) := by
  rw [shift,f.stop,map_zero,zero_add,
    show (y-φ a*x)*x^(N+1) = x^(N+1)*y-φ a*x^(N+2) by ring,map_sub,push]

theorem rules (hk : Core x y w N n v a p u q r F G H) :
    Rules N n v a p u q r (shift x y a G H n) (H (x*w)) (H (x^N*y))
      (H (x^(N+1)*y)) (H (x^(N+1))) (H (x^(N+2))) (shift x y a G H (n+1))
      (shift x y a G H N) := by
  refine ⟨?_,?_,f.singleShift (f.dx hk x),f.singleShift (f.dy hk x),f.remainder hk,
    f.translate hk,f.shear hk,?_,?_,fun h ↦ f.farShift hk h,?_,?_⟩
  · have hx := f.dx hk 1
    simp only [one_mul,diagonal,map_add H,push] at hx
    rw [shift]
    linear_combination (norm := module) hx
  · have hy := f.dy hk 1
    simp only [one_mul,diagonal,map_add H,push] at hy
    rw [shift]
    linear_combination (norm := module) hy
  · intro h;rw [h]
  · intro h;rw [h]
  · intro h;rw [h];exact f.topShift
  intro h
  rw [← f.topShift (G := G)]
  exact f.farShift hk (by omega)

theorem finish (hd : N ≠ 4) (hv : n = 2 → v = 1) : OneDirection A := by
  have hs := f.big
  rcases eq_or_lt_of_le f.lo with h|h
  · subst n
    have := hv rfl
    subst v
    apply f.test
    intro E _ _ F G H hk
    exact splitQuad hs (f.rules hk)
  by_cases ha : a = 0
  · subst a
    apply f.test
    intro E _ _ F G H hk
    exact flat h f.hi hd f.nz (f.rules hk)
  have g := f.scale (inv_ne_zero ha)
  rw [inv_mul_cancel₀ ha] at g
  apply g.test
  intro E _ _ F G H hk
  exact linear h g.hi g.nz (g.rules hk)
end Main

theorem upper (b : ℕ) (hb : 2 ≤ b) (he : b ≠ 3) :
    ModalityAtMost ([1,2] ++ block 3 2 ++ block 2 b) 1 := by
  apply intrinsic
  intro A ha
  have hd : lastDegree ([1,2] ++ block 3 2 ++ block 2 b) = b+1+2 := by
    simp [lastDegree,block]
  have hr (i : ℕ) (hi : 4 ≤ i) (hj : i ≤ b+1+2) : layerRank A i = 2 := by
    rw [ha.2.2.2,← List.append_nil ([1,2] ++ _ ++ _)]
    apply Adapt.segment (k := b) _ _ hi
    simp [block];omega
  have h₃ : layerRank A 3 ≤ 3 := by rw [ha.2.2.2];exact le_rfl
  have hn := ha.2.2.1
  have ht := ha.2.1
  rw [hd] at hn ht
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,f⟩ := prepare h ht hn h₃ (by omega : 0 < b+1+2) le_rfl
    (hr _ (by omega) le_rfl) (by omega)
  have hdim : finrank ℂ A.carrier = (b+1+3)+(b+1+2)+2 := by
    rw [ha.finrank_sum];simp [block,List.sum_replicate];omega
  obtain ⟨_,_,_,_,_,_,_,_,_,g,hg⟩ := make f (by omega) (hr _ le_rfl (by omega)) hdim
  exact g.finish (by omega) hg
end Last

theorem upperRowC {H : HF} (h : rowC H = true) : ModalityAtMost H 1 := by
  simp only [rowC,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨m,b,s,hg,rfl⟩ : ∃ m b s, cRange m b s = true ∧
      H = [1,2] ++ block 3 m ++ block 2 b ++ block 1 s := ⟨_,_,_,h⟩
  clear h
  simp only [cRange,or_assoc,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at hg
  rcases hg with ⟨hm,⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,hs⟩,h⟩|⟨⟨rfl,hs⟩,rfl⟩|⟨⟨⟨hb,rfl⟩,rfl⟩,he⟩⟩
  · simpa [block] using plateau3 m hm
  · rcases h with rfl|⟨rfl,hn⟩
    · exact Tail.upperTwo s hs
    exact Tail.upperThree s hs hn
  · exact Tail.Middle2.upper s hs
  simpa [block] using Last.upper b hb he
end Obstruction
end HilbertModality.Binary.Lifting
