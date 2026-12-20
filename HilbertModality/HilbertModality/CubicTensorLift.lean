import HilbertModality.CubicLines
import HilbertModality.TruncationRanks

/-! Symmetric trilinear tensors representing homogeneous cubics. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module

section
variable {n : ℕ}

def word (i j k : Fin n) : Tensor n :=
  (LinearMap.proj i).smulRight ((LinearMap.proj j).smulRight (LinearMap.proj k))

theorem word_apply (i j k : Fin n) (x y z) :
    word i j k x y z = x i * (y j * z k) := by
  simp [word,LinearMap.smul_apply]

def mon (i j k : Fin n) (a : ℂ) : Sym n where
  T := (a/6) • (word i j k + word i k j + word j i k +
    word j k i + word k i j + word k j i)
  first := by
    intros
    simp only [LinearMap.smul_apply,LinearMap.add_apply,word_apply,smul_eq_mul]
    ring
  last := by
    intros
    simp only [LinearMap.smul_apply,LinearMap.add_apply,word_apply,smul_eq_mul]
    ring

theorem mon_apply (i j k : Fin n) (a : ℂ) (x : Vec n) :
    (mon i j k a).T x x x = a * (x i * x j * x k) := by
  simp only [mon,LinearMap.smul_apply,LinearMap.add_apply,word_apply,smul_eq_mul]
  ring

end

open MvPolynomial
variable {n : ℕ}

def product (i j k : Fin n) : Poly n :=
  MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k

theorem triple {d : Fin n →₀ ℕ} (hd : d.degree = 3) (a : ℂ) :
    ∃ i j k, monomial d a = C a * product i j k := by
  have hc : d.toMultiset.card = 3 := by rw [Finsupp.card_toMultiset]; exact hd
  obtain ⟨i,j,k,h⟩ := Multiset.card_eq_three.mp hc
  have he : d = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
    ext l
    rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset
      (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1), h]
    simp [Finsupp.toMultiset_add,Multiset.singleton_add,add_assoc]
    rw [Multiset.cons_swap]
  refine ⟨i,j,k,?_⟩
  rw [product, ← monomial_zero', ← pow_one (MvPolynomial.X i), ← pow_one (MvPolynomial.X j),
    ← pow_one (MvPolynomial.X k), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul, monomial_mul, monomial_mul, zero_add,one_mul,one_mul,mul_one,← he]

theorem lift {p : Poly n} (hp : p ∈ homogeneousSubmodule (Fin n) ℂ 3) :
    ∃ S : Sym n, ∀ x, MvPolynomial.eval x p = S.T x x x := by
  have hh := (mem_homogeneousSubmodule 3 p).mp hp
  rw [p.as_sum]
  apply Finset.sum_induction _ (fun q : Poly n ↦
    ∃ S : Sym n, ∀ x, MvPolynomial.eval x q = S.T x x x)
  · rintro p q ⟨P,hp⟩ ⟨Q,hq⟩
    refine ⟨⟨P.T + Q.T,?_,?_⟩,fun x ↦ ?_⟩
    · intros; simp only [LinearMap.add_apply]; rw [P.first,Q.first]
    · intros; simp only [LinearMap.add_apply]; rw [P.last,Q.last]
    rw [map_add,hp,hq]
    rfl
  · exact ⟨⟨0,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩,fun _ ↦ map_zero _⟩
  · intro d hd
    have hc : d.degree = 3 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hh (mem_support_iff.mp hd)
    obtain ⟨i,j,k,he⟩ := triple hc (MvPolynomial.coeff d p)
    refine ⟨mon i j k (MvPolynomial.coeff d p),fun x ↦ ?_⟩
    rw [mon_apply,he]
    simp [product]
end HilbertModality.PlaneCubic
