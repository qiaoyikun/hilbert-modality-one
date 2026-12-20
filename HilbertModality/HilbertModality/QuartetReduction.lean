import HilbertModality.QuartetMoves
import HilbertModality.QuartetWeights

/-! Reduction by rank of the first and then the second terminal form. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {n : ℕ}
local notation (name := phiQTri) "φ" => algebraMap ℂ A.carrier

/-- A symmetric form on the two transverse directions, retaining all its
other data in the predicate P. -/
theorem tri (P : ℂ → ℂ → ℂ → Prop)
    (fl : ∀ {a b c}, P a b c → P c b a)
    (sh : ∀ {a b c}, P a b c → ∀ t, P (a+2*t*b+t^2*c) (b+t*c) c)
    (ex : ∃ a b c, P a b c) :
    (∃ b, b ≠ 0 ∧ P 0 b 0) ∨ ∃ a, P a 0 0 := by
  have endcase {a b} (hp : P a b 0) : (∃ b, b ≠ 0 ∧ P 0 b 0) ∨ ∃ a, P a 0 0 := by
    by_cases hb : b = 0
    · exact .inr ⟨a,hb ▸ hp⟩
    refine .inl ⟨b,hb,?_⟩
    have h := sh hp (-a/(2*b))
    rw [show a+2*(-a/(2*b))*b+(-a/(2*b))^2*0 = 0 by field_simp;ring,
      mul_zero,add_zero] at h
    exact h
  obtain ⟨a,b,c,hp⟩ := ex
  by_cases hc : c = 0
  · exact endcase (hc ▸ hp)
  have h := sh hp (-b/c)
  rw [div_mul_cancel₀ _ hc,add_neg_cancel] at h
  let d := a+2*(-b/c)*b+(-b/c)^2*c
  change P d 0 c at h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-d/c) (show 0 < 2 by decide)
  have h' := sh h u
  rw [hu,div_mul_cancel₀ _ hc,mul_zero,add_zero,add_neg_cancel] at h'
  exact endcase (fl h')

variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten

theorem Realize.triM (H : Realize A s n a b c l m h d f i j) :
    (∃ b l m h d f i j, b ≠ 0 ∧ Realize A s n 0 b 0 l m h d f i j) ∨
    ∃ a l m h d f i j, Realize A s n a 0 0 l m h d f i j := by
  let P (a b c) := ∃ l m h d f i j, Realize A s n a b c l m h d f i j
  have fl {a b c} (p : P a b c) : P c b a := by
    obtain ⟨_,_,_,_,_,_,_,g⟩ := p
    exact ⟨_,_,_,_,_,_,_,g.swap⟩
  have sh {a b c} (p : P a b c) (t : ℂ) : P (a+2*t*b+t^2*c) (b+t*c) c := by
    obtain ⟨_,_,_,_,_,_,_,g⟩ := p
    exact ⟨_,_,_,_,_,_,_,g.plus t⟩
  rcases tri P fl sh ⟨_,_,_,_,_,_,_,_,_,_,H⟩ with ⟨b,hb,_,_,_,_,_,_,_,g⟩|h
  · exact .inl ⟨_,_,_,_,_,_,_,_,hb,g⟩
  exact .inr h

theorem Realize.triL (H : Realize A s n 0 0 0 l m h d f i j) :
    (∃ m d f i j, m ≠ 0 ∧ Realize A s n 0 0 0 0 m 0 d f i j) ∨
    ∃ l d f i j, Realize A s n 0 0 0 l 0 0 d f i j := by
  let P (l m h) := ∃ d f i j, Realize A s n 0 0 0 l m h d f i j
  have fl {a b c} (p : P a b c) : P c b a := by
    obtain ⟨_,_,_,_,g⟩ := p
    exact ⟨_,_,_,_,g.swap⟩
  have sh {a b c} (p : P a b c) (t : ℂ) : P (a+2*t*b+t^2*c) (b+t*c) c := by
    obtain ⟨_,_,_,_,g⟩ := p
    have ht := g.plus t
    simp only [mul_zero,add_zero] at ht
    exact ⟨_,_,_,_,ht⟩
  rcases tri P fl sh ⟨_,_,_,_,_,_,_,H⟩ with ⟨b,hb,_,_,_,_,g⟩|h
  · exact .inl ⟨_,_,_,_,_,hb,g⟩
  exact .inr h

theorem Realize.reverse (H : Realize A true n a b c l m h d f i j) :
    Realize A true n l m h a b c i j d f := by
  obtain ⟨x,y,z,w,g,h1,h2,h3,⟨r,t,h4,h5⟩,p,q,h6,h7⟩ := H
  refine ⟨y,x,z,w,⟨g.gen.swap,g.cut,?_⟩,?_,?_,?_,⟨t,r,?_,?_⟩,⟨q,p,?_,?_⟩⟩
  · change y*x ∈ maximal A^(n+3)
    rw [mul_comm];exact g.cond
  all_goals simp only [top,if_true,out] at h1 h2 h3 h4 h5 h6 h7 ⊢
  all_goals first | exact h1.trans (add_comm _ _) | exact h2.trans (add_comm _ _) |
    exact h3.trans (add_comm _ _) | exact h4.trans (add_comm _ _) |
    exact h5.trans (add_comm _ _) | exact h6.trans (add_comm _ _) | exact h7.trans (add_comm _ _)

theorem cancel {a b : ℂ} (h : b ≠ 0) : a+(-a/b)*b = 0 := by
  rw [div_mul_cancel₀ _ h,add_neg_cancel]

theorem hyper (H : Realize A s n 0 b 0 l m h d f i j) (hb : b ≠ 0) :
    ∃ i j, Realize A s n 0 b 0 l m h 0 0 i j := by
  have hi := H.shift (-f/b)
  rw [cancel hb,mul_zero,add_zero] at hi
  have hj := (hi.swap.shift (-d/b)).swap
  rw [cancel hb,mul_zero,add_zero] at hj
  exact ⟨_,_,hj⟩

theorem flatHyper (H : Realize A false n 0 b 0 l m h d f i j)
    (hb : b ≠ 0) : Fitted A false n := by
  obtain ⟨i,j,H⟩ := hyper H hb
  have hi := H.push (j/b)
  simp only [Bool.false_eq_true,if_false,mul_zero,sub_zero,div_mul_cancel₀ _ hb,sub_self] at hi
  have hj := (hi.swap.push (i/b)).swap
  simp only [Bool.false_eq_true,if_false,mul_zero,sub_zero,div_mul_cancel₀ _ hb,sub_self] at hj
  have g := hj.tilt (m/b/K n)
  rw [show (n+3:ℂ) = K n by rfl,mul_div_cancel₀ _ (Knz n),div_mul_cancel₀ _ hb] at g
  simp only [sub_self,mul_zero,sub_zero] at g
  exact flatBLH g

theorem splitHyper (H : Realize A true n 0 b 0 l m h d f i j)
    (hb : b ≠ 0) : Fitted A true n := by
  obtain ⟨i,j,H⟩ := hyper H hb
  by_cases hl : l = 0
  · subst l
    by_cases hm : m = 0
    · subst m
      by_cases hh : h = 0
      · subst h;exact splitBJI H
      have g := H.swap.push (-j/h)
      simp only [if_true,cancel hh] at g
      exact splitBLHJM g
    have g := (H.swap.push (-i/m)).swap
    simp only [if_true,cancel hm] at g
    exact splitBLHJM g
  have g := H.push (-i/l)
  simp only [if_true,cancel hl] at g
  exact splitBLHJM g

theorem flatRank (H : Realize A false n a 0 0 l m h d f i j) (ha : a ≠ 0) :
    Fitted A false n := by
  have aux {l m h d f i j} (H : Realize A false n a 0 0 l m h d f i j) :
      ∃ j, Realize A false n a 0 0 0 m h 0 f 0 j := by
    have g := H.shift (-d/a)
    simp only [Bool.false_eq_true,if_false,cancel ha,mul_zero,add_zero] at g
    have g' := g.push ((i+ -d/a*l)/a)
    simp only [Bool.false_eq_true,if_false,mul_zero,sub_zero,div_mul_cancel₀ _ ha,
      sub_self] at g'
    have ht := g'.tilt (l/a/K n)
    rw [show (n+3:ℂ) = K n by rfl,mul_div_cancel₀ _ (Knz n),div_mul_cancel₀ _ ha] at ht
    simp only [sub_self,mul_zero,sub_zero] at ht
    exact ⟨_,ht⟩
  by_cases hh : h = 0
  · subst h
    obtain ⟨j,g⟩ := aux H
    exact flatAMFJ g
  have g := H.plus (-m/h)
  simp only [mul_zero,add_zero,cancel hh] at g
  obtain ⟨j,g'⟩ := aux g
  have ht := (g'.swap.shift (-j/h)).swap
  simp only [Bool.false_eq_true,if_false,cancel hh,mul_zero,add_zero] at ht
  exact flatAHF ht

theorem splitRank (H : Realize A true n a 0 0 l m h d f i j) (ha : a ≠ 0) :
    Fitted A true n := by
  have aux {l m h d f i j} (G : Realize A true n a 0 0 l m h d f i j) :
      Realize A true n a 0 0 l m h 0 f i j := by
    simpa only [if_true,cancel ha,mul_zero,add_zero] using G.shift (-d/a)
  by_cases hh : h = 0
  · subst h
    have G := aux H
    by_cases hl : l = 0
    · subst l
      by_cases hm : m = 0
      · subst m
        by_cases hj : j = 0
        · subst j;exact splitALHIF G
        have ht := H.plus (-i/j)
        simp only [mul_zero,add_zero,cancel hj] at ht
        exact splitALMJF (aux ht)
      have ht := (G.swap.push (-i/m)).swap
      simp only [if_true,cancel hm] at ht
      exact splitALMJF ht
    have ht := G.push (-i/l)
    simp only [if_true,cancel hl] at ht
    exact splitALMJF ht
  have g := H.plus (-m/h)
  simp only [mul_zero,add_zero,cancel hh] at g
  have ht := ((aux g).swap.push (-j/h)).swap
  simp only [if_true,cancel hh] at ht
  exact splitALHIF ht

theorem flatNull (H : Realize A false n 0 0 0 l m h d f i j) : Fitted A false n := by
  rcases H.triL with ⟨m,d,f,i,j,hm,G⟩|⟨l,d,f,i,j,G⟩
  · have hi := G.shift (-j/m)
    simp only [Bool.false_eq_true,if_false,mul_zero,add_zero,cancel hm] at hi
    have hj := (hi.swap.shift (-i/m)).swap
    simp only [Bool.false_eq_true,if_false,mul_zero,add_zero,cancel hm] at hj
    exact flatMDF hj
  by_cases hl : l = 0
  · subst l
    by_cases hi : i = 0
    · subst i;exact flatLDFJ G
    have ht := G.swap.plus (-j/i)
    simp only [mul_zero,add_zero,cancel hi] at ht
    exact flatLDFJ ht
  have ht := G.shift (-i/l)
  simp only [Bool.false_eq_true,if_false,mul_zero,add_zero,cancel hl] at ht
  exact flatLDFJ ht

theorem splitNull (H : Realize A true n 0 0 0 l m h d f i j) : Fitted A true n := by
  rcases H.triL with ⟨m,d,f,i,j,hm,G⟩|⟨l,d,f,i,j,G⟩
  · exact splitHyper G.reverse hm
  by_cases hl : l = 0
  · subst l;exact splitDFJI G
  exact splitRank G.reverse hl

theorem fit (ha : HasHilbert A (H n)) : ∃ s, Fitted A s n := by
  obtain ⟨s,_,_,_,_,_,_,_,_,_,_,h⟩ := start ha
  refine ⟨s,?_⟩
  rcases h.triM with ⟨b,l,m,h,d,f,i,j,hb,G⟩|⟨a,l,m,h,d,f,i,j,G⟩
  · cases s
    · exact flatHyper G hb
    exact splitHyper G hb
  by_cases ha : a = 0
  · subst a
    cases s
    · exact flatNull G
    exact splitNull G
  cases s
  · exact flatRank G ha
  exact splitRank G ha
end HilbertModality.Quartet
