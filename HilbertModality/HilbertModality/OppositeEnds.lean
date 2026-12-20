import HilbertModality.LiftingDerivations

/-! Scale the opposite endpoint products and retain the order of the binary correction. -/
noncomputable section
namespace HilbertModality.Narrow.Drop
open Module Ternary Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {e b t n s r m : ℕ}
local notation (name := phiUEEnds) "φ" => algebraMap ℂ A.carrier

theorem scale (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hh : Cross A x y z b e) {u v : A.carrier} (hu : IsUnit u) (hv : IsUnit v) :
    Cross A (u*x) (v*y) z b e := by
  have sy (p) (hp : p ∈ maximal A) : p*(y*z) = 0 := by
    rw [← mul_assoc]
    exact silent d hz (by rw [pow_two];exact Ideal.mul_mem_mul hp h.mid)
  have sz (p) (hp : p ∈ maximal A) : p*z^2 = 0 := by
    rw [pow_two,← mul_assoc]
    exact silent d hz (by rw [pow_two];exact Ideal.mul_mem_mul hp h.right)
  have he : (u*x)^b*(v*y) = u^b*v*(x^b*y) := by rw [mul_pow];ring
  obtain ⟨c,q,⟨hc,hq⟩|⟨hc,hq⟩⟩ := hh
  · obtain ⟨a,ha⟩ := scalePoint (a := v) rfl sy ((hu.pow b).mul hv) he hc
    obtain ⟨l,hl⟩ := scalePoint (one_mul _).symm sz (hu.pow e) (mul_pow u x e) hq
    exact ⟨a,l,.inl ⟨by rwa [mul_assoc],hl⟩⟩
  obtain ⟨a,ha⟩ := scalePoint (a := v) rfl sy (hu.pow e) (mul_pow u x e) hc
  obtain ⟨l,hl⟩ := scalePoint (one_mul _).symm sz ((hu.pow b).mul hv) he hq
  exact ⟨a,l,.inr ⟨by rwa [mul_assoc],hl⟩⟩

def End {R : Type} [CommRing R] (l : Bool) (x y : R) (b e : ℕ) : R := if l then x^b*y else x^e

theorem scaleZ (h : Gen A x y z) (hz : x*z = 0) (hh : Cross A x y z b e) :
    ∃ (Z : A.carrier) (l : Bool) (c q : ℂ), Gen A x y Z ∧ x*Z = 0 ∧ (c = 0 ∨ c = 1) ∧
      y*Z = φ c*End l x y b e ∧ Z^2 = φ q*End (!l) x y b e := by
  obtain ⟨c,q,l,hc,hq⟩ : ∃ (c q : ℂ) (l : Bool), y*z = φ c*End l x y b e ∧
      z^2 = φ q*End (!l) x y b e := by
    obtain ⟨c,q,h|h⟩ := hh
    · exact ⟨c,q,true,h⟩
    exact ⟨c,q,false,h⟩
  obtain ⟨u,hu,he⟩ := scale_bit c (show 0 < 1 by decide)
  rw [pow_one] at he
  refine ⟨φ u*z,l,u*c,u^2*q,((h.flip.swap.scale ((isUnit_iff_ne_zero.mpr hu).map φ)).swap).flip,
    by rw [mul_left_comm,hz,mul_zero],he,?_,?_⟩
  · rw [mul_left_comm,hc,map_mul,mul_assoc]
  rw [mul_pow,hq,map_mul,map_pow,mul_assoc]

structure Form (A : LocalModel) (x y z : A.carrier) (b t r m : ℕ)
    (l : Bool) (c p q : ℂ) : Prop where
  gen : Gen A x y z
  nil : maximal A^(b+t+1) = ⊥
  dim : finrank ℂ A.carrier = b+t+1+(b+1)+1
  top : x^(b+t) ≠ 0
  kill : x*z = 0
  cut : x^(b+1)*y = 0
  lo : 1 ≤ r
  pos : 1 ≤ m
  later : p = 0 ∨ 2*r < m
  sq : y^2 = x^r*y + x^m + algebraMap ℂ A.carrier p*x^(2*r)
  bit : c = 0 ∨ c = 1
  yz : y*z = algebraMap ℂ A.carrier c*End l x y b (b+t)
  zz : z^2 = algebraMap ℂ A.carrier q*End (!l) x y b (b+t)

theorem normalized (h : Gen A x y z) (d : Binary.Direction A x) (hz : x*z = 0)
    (hn : maximal A^(b+t+1) = ⊥) (hy : x^(b+1)*y = 0) (hh : Cross A x y z b (b+t))
    (hen : x^(b+t) ≠ 0) (hd : finrank ℂ A.carrier = b+t+1+(b+1)+1) :
    ∃ X Y Z r m l c p q, Form A X Y Z b t r m l c p q := by
  have hx : x^(b+t+1) = 0 := by
    have hp := Ideal.pow_mem_pow h.left (b+t+1)
    rw [hn] at hp
    exact hp
  obtain ⟨r,j,u,v,hu,hv,hu',hv',hr,hj,he⟩ := seriesSquare h d hz hx
  have haux (m : ℕ) (p : ℂ) (hm : 1 ≤ m) (hnm : m ≠ 2*r) (hp : p = 0 ∨ 2*r < m)
      {w} (hw : IsUnit w) (hq : y^2 = x^r*u*y + x^m*w + p • (x^(2*r)*u^2)) :
      ∃ X Y Z r m l c p q, Form A X Y Z b t r m l c p q := by
    obtain ⟨a,u,ha,ht,hq'⟩ := adjust hn hu hw p hq hnm
    have hg := ((h.scale ha).swap.scale ht).swap
    have hu : a*x*z = 0 := by rw [mul_assoc,hz,mul_zero]
    obtain ⟨Z,l,c,q,hg,hz,hc,h1,h2⟩ := scaleZ hg hu (scale h d hz hh ha ht)
    refine ⟨a*x,u*y,Z,r,m,l,c,p,q,hg,hn,hd,?_,hz,?_,hr,hm,hp,?_,hc,h1,h2⟩
    · rw [mul_pow]
      exact fun hh ↦ hen ((ha.pow _).mul_right_eq_zero.mp hh)
    · rw [mul_pow,mul_mul_mul_comm,hy,mul_zero]
    rw [hq',Algebra.smul_def]
  by_cases heq : j = 2*r
  · obtain ⟨c,i,w,hi,hw,hw'⟩ := Binary.split_ratio h.left hx hu hu' hv'
    have hq : y^2 = x^r*u*y + x^(j+i)*w + c • (x^(2*r)*u^2) := by
      rw [he,hw',pow_add,heq,Algebra.smul_def]
      ring
    exact haux (j+i) c (by omega) (by omega) (.inr (by omega)) hw hq
  exact haux j 0 (by omega) heq (.inl rfl) hv (by simpa using he)

theorem obtain_form (ha : HasHilbert A (H n s)) (hs : 1 ≤ s) :
    ∃ X Y Z r m l c p q, Form A X Y Z (n+1) (s+1) r m l c p q := by
  obtain ⟨x,y,z,h,d,hz,hy,hx,hh⟩ := start ha hs
  have hn := ha.2.2.1
  rw [degree,show n+2+s=n+1+(s+1) by omega] at hn
  rw [show n+2+s=n+1+(s+1) by omega] at hx hh
  refine normalized h d hz hn hy hh hx ?_
  rw [size_of_hilbert ha]
  simp [H,block,List.sum_replicate]
  omega

theorem bound {R : Type} [CommRing R] (ψ : ℂ →+* R) {X Y Z : R}
    {l : Bool} {c p q : ℂ} (hx : X^(e+1) = 0) (hy : X^(b+1)*Y = 0) (hz : X*Z = 0)
    (hs : Y^2 = X^r*Y + X^m + ψ p*X^(2*r))
    (hu : Y*Z = ψ c*End l X Y b e) (hv : Z^2 = ψ q*End (!l) X Y b e) :
    BoundSize ψ {X,Y,Z} (e+1+(b+1)+1) := by
  letI := ψ.toAlgebra
  let f : (Fin (e+1) ⊕ Fin (b+1)) ⊕ Unit → R :=
    Sum.elim (Sum.elim (fun i ↦ X^i.val) (fun i ↦ X^i.val * Y)) (fun _ ↦ Z)
  let V := Submodule.span ℂ (Set.range f)
  have pure (i : ℕ) : X^i ∈ V := by
    by_cases hi : i < e+1
    · exact Submodule.subset_span ⟨.inl (.inl ⟨i,hi⟩),rfl⟩
    rw [pow_eq_zero_of_le (not_lt.mp hi) hx]
    exact V.zero_mem
  have mix (i : ℕ) : X^i*Y ∈ V := by
    by_cases hi : i < b+1
    · exact Submodule.subset_span ⟨.inl (.inr ⟨i,hi⟩),rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hi)
    rw [pow_add,mul_assoc,hy,mul_zero]
    exact V.zero_mem
  have endm (c : ℂ) (l : Bool) : ψ c * End l X Y b e ∈ V := by
    have h : End l X Y b e ∈ V := by cases l;exact pure _;exact mix _
    exact V.smul_mem c h
  have aux (i : ℕ) : Z * X^i ∈ V := by
    cases i with
    | zero => rw [pow_zero,mul_one];exact Submodule.subset_span ⟨.inr (),rfl⟩
    | succ i =>
      rw [pow_succ',← mul_assoc,mul_comm Z,hz,zero_mul]
      exact V.zero_mem
  apply size f (by simp) (by simpa using pure 0)
  rintro w (hw|hw|hw) ((i|i)|_) <;> subst w <;>
    simp only [f,Sum.elim_inl,Sum.elim_inr]
  · rw [← pow_succ'];exact pure _
  · rw [← mul_assoc,← pow_succ'];exact mix _
  · rw [hz];exact V.zero_mem
  · rw [mul_comm];exact mix _
  · rw [mul_left_comm,← sq,hs,mul_add,mul_add,← mul_assoc,← pow_add,← pow_add,
      mul_left_comm _ (ψ p),← pow_add]
    exact V.add_mem (V.add_mem (mix _) (pure _)) (V.smul_mem p (pure _))
  · rw [hu];exact endm _ _
  · exact aux _
  · cases i using Fin.cases with
    | zero => rw [Fin.val_zero,pow_zero,one_mul,mul_comm,hu];exact endm _ _
    | succ i =>
      rw [← mul_assoc,Fin.val_succ,pow_succ',← mul_assoc Z,mul_comm Z,hz,zero_mul,zero_mul]
      exact V.zero_mem
  rw [← sq,hv];exact endm _ _
end HilbertModality.Narrow.Drop
