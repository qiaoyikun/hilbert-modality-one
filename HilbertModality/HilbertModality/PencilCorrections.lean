import HilbertModality.CubicSyzygy
import HilbertModality.JetQuartic

/-! Reduction of the cubic corrections in both positions of the common factor. -/
noncomputable section
namespace HilbertModality.Ternary.Pencil
open Module Infinitesimal
variable {A : LocalModel} {x y z w : A.carrier} {s : ℕ} {a b c d l : ℂ}
local notation (name := phiUGCubes) "φ" => algebraMap ℂ A.carrier

theorem vanish (hn : maximal A^4 = ⊥) (hx : x ∈ maximal A) (hy : y ∈ maximal A^3) :
    x*y = 0 := by
  have hh : x*y ∈ maximal A^4 := by
    rw [pow_succ' _ 3]
    exact Ideal.mul_mem_mul hx hy
  rwa [hn,Ideal.mem_bot] at hh

theorem last (hn : maximal A^4 = ⊥) (hz : z ∈ maximal A)
    (h : Gen A x y w) (hx : x*z ∈ maximal A^3) (hy : y*z ∈ maximal A^3)
    (p) (hp : p ∈ maximal A^2) : ∃ l : ℂ, z*p = φ l*(z*w^2) := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on (C := fun t ↦ ∃ l : ℂ, z*t = φ l*(z*w^2)) hp ?_ ?_
  · intro u hu v hv
    obtain ⟨a,b,c,he⟩ := h.write _ hu
    obtain ⟨i,j,k,hf⟩ := h.write _ hv
    obtain ⟨l,hl⟩ := A.sub_scalar_mem (c*k)
    have hh : z*w^2 ∈ maximal A^3 := by
      rw [pow_succ' _ 2]
      exact Ideal.mul_mem_mul hz (Ideal.pow_mem_pow h.right 2)
    refine ⟨l,?_⟩
    linear_combination a*vanish hn hv hx + b*vanish hn hv hy + c*i*vanish hn h.right hx +
      c*j*vanish hn h.right hy - z*v*he - c*z*w*hf + vanish hn hl hh
  intro u v hu hv
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a+b,by rw [map_add,add_mul,mul_add,ha,hb]⟩

def cubic {R : Type} [CommRing R] (ψ : ℂ →+* R) (a b c d : ℂ) (x y : R) :=
  ψ a*x^3 + ψ b*x^2*y + ψ c*x*y^2 + ψ d*y^3

theorem cube (hn : maximal A^4 = ⊥) (h : Gen A x y z) (hz : x*z ∈ maximal A^3)
    (hw : (w = z ∧ y*z ∈ maximal A^3) ∨ (w = y ∧ z*z ∈ maximal A^3))
    (p) (hp : p ∈ maximal A^3) :
    ∃ a b c d l : ℂ, p = cubic φ a b c d x y + φ l*(z*w^2) := by
  obtain ⟨q,hq,a,b,c,d,rfl⟩ := Defect.expand hn h.flip.swap hp
  obtain ⟨l,hl⟩ : ∃ l : ℂ, z*q = φ l*(z*w^2) := by
    rcases hw with ⟨rfl,hu⟩|⟨rfl,hu⟩
    · exact last hn h.right h hz hu _ hq
    exact last hn h.right h.flip hz hu _ hq
  exact ⟨a,b,c,d,l,by rw [hl,add_comm];rfl⟩

theorem swap_prod (hn : maximal A^4 = ⊥) {r s t : A.carrier}
    (hx : x ∈ maximal A) (hy : y ∈ maximal A) (hz : z ∈ maximal A)
    (hr : r ∈ maximal A^2) (hs : s ∈ maximal A^2) (ht : t ∈ maximal A^2) :
    (x+r)*(y+s)*(z+t) = x*y*z := by
  have hm (u v : A.carrier) (hu : u ∈ maximal A) (hv : v ∈ maximal A^2) :
      u+v ∈ maximal A := Submodule.add_mem _ hu (Ideal.pow_le_self (by decide : 2 ≠ 0) hv)
  have hh (u v : A.carrier) (hu : u ∈ maximal A) (hv : v ∈ maximal A) :
      u*v ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul hu hv
  linear_combination Defect.vanish hn hr (hh _ _ (hm _ _ hy hs) (hm _ _ hz ht)) +
    Defect.vanish hn hs (hh _ _ hx (hm _ _ hz ht)) + Defect.vanish hn ht (hh _ _ hx hy)

theorem same (hn : maximal A^4 = ⊥) {r s : A.carrier}
    (hx : x ∈ maximal A) (hy : y ∈ maximal A)
    (hr : r ∈ maximal A^2) (hs : s ∈ maximal A^2) (a b c d : ℂ) :
    cubic φ a b c d (x+r) (y+s) = cubic φ a b c d x y := by
  unfold cubic
  linear_combination φ a*swap_prod hn hx hx hx hr hr hr +
    φ b*swap_prod hn hx hx hy hr hr hs + φ c*swap_prod hn hx hy hy hr hs hs +
    φ d*swap_prod hn hy hy hy hs hs hs

def adjust (a b c : ℂ) (x y : A.carrier) := -(φ a*x^2 + φ b*x*y + φ c*y^2)

theorem adjust_mem (h : Gen A x y z) (a b c : ℂ) : adjust (A := A) a b c x y ∈ maximal A^2 := by
  have hh : x*y ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul h.left h.mid
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.left 2))
    (by rw [mul_assoc];exact Ideal.mul_mem_left _ _ hh))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid 2)))

def Outside (A : LocalModel) :=
  ∃ x y z, Gen A x y z ∧ x*z = 0 ∧ y*z ∈ maximal A ^ 3

theorem clear (hn : maximal A^4 = ⊥) (h : Gen A x y z)
    (hy : y*z ∈ maximal A^3) {t : ℂ}
    (hx : (x+φ t*y)*z = cubic φ a b c d x y + φ l*(z*z^2))
    (hd : d-t*c+t^2*b-t^3*a = 0) : Outside A := by
  let p := -(φ l*z^2)
  let q := adjust (A := A) a (b-t*a) (c-t*(b-t*a)) x y
  have hp : p ∈ maximal A^2 := Submodule.neg_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.right 2))
  have hq : q ∈ maximal A^2 := adjust_mem h _ _ _
  have g := Defect.perturb hn (h.add (φ t)) hp
  refine ⟨_,_,_,(Defect.perturb hn g.flip.swap hq).swap.flip,?_,?_⟩
  · have hh := congrArg φ hd
    have hv := Defect.vanish hn hp hq
    unfold p q adjust at hv ⊢
    unfold cubic at hx
    simp only [map_add,map_mul,map_sub,map_pow,map_zero] at hv hh ⊢
    linear_combination hx+hv+y^3*hh
  rw [mul_add]
  exact Submodule.add_mem _ hy (by rw [pow_succ' _ 2];exact Ideal.mul_mem_mul h.mid hq)

theorem exterior (hn : maximal A^4 = ⊥) (h : Gen A x y z)
    (hx : x*z ∈ maximal A^3) (hy : y*z ∈ maximal A^3) : Outside A := by
  obtain ⟨a,b,c,d,l,hu⟩ := cube hn h hx (.inl ⟨rfl,hy⟩) _ hx
  obtain ⟨f,i,j,k,m,hv⟩ := cube hn h hx (.inl ⟨rfl,hy⟩) _ hy
  by_cases hf : f = 0
  · subst f
    refine clear (a := k) (b := j) (c := i) (d := 0) (l := m) hn h.swap hx (t := 0)
      ?_ (by ring)
    unfold cubic at hv ⊢
    simp only [map_zero] at hv ⊢
    linear_combination hv
  obtain ⟨t,ht⟩ := Hypersurface.root4 d (k-c) (b-j) (i-a) (-f) (neg_ne_zero.mpr hf)
  refine clear (a := a+t*f) (b := b+t*i) (c := c+t*j) (d := d+t*k) (l := l+t*m) hn h hy
    (t := t) ?_ (by linear_combination ht)
  unfold cubic at hu hv ⊢
  simp only [map_add,map_mul]
  linear_combination hu+φ t*hv

def Outer (A : LocalModel) (a b c d : ℂ) :=
  ∃ x y z, Gen A x y z ∧ x*z = 0 ∧ y*z = cubic (algebraMap ℂ A.carrier) a b c d x y

def Inner (A : LocalModel) (a b c d l g : ℂ) :=
  ∃ x y z, Gen A x y z ∧ x*z = algebraMap ℂ A.carrier g*y^3 ∧
    z*z = cubic (algebraMap ℂ A.carrier) a b c d x y + algebraMap ℂ A.carrier l*(z*y^2)

theorem outer (hn : maximal A^4 = ⊥) (h : Outside A) : ∃ a b c d, Outer A a b c d := by
  obtain ⟨x,y,z,h,hx,hy⟩ := h
  obtain ⟨a,b,c,d,l,hv⟩ := cube hn h (by rw [hx];exact Submodule.zero_mem _)
    (.inl ⟨rfl,hy⟩) _ hy
  have hu : -(φ l*z^2) ∈ maximal A^2 :=
    Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.right 2))
  refine ⟨a,b,c,d,_,_,_,(Defect.perturb hn h.swap hu).swap,hx,?_⟩
  have he := same hn h.left h.mid (Submodule.zero_mem _) hu a b c d
  rw [add_zero] at he
  rw [he]
  linear_combination hv

theorem inner (hn : maximal A^4 = ⊥) (h : Gen A x y z) (hx : x*z ∈ maximal A^3)
    (hz : z*z ∈ maximal A^3) : ∃ a b c d l g, Inner A a b c d l g := by
  obtain ⟨a,b,c,g,l,hu⟩ := cube hn h hx (.inr ⟨rfl,hz⟩) _ hx
  let p := -(φ l*y^2)
  let q := adjust (A := A) a b c x y
  have hp : p ∈ maximal A^2 :=
    Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid 2))
  have hq : q ∈ maximal A^2 := adjust_mem h _ _ _
  have hs := (Defect.perturb hn (Defect.perturb hn h hp).flip.swap hq).swap.flip
  have hh : (x+p)*(z+q) = φ g*y^3 := by
    have hv := Defect.vanish hn hp hq
    unfold p q adjust at hv ⊢
    unfold cubic at hu
    linear_combination hu+hv
  have hw : (z+q)*(z+q) ∈ maximal A^3 := by
    rw [add_mul,mul_add,mul_add,Defect.vanish hn hq hq,add_zero,mul_comm q z]
    have hv : z*q ∈ maximal A^3 := by rw [pow_succ' _ 2];exact Ideal.mul_mem_mul h.right hq
    exact Submodule.add_mem _ (Submodule.add_mem _ hz hv) hv
  have ht : (x+p)*(z+q) ∈ maximal A^3 := by
    rw [hh];exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.mid 3)
  obtain ⟨r,s,t,u,i,hv⟩ := cube hn hs ht (.inr ⟨rfl,hw⟩) _ hw
  exact ⟨r,s,t,u,i,g,_,_,_,hs,hh,hv⟩
end HilbertModality.Ternary.Pencil
