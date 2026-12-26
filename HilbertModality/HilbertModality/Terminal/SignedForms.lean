import HilbertModality.BinaryPowersChoice
import HilbertModality.Terminal.Quartic

section SignedQuartic

/-!
# The signed quartic of a binary cubic pencil

If the four cubic products have columns v₀ to v₃, the quartic has
binomial coefficients p₀₁, p₀₂/2, (p₀₃ + 3p₁₂)/6, p₁₃/2, p₂₃,
where pᵢⱼ is the corresponding minor. The additional coordinate
(p₀₃ - 3p₁₂)/6 retains the sign lost by projectivizing the quartic.
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

abbrev H : HF := [1,2,3,2]

@[ext] structure Point where
  form : Q
  sign : ℂ

def Point.valid (p : Point) := p.form ≠ 0 ∧ p.form.I = 3*p.sign^2

def Point.change (p : Point) (a b c d l : ℂ) : Point :=
  ⟨(p.form.change a b c d).times l,(a*d-b*c)^2*p.sign*l⟩

def Point.swap (p : Point) : Point := ⟨p.form.swap,p.sign⟩
def Point.shear (p : Point) (s : ℂ) : Point := ⟨p.form.shear s,p.sign⟩
def Point.unit (p : Point) : Point :=
  ⟨⟨1,p.form.b,p.form.a*p.form.c,p.form.a^2*p.form.d,p.form.a^3*p.form.e⟩,p.form.a*p.sign⟩

theorem Point.change_I (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).form.I = ((a*d-b*c)^2*l)^2*p.form.I := by
  rw [change,Q.I_times,Q.I_change]
  ring

theorem Point.change_J (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).form.J = ((a*d-b*c)^2*l)^3*p.form.J := by
  rw [change,Q.J_times,Q.J_change]
  ring

theorem Point.change_sign (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).sign = ((a*d-b*c)^2*l)*p.sign := by
  simp only [change]
  ring

theorem Point.swap_eq (p : Point) : p.change 0 1 1 0 1 = p.swap := by
  ext <;> simp [change,swap,Q.swap,Q.change,Q.times]

theorem Point.shear_eq (p : Point) (s : ℂ) : p.change 1 s 0 1 1 = p.shear s := by
  ext <;> simp [change,shear,Q.shear,Q.change,Q.times]

theorem Point.unit_eq (p : Point) (ha : p.form.a ≠ 0) :
    p.change 1 0 0 p.form.a p.form.a⁻¹ = p.unit := by
  ext <;> simp [change,unit,Q.change,Q.times] <;> field_simp <;> ring

end TerminalGeometry.BinaryPencil

end

end SignedQuartic

section CubicMinors

/-!
# Recovering the six Plücker coordinates
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

@[ext] structure Four where
  x : ℂ
  y : ℂ
  z : ℂ
  w : ℂ

def bracket (x y u v : ℂ) := x*v-y*u

def tag (v w : Four) : Point :=
  ⟨⟨bracket v.x v.y w.x w.y,
    bracket v.x v.z w.x w.z / 2,
    (bracket v.x v.w w.x w.w + 3*bracket v.y v.z w.y w.z) / 6,
    bracket v.y v.w w.y w.w / 2,bracket v.z v.w w.z w.w⟩,
    (bracket v.x v.w w.x w.w - 3*bracket v.y v.z w.y w.z) / 6⟩

theorem plucker (v w : Four) : (tag v w).form.I = 3*(tag v w).sign^2 := by
  simp only [tag,bracket,Q.I]
  ring

theorem tag02 (v w : Four) : bracket v.x v.z w.x w.z = 2*(tag v w).form.b := by
  simp only [tag]
  ring

theorem tag03 (v w : Four) :
    bracket v.x v.w w.x w.w = 3*((tag v w).form.c+(tag v w).sign) := by
  simp only [tag]
  ring

theorem tag12 (v w : Four) :
    bracket v.y v.z w.y w.z = (tag v w).form.c-(tag v w).sign := by
  simp only [tag]
  ring

theorem tag13 (v w : Four) : bracket v.y v.w w.y w.w = 2*(tag v w).form.d := by
  simp only [tag]
  ring

def Four.change (v : Four) (a b c d : ℂ) : Four :=
  ⟨a^3*v.x+3*a^2*b*v.y+3*a*b^2*v.z+b^3*v.w,
    a^2*c*v.x+(a^2*d+2*a*b*c)*v.y+(2*a*b*d+b^2*c)*v.z+b^2*d*v.w,
    a*c^2*v.x+(2*a*c*d+b*c^2)*v.y+(a*d^2+2*b*c*d)*v.z+b*d^2*v.w,
    c^3*v.x+3*c^2*d*v.y+3*c*d^2*v.z+d^3*v.w⟩

set_option maxHeartbeats 2400000 in
theorem tag_change (v w : Four) (a b c d : ℂ) :
    tag (v.change a b c d) (w.change a b c d) = (tag v w).change a b c d (a*d-b*c) := by
  ext <;> simp only [tag,bracket,Four.change,Point.change,Q.change,Q.times] <;> ring

end TerminalGeometry.BinaryPencil

end

end CubicMinors

section CubicFrame

/-!
# Two coordinates on the socle layer
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

structure Frame (A : LocalModel) (f g : Dual ℂ A.carrier) : Prop where
  separate : ∀ {x y : A.carrier}, x ∈ maximal A ^ 3 → y ∈ maximal A ^ 3 →
    f x = f y → g x = g y → x = y
  onto : ∀ a b : ℂ, ∃ x ∈ maximal A ^ 3, f x = a ∧ g x = b

theorem frame_of_onto (ha : HasHilbert A H) (h :
    ∀ a b : ℂ, ∃ x ∈ maximal A ^ 3, f x = a ∧ g x = b) : Frame A f g := by
  let F := (f.prod g).comp (powerSpace A 3).subtype
  have hs : Function.Surjective F := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx,hf,hg⟩ := h a b
    exact ⟨⟨x,hx⟩,Prod.ext hf hg⟩
  have hd : finrank ℂ (powerSpace A 3) = finrank ℂ (ℂ × ℂ) := by
    rw [ha.power_rank]
    simp [H]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact ⟨fun {x y} hx hy hf hg ↦ congrArg Subtype.val
    (hi (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Prod.ext hf hg)),h⟩

theorem exists_frame (ha : HasHilbert A H) : ∃ f g, Frame A f g := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (M := powerSpace A 3) (M' := ℂ × ℂ)
    (by rw [ha.power_rank]; simp [H])
  obtain ⟨F,hF⟩ := LinearMap.exists_extend e.toLinearMap
  refine ⟨(LinearMap.fst ℂ ℂ ℂ).comp F,(LinearMap.snd ℂ ℂ ℂ).comp F,frame_of_onto ha ?_⟩
  intro a b
  obtain ⟨v,hv⟩ := e.surjective (a,b)
  have he : F v.val = (a,b) := (LinearMap.congr_fun hF v).trans hv
  exact ⟨v.val,v.property,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem Frame.scale (h : Frame A f g) (hl : l ≠ 0) : Frame A (l • f) g := by
  constructor
  · intro x y hx hy hf hg
    exact h.separate hx hy (mul_left_cancel₀ hl hf) hg
  intro a b
  obtain ⟨x,hx,hf,hg⟩ := h.onto (l⁻¹*a) b
  exact ⟨x,hx,by change l*f x = a; rw [hf,mul_inv_cancel_left₀ hl],hg⟩

theorem Frame.expand (h : Frame A f g) (r : Dual ℂ A.carrier) :
    ∃ a b : ℂ, ∀ x ∈ maximal A ^ 3, r x = a*f x + b*g x := by
  obtain ⟨u,hu,hfu,hgu⟩ := h.onto 1 0
  obtain ⟨v,hv,hfv,hgv⟩ := h.onto 0 1
  refine ⟨r u,r v,fun x hx ↦ ?_⟩
  have he : f x • u + g x • v = x := h.separate
    ((powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ hu) ((powerSpace A 3).smul_mem _ hv))
    hx (by simp [hfu,hfv]) (by simp [hgu,hgv])
  calc
    r x = r (f x • u + g x • v) := congrArg r he.symm
    _ = _ := by simp [mul_comm]

theorem cubic_ext (ha : HasHilbert A H) (h : Gen A x y)
    (r : Dual ℂ A.carrier) (h₀ : r (x^3) = 0) (h₁ : r (x^2*y) = 0)
    (h₂ : r (x*y^2) = 0) (h₃ : r (y^3) = 0) :
    ∀ z ∈ maximal A ^ 3, r z = 0 := by
  let J : Ideal A.carrier := {
    carrier := { z | z ∈ maximal A ^ 3 ∧ r z = 0 }
    zero_mem' := ⟨Ideal.zero_mem _,map_zero r⟩
    add_mem' := fun {u v} hu hv ↦ ⟨Ideal.add_mem _ hu.1 hv.1,by rw [map_add,hu.2,hv.2,add_zero]⟩
    smul_mem' := by
      intro t z hz
      refine ⟨Ideal.mul_mem_left _ t hz.1,?_⟩
      obtain ⟨a,ht⟩ := A.sub_scalar_mem t
      have he : z*(t-algebraMap ℂ A.carrier a) ∈ maximal A ^ 4 := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hz.1 ht
      rw [show maximal A ^ 4 = ⊥ from ha.2.2.1,Ideal.mem_bot] at he
      have ht' : t • z = a • z := by
        rw [smul_eq_mul,Algebra.smul_def]
        linear_combination he
      rw [ht',map_smul,hz.2,smul_zero] }
  have hj : maximal A ^ 3 ≤ J := by
    apply Lifting.powers h
    intro i j hij
    refine ⟨?_,?_⟩
    · rw [← hij,pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left i) (Ideal.pow_mem_pow h.right j)
    have hj : j ≤ 3 := by omega
    interval_cases j <;> have hi : i = _ := (Nat.eq_sub_of_add_eq hij) <;>
      norm_num at hi <;> subst i <;> simp [h₀,h₁,h₂,h₃]
  exact fun z hz ↦ (hj hz).2

end TerminalGeometry.BinaryPencil

end

end CubicFrame

section CubicRead

/-!
# The signed quartic of every local algebra with Hilbert function (1,2,3,2)
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

def read (f : Dual ℂ A.carrier) (x y : A.carrier) : Four :=
  ⟨f (x^3),f (x^2*y),f (x*y^2),f (y^3)⟩

def Has (A : LocalModel) (p : Point) : Prop :=
  ∃ x y f g, Gen A x y ∧ Frame A f g ∧ tag (read (A := A) f x y) (read (A := A) g x y) = p

theorem Frame.detect (ha : HasHilbert A H) (h : Gen A x y) (hf : Frame A f g)
    (h₀ : bracket (f z) (f (x^3)) (g z) (g (x^3)) = 0)
    (h₁ : bracket (f z) (f (x^2*y)) (g z) (g (x^2*y)) = 0)
    (h₂ : bracket (f z) (f (x*y^2)) (g z) (g (x*y^2)) = 0)
    (h₃ : bracket (f z) (f (y^3)) (g z) (g (y^3)) = 0) : g z = 0 := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := hf.onto 1 0
  have hr := cubic_ext ha h (f z • g - g z • f) (by simpa [bracket,mul_comm] using h₀)
    (by simpa [bracket,mul_comm] using h₁) (by simpa [bracket,mul_comm] using h₂)
    (by simpa [bracket,mul_comm] using h₃) u hu
  simpa [hu₁,hu₂] using hr

theorem Has.valid (ha : HasHilbert A H) (h : Has A p) : p.valid := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  let u := read (A := A) f x y
  let v := read (A := A) g x y
  refine ⟨?_,plucker _ _⟩
  change (tag u v).form ≠ 0
  intro he
  have hi := plucker u v
  rw [he] at hi
  have hz : (tag u v).sign = 0 := by
    have hh : (0 : Q).I = 0 := by simp [Q.I,show (0 : Q) = ⟨0,0,0,0,0⟩ from rfl]
    rw [hh,eq_comm] at hi
    simpa using hi
  have e01 : bracket u.x u.y v.x v.y = 0 := congrArg Q.a he
  have e02 := tag02 u v
  have e03 := tag03 u v
  have e12 := tag12 u v
  have e13 := tag13 u v
  have e23 : bracket u.z u.w v.z v.w = 0 := congrArg Q.e he
  rw [he] at e02 e03 e12 e13
  simp only [hz,show (0 : Q) = ⟨0,0,0,0,0⟩ from rfl,add_zero,sub_zero,
    mul_zero] at e02 e03 e12 e13
  have rev {a b c d : ℂ} (h : bracket a b c d = 0) : bracket b a d c = 0 := by
    simp [bracket] at h ⊢
    linear_combination -h
  have diag (a b : ℂ) : bracket a a b b = 0 := sub_self _
  obtain ⟨w,hw,_,hwg⟩ := hf.onto 0 1
  have hw' := cubic_ext ha hg g
    (hf.detect ha hg (diag _ _) e01 e02 e03)
    (hf.detect ha hg (rev e01) (diag _ _) e12 e13)
    (hf.detect ha hg (rev e02) (rev e12) (diag _ _) e23)
    (hf.detect ha hg (rev e03) (rev e13) (rev e23) (diag _ _)) w hw
  exact one_ne_zero (hwg.symm.trans hw')

theorem exists_point (ha : HasHilbert A H) : ∃ p, Has A p ∧ p.valid := by
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨f,g,hf⟩ := exists_frame ha
  have hp : Has A (tag (read (A := A) f x y) (read (A := A) g x y)) := ⟨x,y,f,g,h,hf,rfl⟩
  exact ⟨_,hp,hp.valid ha⟩

end TerminalGeometry.BinaryPencil

end

end CubicRead

section PencilMoves

/-!
# Elementary changes of coordinates on signed quartics
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

def Point.stretch (p : Point) (s l : ℂ) : Point :=
  ⟨⟨p.form.a*l,p.form.b*s*l,p.form.c*s^2*l,p.form.d*s^3*l,p.form.e*s^4*l⟩,
    p.sign*s^2*l⟩

theorem Point.stretch_eq (p : Point) (s l : ℂ) :
    p.change 1 0 0 s l = p.stretch s l := by
  ext <;> simp only [change,stretch,Q.change,Q.times] <;> ring

inductive Moves : Point → Point → Prop
  | refl (p) : Moves p p
  | swap (p) : Moves p p.swap
  | shear (p) (s) : Moves p (p.shear s)
  | stretch (p) {s l} (hs : s ≠ 0) (hl : l ≠ 0) : Moves p (p.stretch s l)
  | trans {p q r} : Moves p q → Moves q r → Moves p r

theorem Moves.symm (h : Moves p q) : Moves q p := by
  induction h with
  | refl p => exact .refl _
  | swap p => exact .swap _
  | shear p s =>
    have he : (p.shear s).shear (-s) = p := by
      ext <;> simp only [Point.shear,Q.shear] <;> ring
    simpa only [he] using (Moves.shear (p.shear s) (-s))
  | @stretch p s l hs hl =>
    have he : (p.stretch s l).stretch s⁻¹ l⁻¹ = p := by
      ext <;> simp only [Point.stretch] <;> field_simp <;> ring
    simpa only [he] using (Moves.stretch (p.stretch s l) (inv_ne_zero hs) (inv_ne_zero hl))
  | trans _ _ ih jh => exact .trans jh ih

theorem Moves.unit (ha : p.form.a ≠ 0) : Moves p p.unit := by
  rw [← Point.unit_eq p ha,Point.stretch_eq]
  exact .stretch _ ha (inv_ne_zero ha)

theorem Moves.reject (h : Moves p q) (hz : p.form = 0) : q.form = 0 := by
  induction h with
  | refl => exact hz
  | swap =>
    simp only [Point.swap,hz]
    rfl
  | shear =>
    simp only [Point.shear,hz]
    change Q.shear ⟨0,0,0,0,0⟩ _ = ⟨0,0,0,0,0⟩
    simp [Q.shear]
  | stretch =>
    simp only [Point.stretch,hz]
    ext <;> simp [show (0 : Q).a = 0 from rfl,show (0 : Q).b = 0 from rfl,
      show (0 : Q).c = 0 from rfl,show (0 : Q).d = 0 from rfl,show (0 : Q).e = 0 from rfl]
  | trans _ _ ih jh => exact jh (ih hz)

theorem relative (p : Point) (ha : a*d-b*c ≠ 0) (hl : l ≠ 0) :
    let q := p.change a b c d l
    ∃ z : ℂ, z ≠ 0 ∧ q.sign = z*p.sign ∧ q.form.I = z^2*p.form.I ∧
      q.form.J = z^3*p.form.J :=
  ⟨_,mul_ne_zero (pow_ne_zero 2 ha) hl,p.change_sign _ _ _ _ _,p.change_I _ _ _ _ _,
    p.change_J _ _ _ _ _⟩

theorem Moves.relative (h : Moves p q) :
    ∃ z : ℂ, z ≠ 0 ∧ q.sign = z*p.sign ∧ q.form.I = z^2*p.form.I ∧
      q.form.J = z^3*p.form.J := by
  induction h with
  | refl p => exact ⟨1,by simp⟩
  | swap p =>
    rw [← p.swap_eq]
    exact BinaryPencil.relative _ (by norm_num) one_ne_zero
  | shear p s =>
    rw [← p.shear_eq]
    exact BinaryPencil.relative _ (by simp) one_ne_zero
  | stretch p hs hl =>
    rw [← p.stretch_eq]
    exact BinaryPencil.relative _ (by simpa) hl
  | trans _ _ ih jh =>
    obtain ⟨w,hw,h₁,h₂,h₃⟩ := ih
    obtain ⟨z,hz,g₁,g₂,g₃⟩ := jh
    exact ⟨z*w,mul_ne_zero hz hw,by rw [g₁,h₁,mul_assoc],
      by rw [g₂,h₂,mul_pow,mul_assoc],by rw [g₃,h₃,mul_pow,mul_assoc]⟩

theorem Moves.valid (h : Moves p q) (hp : p.valid) : q.valid := by
  obtain ⟨z,_,hs,hi,_⟩ := h.relative
  exact ⟨fun e ↦ hp.1 (h.symm.reject e),by rw [hs,hi,hp.2]; ring⟩

end TerminalGeometry.BinaryPencil

end

end PencilMoves

section CubicSubstitution

/-!
# Changes of both bases
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

local notation "φ" => algebraMap ℂ A.carrier

theorem read_change (f : Dual ℂ A.carrier) (x y : A.carrier) (a b c d : ℂ) :
    read (A := A) f (φ a*x + φ b*y) (φ c*x + φ d*y) =
      (read (A := A) f x y).change a b c d := by
  have hs (l : ℂ) (v : A.carrier) : l * f v = f (φ l*v) := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  ext <;> simp only [read,Four.change,hs,← map_add] <;> congr 1 <;>
    simp only [map_add,map_mul,map_ofNat,map_pow] <;> ring

def Point.times (p : Point) (l : ℂ) : Point := ⟨p.form.times l,p.sign*l⟩

theorem Point.change_times (p : Point) (a b c d r s : ℂ) :
    (p.change a b c d r).times s = p.change a b c d (r*s) := by
  ext <;> simp [times,change,Q.times,mul_assoc]

theorem scale_tag (x y : A.carrier) (f g : Dual ℂ A.carrier) (l : ℂ) :
    tag (read (A := A) (l • f) x y) (read (A := A) g x y) =
      (tag (read (A := A) f x y) (read (A := A) g x y)).times l := by
  ext <;> simp [Point.times,Q.times,read,tag,bracket] <;> ring

theorem Has.change (h : Has A p) (a b c d l : ℂ) (hD : a*d-b*c ≠ 0) (hl : l ≠ 0)
    (hxy : ∀ x y, Gen A x y → Gen A (φ a*x + φ b*y) (φ c*x + φ d*y)) :
    Has A (p.change a b c d l) := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  refine ⟨_,_,_,_,hxy x y hg,hf.scale (div_ne_zero hl hD),?_⟩
  rw [scale_tag,read_change,read_change,tag_change,Point.change_times,mul_div_cancel₀ _ hD]

theorem Has.moves (h : Has A p) (hm : Moves p q) : Has A q := by
  induction hm with
  | refl p => exact h
  | swap p =>
    rw [← p.swap_eq]
    apply h.change _ _ _ _ _ (by norm_num) one_ne_zero
    intro x y hg
    simpa using hg.swap
  | shear p s =>
    rw [← p.shear_eq]
    apply h.change _ _ _ _ _ (by simp) one_ne_zero
    intro x y hg
    simpa [sub_eq_add_neg] using (hg.swap.shear (-(φ s))).swap
  | @stretch p s l hs hl =>
    rw [← p.stretch_eq]
    apply h.change _ _ _ _ _ (by simpa using hs) hl
    intro x y hg
    simpa using hg.scale ((isUnit_iff_ne_zero.mpr hs).map (algebraMap ℂ A.carrier))
  | trans _ _ ih jh => exact jh (ih h)

end TerminalGeometry.BinaryPencil

end

end CubicSubstitution

section CubicRelations

/-!
# Reading the multiplication relations on the first Plücker chart
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

structure Presented (A : LocalModel) (x y : A.carrier) (p : Point) : Prop where
  gen : Gen A x y
  xy2 : x*y^2 = (p.sign-p.form.c) • x^3 + (2*p.form.b) • (x^2*y)
  y3 : y^3 = (-2*p.form.d) • x^3 + (3*(p.form.c+p.sign)) • (x^2*y)

theorem products (h : Gen A x y) :
    x^3 ∈ maximal A ^ 3 ∧ x^2*y ∈ maximal A ^ 3 ∧
    x*y^2 ∈ maximal A ^ 3 ∧ y^3 ∈ maximal A ^ 3 := by
  refine ⟨Ideal.pow_mem_pow h.left 3,?_,?_,Ideal.pow_mem_pow h.right 3⟩
  · rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left 2) h.right
  rw [pow_succ']
  exact Ideal.mul_mem_mul h.left (Ideal.pow_mem_pow h.right 2)

theorem cramer (r s : Four) (h : (tag r s).form.a = 1) :
    let p := tag r s
    r.z = (p.sign-p.form.c)*r.x + (2*p.form.b)*r.y ∧
    s.z = (p.sign-p.form.c)*s.x + (2*p.form.b)*s.y ∧
    r.w = (-2*p.form.d)*r.x + (3*(p.form.c+p.sign))*r.y ∧
    s.w = (-2*p.form.d)*s.x + (3*(p.form.c+p.sign))*s.y := by
  simp only [tag,bracket] at h ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -r.z*h
  · linear_combination -s.z*h
  · linear_combination -r.w*h
  · linear_combination -s.w*h

theorem Has.presented (h : Has A p) (ha : p.form.a = 1) :
    ∃ x y, Presented A x y p := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cramer _ _ ha
  obtain ⟨u,v,w,r⟩ := products hg
  have hm (a b : ℂ) : a • x^3 + b • (x^2*y) ∈ maximal A ^ 3 :=
    (powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ u) ((powerSpace A 3).smul_mem _ v)
  refine ⟨x,y,hg,hf.separate w (hm _ _) ?_ ?_,hf.separate r (hm _ _) ?_ ?_⟩
  all_goals simp only [map_add,map_smul,smul_eq_mul]
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end TerminalGeometry.BinaryPencil

end

end CubicRelations

section SignedTable

/-!
# The seven-dimensional radical in the chart with p₀₁ = 1
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

abbrev B := Pi.basisFun ℂ (Fin 7)
def xp : Fin 7 → ℕ := ![1,0,2,1,0,3,2]
def yp : Fin 7 → ℕ := ![0,1,0,1,2,0,1]
def deg (i : Fin 7) := xp i + yp i - 1

def word (p : Point) : ℕ → ℕ → Vec 7
  | 1,0 => B 0
  | 0,1 => B 1
  | 2,0 => B 2
  | 1,1 => B 3
  | 0,2 => B 4
  | 3,0 => B 5
  | 2,1 => B 6
  | 1,2 => (p.sign-p.form.c) • B 5 + (2*p.form.b) • B 6
  | 0,3 => (-2*p.form.d) • B 5 + (3*(p.form.c+p.sign)) • B 6
  | _,_ => 0

def law (p : Point) : Law 7 :=
  Words.table B fun i j ↦ word p (xp i+xp j) (yp i+yp j)

theorem pos (i : Fin 7) : 0 < xp i + yp i := by decide +revert

theorem basis_word (p : Point) (i : Fin 7) : word p (xp i) (yp i) = B i := by
  fin_cases i <;> rfl

theorem law_basis (p : Point) (i j : Fin 7) :
    law p (B i) (B j) = word p (xp i+xp j) (yp i+yp j) := Words.table_apply _ _ _ _

theorem comm (p : Point) (u v : Vec 7) : law p u v = law p v u :=
  Words.comm B (fun i j ↦ by rw [law_basis,law_basis,add_comm (xp i),add_comm (yp i)]) u v

variable {i j : ℕ}

theorem high (p : Point) (h : 3 < i+j) : word p i j = 0 := by
  unfold word
  split <;> first | rfl | omega

theorem mul_word (p : Point) (h : 0 < i+j) (r : Fin 7) :
    law p (word p i j) (B r) = word p (i+xp r) (j+yp r) := by
  have hr := pos r
  by_cases ht : 3 ≤ i+j
  · rw [high p (by omega : 3 < i+xp r+(j+yp r))]
    have hz (k : Fin 7) (hk : xp k + yp k = 3) : law p (B k) (B r) = 0 := by
      rw [law_basis,high p (by omega : 3 < xp k+xp r+(yp k+yp r))]
    unfold word
    split <;> first | omega | simp only [map_zero,LinearMap.zero_apply] |
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        hz 5 rfl,hz 6 rfl,smul_zero,add_zero]
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    (simp only [word,law_basis]; rfl)

theorem assoc (p : Point) (u v w : Vec 7) :
    law p (law p u v) w = law p u (law p v w) := by
  refine Words.assoc B ?_ u v w
  intro i j k
  rw [comm p (B i) (law p (B j) (B k)),law_basis,law_basis,mul_word p (by have := pos i; omega),
    mul_word p (by have := pos j; omega)]
  simp only [add_assoc,add_left_comm,add_comm]

end TerminalGeometry.BinaryPencil

end

end SignedTable

section SignedModels

/-!
# A monomial basis for a presented algebra
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

def realize (A : LocalModel) (x y : A.carrier) : Vec 7 →ₗ[ℂ] A.carrier :=
  B.constr ℂ fun i ↦ x^(xp i)*y^(yp i)

theorem evaluate (i : Fin 7) :
    realize A x y (B i) = x^(xp i)*y^(yp i) := Basis.constr_basis _ _ _ _

theorem Presented.realize_word (h : Presented A x y p) (ha : HasHilbert A H)
    (i j : ℕ) (hi : 0 < i+j) : realize A x y (word p i j) = x^i*y^j := by
  by_cases h3 : 3 < i+j
  · have hz := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left i)
      (Ideal.pow_mem_pow h.gen.right j)
    rw [← pow_add] at hz
    have ht := Ideal.pow_le_pow_right (I := maximal A) (show 4 ≤ i+j from h3) hz
    rwa [high p h3,map_zero,eq_comm,← Ideal.mem_bot,← show maximal A ^ 4 = ⊥ from ha.2.2.1]
  have hx : i ≤ 3 := by omega
  have hy : j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    (simp only [word,map_add,map_smul,evaluate]; simp [xp,yp,h.xy2,h.y3])

theorem Presented.models (h : Presented A x y p) (ha : HasHilbert A H) :
    ModelsLaw A (law p) := by
  refine Words.models_pair ha h.gen B (realize A x y) ?_ ?_ ?_ ?_
  · exact ⟨B 0,by change realize A x y (B _) = _; rw [evaluate]; simp [xp,yp]⟩
  · exact ⟨B 1,by change realize A x y (B _) = _; rw [evaluate]; simp [xp,yp]⟩
  · intro i
    change realize A x y (B i) ∈ maximal A
    rw [evaluate]
    have ht := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left (xp i))
      (Ideal.pow_mem_pow h.gen.right (yp i))
    rw [← pow_add] at ht
    exact Ideal.pow_le_self (pos i).ne' ht
  intro i j
  change realize A x y (law p (B i) (B j)) = realize A x y (B i)*realize A x y (B j)
  rw [law_basis,h.realize_word ha _ _ (by have := pos i; omega),evaluate,evaluate,pow_add,
    pow_add,mul_mul_mul_comm]

end TerminalGeometry.BinaryPencil

end

end SignedModels

section SignedGenerators

/-!
# Recovering both generators from a model of the table
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

theorem model_basis (hm : ∀ u v, F (law p u v) = F u * F v) (i : Fin 7) :
    F (B i) = (F (B 0))^(xp i)*(F (B 1))^(yp i) := by
  have h (i j : Fin 7) : F (word p (xp i+xp j) (yp i+yp j)) = F (B i)*F (B j) := by
    rw [← law_basis,hm]
  have h2 : F (B 2) = F (B 0)*F (B 0) := h 0 0
  have h3 : F (B 3) = F (B 0)*F (B 1) := h 0 1
  have h4 : F (B 4) = F (B 1)*F (B 1) := h 1 1
  have h5 : F (B 5) = F (B 2)*F (B 0) := h 2 0
  have h6 : F (B 6) = F (B 2)*F (B 1) := h 2 1
  fin_cases i
  · simp [xp,yp]
  · simp [xp,yp]
  · simpa [xp,yp,pow_two] using h2
  · simpa [xp,yp] using h3
  · simpa [xp,yp,pow_two] using h4
  · rw [h2] at h5
    simpa [xp,yp,pow_succ] using h5
  rw [h2] at h6
  simpa [xp,yp,pow_two] using h6

theorem from_model (hr : LinearMap.range F = powerSpace A 1)
    (hm : ∀ u v, F (law p u v) = F u * F v) : Presented A (F (B 0)) (F (B 1)) p := by
  have hx (v : Vec 7) : F v ∈ maximal A := by
    have hv : F v ∈ LinearMap.range F := ⟨v,rfl⟩
    rw [hr,powerSpace,pow_one] at hv
    exact hv
  refine ⟨⟨hx _,hx _,?_⟩,?_,?_⟩
  · intro z hz
    apply Ideal.mem_span_pair.mp
    let I := Ideal.span ({F (B 0),F (B 1)} : Set A.carrier)
    have hh : LinearMap.range F ≤ I.restrictScalars ℂ := by
      rw [LinearMap.range_eq_map,← B.span_eq,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [model_basis hm i]
      by_cases h : xp i = 0
      · have hq : yp i ≠ 0 := by have := pos i; omega
        exact Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I
          (show F (B 1) ∈ I from Ideal.subset_span (by simp [I])) _ (Nat.pos_of_ne_zero hq))
      exact Ideal.mul_mem_right _ I (Ideal.pow_mem_of_mem I
        (show F (B 0) ∈ I from Ideal.subset_span (by simp [I])) _ (Nat.pos_of_ne_zero h))
    rw [hr,powerSpace,pow_one] at hh
    exact hh hz
  · have he := hm (B 0) (B 4)
    rw [law_basis] at he
    change F (word p 1 2) = _ at he
    rw [word,map_add,map_smul,map_smul,model_basis hm 5,model_basis hm 6,model_basis hm 4] at he
    simpa [xp,yp] using he.symm
  have he := hm (B 1) (B 4)
  rw [law_basis] at he
  change F (word p 0 3) = _ at he
  rw [word,map_add,map_smul,map_smul,model_basis hm 5,model_basis hm 6,model_basis hm 4] at he
  simpa [xp,yp,pow_succ' _ 2] using he.symm

end TerminalGeometry.BinaryPencil

end

end SignedGenerators

section SignedInverse

/-!
# Recovering the entire signed quartic on the chart
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

theorem Presented.recover (h : Presented A x y p) (ha : HasHilbert A H)
    (hp : p.valid) (h₀ : p.form.a = 1)
    (h₁ : f (x^3) = 1) (h₂ : f (x^2*y) = 0) (h₃ : g (x^3) = 0) (h₄ : g (x^2*y) = 1) :
    Has A p := by
  obtain ⟨u,v,_⟩ := products h.gen
  refine ⟨x,y,f,g,h.gen,frame_of_onto ha (fun a b ↦
    ⟨a • x^3 + b • (x^2*y),
     (powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ u) ((powerSpace A 3).smul_mem _ v),
     by simp [h₁,h₂],by simp [h₃,h₄]⟩),?_⟩
  have hi := hp.2
  rw [Q.I,h₀,one_mul] at hi
  ext <;> simp only [read,tag,bracket,h.xy2,h.y3,map_add,map_smul,h₁,h₂,h₃,h₄,smul_eq_mul,h₀]
  all_goals first | ring1 | linear_combination -hi

theorem inverse (ha : HasHilbert A H) (hp : p.valid) (h₀ : p.form.a = 1)
    (h : ModelsLaw A (law p)) : Has A p := by
  obtain ⟨F,hi,hr,hm⟩ := h
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let π (i : Fin 7) : Dual ℂ A.carrier := (LinearMap.proj i).comp G
  have he (i j : Fin 7) : π i (F (B j)) = B j i := by
    exact congrFun (LinearMap.congr_fun hG (B j)) i
  have h5 : F (B 5) = F (B 0)^3 := by simpa [xp,yp] using model_basis hm 5
  have h6 : F (B 6) = F (B 0)^2*F (B 1) := by simpa [xp,yp] using model_basis hm 6
  apply (from_model hr hm).recover (f := π 5) (g := π 6) ha hp h₀
  all_goals
    simp only [← h5,← h6,he]
    simp [B,Pi.single_apply]

end TerminalGeometry.BinaryPencil

end

end SignedInverse

section SignedLabels

/-!
# Normal forms for the signed quartic
-/
noncomputable section
open HilbertModality
open TerminalGeometry.TerminalQuartic (Q)
namespace TerminalGeometry.BinaryPencil

open scoped Classical

inductive Vertex where
  | pure
  | triple
  | plus
  | minus
  | regular (t : Option ℂ)

open Vertex

def Vertex.point : Vertex → Point
  | pure => ⟨⟨1,0,0,0,0⟩,0⟩
  | triple => ⟨⟨0,0,0,1,0⟩,0⟩
  | plus => ⟨⟨0,0,1,0,0⟩,1⟩
  | minus => ⟨⟨0,0,-1,0,0⟩,1⟩
  | regular none => ⟨⟨1,0,0,1,0⟩,0⟩
  | regular (some t) => ⟨⟨t,-3/4,0,1,0⟩,1⟩

def Vertex.value : Vertex → ℂ
  | regular (some t) => t
  | plus => 1
  | minus => -1
  | _ => 0

theorem Vertex.valid (v : Vertex) : v.point.valid := by
  rcases v with _|_|_|_|(_|t) <;> constructor
  all_goals first
    | (norm_num [point,Q.I]; done)
    | (intro he
       have ha := congrArg Q.a he
       have hc := congrArg Q.c he
       have hd := congrArg Q.d he
       norm_num [point,show (0 : Q).a = 0 from rfl,show (0 : Q).c = 0 from rfl,
         show (0 : Q).d = 0 from rfl] at ha hc hd)

theorem finite_J (t : ℂ) : (regular (some t)).point.form.J = -t := by
  simp [point,Q.J]

end TerminalGeometry.BinaryPencil

end

end SignedLabels
