import HilbertModality.InfinitesimalFamilies

/-! Polynomial arcs realizing every infinitesimal change of basis. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Module Fibers Rows
variable {ι : Type} {r d : ℕ}
open Filter Polynomial

/-- The value and first derivative of a polynomial arc at zero. -/
def Arc (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∃ p : ℂ[X], (∀ t, f t = p.eval t) ∧ p.eval 0 = a ∧ p.derivative.eval 0 = b

namespace Arc
section
variable {a b c e : ℂ} {f g : ℂ → ℂ}

theorem congr (h : Arc f a b) (hf : ∀ t, f t = g t) (ha : a = c) (hb : b = e) :
    Arc g c e := by rwa [← funext hf,← ha,← hb]

theorem const (a : ℂ) : Arc (fun _ ↦ a) a 0 :=
  ⟨Polynomial.C a,fun t ↦ (Polynomial.eval_C).symm,eval_C,by simp⟩

theorem linear : Arc (fun t ↦ t) 0 1 :=
  ⟨Polynomial.X,fun _ ↦ eval_X.symm,eval_X,by simp⟩

theorem add (h : Arc f a b) (k : Arc g c e) :
    Arc (fun t ↦ f t + g t) (a+c) (b+e) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p+q,fun t ↦ by simp only [hp,hq,eval_add],eval_add,by rw [map_add,eval_add]⟩

theorem sub (h : Arc f a b) (k : Arc g c e) :
    Arc (fun t ↦ f t - g t) (a-c) (b-e) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p-q,fun t ↦ by simp only [hp,hq,eval_sub],eval_sub _ _ _,by rw [map_sub,eval_sub]⟩

theorem mul (h : Arc f a b) (k : Arc g c e) :
    Arc (fun t ↦ f t * g t) (a*c) (b*c+a*e) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p*q,fun t ↦ by simp only [hp,hq,eval_mul],eval_mul,by
    rw [derivative_mul,eval_add,eval_mul,eval_mul]⟩

theorem sum [Fintype ι] {x : ℂ → ι → ℂ} {u v : ι → ℂ}
    (h : ∀ i, Arc (fun t ↦ x t i) (u i) (v i)) :
    Arc (fun t ↦ ∑ i, x t i) (∑ i, u i) (∑ i, v i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end

variable {a b : ℂ} {f : ℂ → ℂ}

theorem ne (h : Arc f a b) (ha : a ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  have hn : p ≠ 0 := fun he ↦ ha (he ▸ eval_zero)
  rw [eventually_cofinite]
  exact (Polynomial.finite_setOf_isRoot hn).subset
    fun t ht ↦ (hp t).symm.trans (not_not.mp ht)

theorem flat (h : Arc f a b) (hz : ∀ᶠ t in cofinite, f t = 0) : b = 0 := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  have hn : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    intro hf
    obtain ⟨t,ht,hu⟩ := (hz.and (show ∀ᶠ t in cofinite, ¬p.IsRoot t by
      rw [eventually_cofinite];simpa using hf)).exists
    exact hu ((hp t).symm.trans ht)
  rw [hn,map_zero,eval_zero]
end Arc

def Path (f : ℂ → Vec d) (u v : Vec d) : Prop :=
  ∀ i, Arc (fun t ↦ f t i) (u i) (v i)

namespace Path

variable {f g : ℂ → Vec d} {u v x y : Vec d}

theorem const (x : Vec d) : Path (fun _ ↦ x) x 0 := fun _ ↦ Arc.const _

theorem add (h : Path f u v) (k : Path g x y) : Path (fun t ↦ f t + g t) (u+x) (v+y) :=
  fun i ↦ (h i).add (k i)

theorem sub (h : Path f u v) (k : Path g x y) : Path (fun t ↦ f t - g t) (u-x) (v-y) :=
  fun i ↦ (h i).sub (k i)

theorem scale {r : ℂ → ℂ} {a b : ℂ} (k : Arc r a b) (h : Path f u v) :
    Path (fun t ↦ r t • f t) (a • u) (b • u + a • v) :=
  fun i ↦ k.mul (h i)

theorem rad (h : Path f u v) : Path (fun t ↦ t • f t) 0 u := by
  simpa only [zero_smul,one_smul,add_zero] using scale Arc.linear h

theorem apply (h : Path f u v) (A : End ℂ (Vec d)) :
    Path (fun t ↦ A (f t)) (A u) (A v) := by
  have he (w : Vec d) (j : Fin d) : A w j = ∑ i, w i * A (basisVector i) j := by
    have hw : ∑ i, w i • basisVector i = w := by
      simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
        (Pi.basisFun ℂ (Fin d)).sum_repr w
    conv_lhs => rw [← hw]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  intro j
  rw [he u,he v]
  refine Arc.congr (Arc.sum (x := fun t i ↦ f t i * A (basisVector i) j) ?_)
    (fun t ↦ (he _ _).symm) rfl rfl
  intro i
  simpa only [mul_zero,add_zero] using (h i).mul (Arc.const (A (basisVector i) j))

end Path

theorem Path.product {f g : ℂ → Vec d} {u v x y : Vec d}
    (β : Law d) (h : Path f u v) (k : Path g x y) :
    Path (fun t ↦ β (f t) (g t)) (β u x) (β v x + β u y) := by
  intro l
  simp only [Pi.add_apply,expand,← Finset.sum_add_distrib]
  refine Arc.sum ?_
  intro i
  refine (h i).mul (Arc.sum ?_)
  intro j
  simpa only [mul_zero,add_zero] using (k j).mul (Arc.const (lawCoordinates β (i,j,l)))

def Realized (A : End ℂ (Vec d)) : Prop :=
  ∃ F G : ℂ → End ℂ (Vec d),
    (∀ᶠ t in cofinite, ∃ c : ℂ, c ≠ 0 ∧
      (∀ x, F t (G t x) = c • x) ∧ (∀ x, G t (F t x) = c • x)) ∧
    (∀ {f x y}, Path f x y → Path (fun t ↦ F t (f t)) x (y+A x)) ∧
    (∀ {f x y}, Path f x y → Path (fun t ↦ G t (f t)) x (y-A x))

theorem Realized.zero : Realized (0 : End ℂ (Vec d)) := by
  refine ⟨fun _ ↦ 1,fun _ ↦ 1,Eventually.of_forall fun _ ↦
    ⟨1,one_ne_zero,fun _ ↦ (one_smul _ _).symm,fun _ ↦ (one_smul _ _).symm⟩,?_,?_⟩
  · intro f x y h
    simpa using h
  intro f x y h
  simpa using h

theorem Realized.add {A B : End ℂ (Vec d)} (h : Realized A) (k : Realized B) :
    Realized (A+B) := by
  obtain ⟨F,G,hc,hf,hg⟩ := h
  obtain ⟨U,V,hd,hu,hv⟩ := k
  refine ⟨fun t ↦ U t * F t,fun t ↦ G t * V t,?_,?_,?_⟩
  · filter_upwards [hc,hd] with t h₁ h₂
    obtain ⟨a,ha,h₁,h₁'⟩ := h₁
    obtain ⟨b,hb,h₂,h₂'⟩ := h₂
    refine ⟨a*b,mul_ne_zero ha hb,fun x ↦ ?_,fun x ↦ ?_⟩
    · rw [End.mul_apply,End.mul_apply,h₁,map_smul,h₂,mul_smul]
    rw [End.mul_apply,End.mul_apply,h₂',map_smul,h₁',mul_comm,mul_smul]
  · intro f x y h
    simpa only [End.mul_apply,LinearMap.add_apply,add_assoc] using hu (hf h)
  intro f x y h
  simpa only [End.mul_apply,LinearMap.add_apply,sub_sub,add_comm (B x)] using hg (hv h)

theorem Realized.single (A : End ℂ (Vec d)) (c : ℂ) (h : ∀ u, A (A u) = c • A u) :
    Realized A := by
  let F := fun t : ℂ ↦ 1 + t • A
  let G := fun t : ℂ ↦ (1 - t*c) • ((1+t*c) • (1 : End ℂ (Vec d)) - t • A)
  have hf (t u) : F t u = u + t • A u := rfl
  have hg (t u) : G t u = (1-t*c) • ((1+t*c) • u - t • A u) := rfl
  refine ⟨F,G,?_,?_,?_⟩
  · have h₁ := Arc.linear.mul (Arc.const c)
    filter_upwards [((Arc.const 1).sub h₁).ne (by simp),
      ((Arc.const 1).add h₁).ne (by simp)] with t ha hb
    refine ⟨(1-t*c)*(1+t*c),mul_ne_zero ha hb,fun u ↦ ?_,fun u ↦ ?_⟩
    · rw [hf,hg,map_smul,map_sub,map_smul,map_smul,h]
      module
    rw [hg,hf,map_add,map_smul,h]
    module
  · intro f x y h
    simpa only [hf,add_zero] using h.add (h.apply A).rad
  intro f x y h
  have h₁ := Arc.linear.mul (Arc.const c)
  have hr := Path.scale ((Arc.const 1).sub h₁)
    ((Path.scale ((Arc.const 1).add h₁) h).sub (h.apply A).rad)
  simp only [zero_mul,one_mul,mul_zero,sub_zero,zero_add,one_smul,
    add_zero] at hr
  rw [show (0-c) • x + (c • x + y - A x) = y - A x by module] at hr
  exact hr

theorem realized (A : End ℂ (Vec d)) : Realized A := by
  let B := fun i : Fin d ↦ (LinearMap.proj i : Vec d →ₗ[ℂ] ℂ).smulRight (A (basisVector i))
  have he : A = ∑ i, B i := by
    apply LinearMap.ext
    intro v
    have hw : ∑ i, v i • basisVector i = v := by
      simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
        (Pi.basisFun ℂ (Fin d)).sum_repr v
    conv_lhs => rw [← hw,map_sum]
    simp only [map_smul,LinearMap.sum_apply,B,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [he]
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Realized.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply Realized.add _ ih
    refine Realized.single _ (A (basisVector i) i) (fun u ↦ ?_)
    simp only [B,LinearMap.smulRight_apply,LinearMap.proj_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,mul_smul]

variable {D : ℂ →+ ℂ} {β : Law d}

theorem Leibniz.one (hD : Leibniz D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul,mul_one] at h
  exact add_left_cancel ((add_zero (D 1)).trans h) |>.symm

def Velocity.linear (hD : Leibniz D) (v : Velocity β D) : End ℂ (Vec d) where
  toFun x := act D d x - v.op x
  map_add' x y := by rw [map_add,map_add];abel
  map_smul' a x := by
    have h : act D d (a • x) = D a • x + a • act D d x := funext fun i ↦ hD a (x i)
    rw [h,v.scalar,add_sub_add_left_eq_sub,smul_sub]
    rfl

theorem Velocity.arc (hD : Leibniz D) (v : Velocity β D) :
    ∃ f : ℂ → Law d, (∀ᶠ t in cofinite, f t ∈ lawOrbit β) ∧
      ∀ i, Arc (fun t ↦ lawCoordinates (f t) i) (lawCoordinates β i)
        (D (lawCoordinates β i)) := by
  let A := v.linear hD
  obtain ⟨F,G,hc,hf,hg⟩ := realized A
  let f := fun t ↦ LinearMap.compl₁₂ (LinearMap.compr₂ β (F t)) (G t) (G t)
  refine ⟨f,?_,?_⟩
  · filter_upwards [hc] with t ht
    obtain ⟨c,hn,h₁,h₂⟩ := ht
    let g : Vec d ≃ₗ[ℂ] Vec d := LinearEquiv.ofLinear ((c^2)⁻¹ • F t) (c • G t)
      (by
        apply LinearMap.ext;intro x
        simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,h₁,
          LinearMap.id_apply,← mul_smul]
        rw [show c*((c^2)⁻¹*c) = 1 by field_simp;ring,one_smul])
      (by
        apply LinearMap.ext;intro x
        simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,h₂,
          LinearMap.id_apply,← mul_smul]
        rw [← sq,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul])
    refine ⟨g,fun x y ↦ ?_⟩
    change (c^2)⁻¹ • F t (β x y) =
      F t (β (G t ((c^2)⁻¹ • F t x)) (G t ((c^2)⁻¹ • F t y)))
    simp only [map_smul,h₂,LinearMap.smul_apply,← mul_smul]
    congr 1
    field_simp
    ring
  rintro ⟨i,j,k⟩
  have hb (i) : A (basisVector i) = -v.op (basisVector i) := by
    have he : act D d (basisVector i) = 0 := by
      funext j
      change D (basisVector i j) = 0
      by_cases h : j = i
      · subst j;simp [basisVector,hD.one]
      simp [basisVector,h]
    exact (congrArg (· - v.op (basisVector i)) he).trans (zero_sub _)
  have ha := hf (Path.product β (hg (Path.const (basisVector i)))
    (hg (Path.const (basisVector j))))
  simp only [hb,zero_sub,neg_neg] at ha
  have h (x y) : β (v.op x) y + β x (v.op y) + A (β x y) = act D d (β x y) := by
    rw [← v.product]
    change v.op _ + (act D d _ - v.op _) = _
    abel
  rw [h] at ha
  exact ha k
end HilbertModality.Infinitesimal
