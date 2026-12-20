import HilbertModality.JetPrincipal

/-! Binary jets and their changes of coordinates. -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial
variable {n m k : ℕ}

theorem no_vars {p : Poly 0} (h : p ∈ variableIdeal 0) : p = 0 := by
  have hz : variableIdeal 0 = ⊥ := by
    apply bot_unique
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Fin.elim0 i
  rwa [hz,Ideal.mem_bot] at h

theorem quotient {p : Poly (n+1)} (hp : p ∈ M (n+1) (k+1)) :
    ∃ q ∈ M n (k+1), ∃ r ∈ M (n+1) k, p = up n q + head n*r := by
  obtain ⟨r,hr,he⟩ := diff_pow hp
  refine ⟨drop n p,drop_mem.map hp,r,hr,?_⟩
  rw [add_comm (up n _)]
  exact sub_eq_iff_eq_add.mp he

theorem coeff0 (p : Poly n) : ∃ a : ℂ, p - C a ∈ M n 1 := by
  rw [M,pow_one]
  exact sub_scalar_mem_variableIdeal p

theorem uni {p : Poly 1} (hp : p ∈ M 1 k) :
    ∃ a : ℂ, p - C a*(head 0)^k ∈ M 1 (k+1) := by
  induction k generalizing p with
  | zero => simpa only [pow_zero,mul_one] using coeff0 p
  | succ k ih =>
    obtain ⟨q,hq,r,hr,rfl⟩ := quotient hp
    have hz := no_vars (p := q) (by simpa [M] using lower hq (show 1 ≤ k+1 by omega))
    obtain ⟨a,ha⟩ := ih hr
    refine ⟨a,?_⟩
    rw [hz,map_zero,zero_add (head 0 * r),pow_succ,← mul_assoc,mul_comm (head 0) r,← sub_mul]
    exact times ha (show head 0 ∈ M 1 1 by rw [M,pow_one]; exact mem _)

theorem algvar (f : Fin n → Poly m) (i : Fin n) : aeval f (var i) = f i :=
  aeval_X f i

theorem good_of_vars {f g : Coord n} (h : Pointed f) (hv : ∀ i, f (g (var i)) = var i) :
    Good f := by
  have hfg : f.comp g = AlgHom.id ℂ _ := MvPolynomial.algHom_ext hv
  exact ⟨h,.inr ⟨g,fun p ↦ DFunLike.congr_fun hfg p⟩⟩

def dilate (a : Fin n → ℂ) : Coord n := aeval fun i ↦ C (a i) * var i

theorem dilate_var (a : Fin n → ℂ) (i : Fin n) : dilate a (var i) = C (a i) * var i :=
  algvar _ _

theorem mapC (f : Poly n →ₐ[ℂ] Poly m) (a : ℂ) : f (C a) = C a := f.commutes a

theorem dilate_good {a : Fin n → ℂ} (h : ∀ i, a i ≠ 0) : Good (dilate a) := by
  apply good_of_vars (g := dilate (fun i ↦ (a i)⁻¹))
  · intro i
    rw [dilate_var]
    exact Ideal.mul_mem_left _ _ (mem _)
  intro i
  rw [dilate_var,map_mul,dilate_var]
  simp only [mapC,← mul_assoc,← map_mul,inv_mul_cancel₀ (h i),map_one,one_mul]

theorem zero (e) : Lines 0 e (· ∈ M 0 2) := by
  refine ⟨Unit,inferInstance,fun _ ↦ 0,fun _ ↦ 0,fun x hx ↦ ⟨(),0,?_⟩⟩
  have hz := no_vars (p := x) (by simpa [M] using lower hx (show 1 ≤ 2 by decide))
  rw [hz,zero_smul,add_zero]
  exact Same.refl _

theorem part (v : ℂ) (h : Ternary.Bit v) : ∃ i, v = Conics.bit i := by
  rcases h with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

theorem unary : Lines 1 4 (· ∈ M 1 2) := by
  apply Lines.step (by decide) (zero _)
  refine ⟨Bool,inferInstance,fun i ↦ C (Conics.bit i) * (head 0)^3,
    fun _ ↦ (head 0)^4,fun p hp ↦ ?_⟩
  obtain ⟨a,ha⟩ := uni hp
  obtain ⟨b,hb⟩ := uni ha
  obtain ⟨t,ht,h⟩ := Ternary.scale_bit a (show 0 < 3 by decide)
  obtain ⟨i,hi⟩ := part _ h
  have hh : Same 4 p (C a * head 0 ^ 3 + C b * head 0 ^ 4) :=
    same (by rw [← sub_sub];exact hb)
  refine ⟨i,t^4*b,hh.trans ?_⟩
  have he : dilate (fun _ : Fin 1 ↦ t) (head 0) = C t * head 0 := dilate_var _ _
  refine Same.step _ (dilate_good (a := fun _ ↦ t) (fun _ ↦ ht)) ?_
  dsimp only
  rw [← hi,show (t^4*b) • head 0 ^ 4 = C (t^4*b) * head 0 ^ 4 from Algebra.smul_def _ _]
  simp only [map_add,map_mul,mapC,map_pow,he]
  ring_nf
  exact Ideal.zero_mem _

abbrev Xb : Poly 2 := var 0
abbrev Yb : Poly 2 := var 1
abbrev B := M 2

def trip (a b c d : ℂ) : Poly 2 :=
  C a*Xb^3 + 3*C b*Xb^2*Yb + 3*C c*Xb*Yb^2 + C d*Yb^3

def four (a b c d e : ℂ) : Poly 2 :=
  C a*Xb^4 + C b*Xb^3*Yb + C c*Xb^2*Yb^2 + C d*Xb*Yb^3 + C e*Yb^4

theorem bx : Xb ∈ B 1 := by rw [B,M,pow_one];exact mem _
theorem by' : Yb ∈ B 1 := by rw [B,M,pow_one];exact mem _

theorem next {p : Poly 2} (hp : p ∈ B (k+1)) :
    ∃ r ∈ B k, ∃ a, p - (Xb*r+C a*Yb^(k+1)) ∈ B (k+2) := by
  obtain ⟨q,hq,r,hr,rfl⟩ := quotient hp
  obtain ⟨a,ha⟩ := uni hq
  refine ⟨r,hr,a,?_⟩
  have he : up 1 (head 0) = Yb := up_var _
  have h : up 1 (q - C a * head 0 ^ (k+1)) ∈ B (k+2) := up_mem.map ha
  rw [map_sub,map_mul,mapC,map_pow,he] at h
  rw [show head 1 = Xb by rfl,add_comm (Xb*r),add_sub_add_right_eq_sub]
  exact h

theorem linked {p r w : Poly 2} {a : ℂ}
    (h : p - (Xb*r+C a*Yb^(k+1)) ∈ B (k+2)) (g : r-w ∈ B (k+1)) :
    p - (Xb*w+C a*Yb^(k+1)) ∈ B (k+2) := by
  rw [show p - (Xb*w+C a*Yb^(k+1)) =
    p - (Xb*r+C a*Yb^(k+1)) + (r-w)*Xb by ring]
  exact (B _).add_mem h (times (k := k+1) (e := 1) g bx)

theorem degree3 {p : Poly 2} (hp : p ∈ B 3) :
    ∃ a b c d, p - (C a*Xb^3 + C b*Xb^2*Yb + C c*Xb*Yb^2 + C d*Yb^3) ∈ B 4 := by
  obtain ⟨r,hr,d,hd⟩ := next hp
  obtain ⟨s,hs,c,hc⟩ := next hr
  obtain ⟨t,_,b,hb⟩ := next hs
  obtain ⟨a,ha⟩ := coeff0 t
  have hh := linked hd (linked hc (linked hb ha))
  refine ⟨a,b,c,d,?_⟩
  ring_nf at hh ⊢
  exact hh

theorem degree4 {p : Poly 2} (hp : p ∈ B 4) :
    ∃ a b c d e : ℂ, p - four a b c d e ∈ B 5 := by
  obtain ⟨r,hr,e,he⟩ := next hp
  obtain ⟨a,b,c,d,h⟩ := degree3 hr
  have hh := linked he h
  refine ⟨a,b,c,d,e,?_⟩
  unfold four
  ring_nf at hh ⊢
  exact hh

theorem degree3' {p : Poly 2} (hp : p ∈ B 3) :
    ∃ a b c d, p - trip a b c d ∈ B 4 := by
  obtain ⟨a,b,c,d,h⟩ := degree3 hp
  obtain ⟨b,rfl⟩ := PlaneCubic.solve (by norm_num : (3:ℂ) ≠ 0) b
  obtain ⟨c,rfl⟩ := PlaneCubic.solve (by norm_num : (3:ℂ) ≠ 0) c
  refine ⟨a,b,c,d,?_⟩
  simpa only [trip,map_mul,map_ofNat] using h

def sub (r s : Poly 2) : Coord 2 := aeval ![r,s]

theorem sub_X (r s : Poly 2) : sub r s Xb = r := by rw [sub,Xb,algvar];rfl
theorem sub_Y (r s : Poly 2) : sub r s Yb = s := by rw [sub,Yb,algvar];rfl

theorem binary_good {r s a b : Poly 2}
    (hr : r ∈ variableIdeal 2) (hs : s ∈ variableIdeal 2)
    (hx : sub r s a = Xb) (hy : sub r s b = Yb) : Good (sub r s) := by
  apply good_of_vars (g := sub a b)
  · intro i
    fin_cases i
    · exact (sub_X _ _).symm ▸ hr
    · exact (sub_Y _ _).symm ▸ hs
  intro i
  fin_cases i
  · change sub r s (sub a b Xb) = Xb
    rw [sub_X,hx]
  · change sub r s (sub a b Yb) = Yb
    rw [sub_Y,hy]

theorem flip : Good (sub Yb Xb) :=
  binary_good (mem _) (mem _) (sub_Y _ _) (sub_X _ _)

theorem shear (t : ℂ) : Good (sub Xb (Yb + C t*Xb)) := by
  refine binary_good (a := Xb) (b := Yb - C t*Xb) (mem _)
    ((variableIdeal 2).add_mem (mem _) (Ideal.mul_mem_left _ _ (mem _))) (sub_X _ _) ?_
  rw [map_sub,sub_Y,map_mul,mapC,sub_X,add_sub_cancel_right]

theorem scale {t : ℂ} (ht : t ≠ 0) : Good (sub (C t*Xb) Yb) := by
  refine binary_good (a := C t⁻¹*Xb) (b := Yb)
    (Ideal.mul_mem_left _ _ (mem _)) (mem _) ?_ (sub_Y _ _)
  rw [map_mul,mapC,sub_X,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul]

theorem act {p r s : Poly 2} {f : Coord 2} (h : p - r ∈ B k)
    (hf : Good f) (hs : f r = s) : f p - s ∈ B k := by
  rw [← hs,← map_sub]
  exact hf.1.map h
end HilbertModality.Hypersurface
