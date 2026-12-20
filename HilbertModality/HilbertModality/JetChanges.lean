import HilbertModality.CubicHyperplane

/-! Coordinate changes of finite jets and adjoining a square. -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial
variable {n m e k : ℕ}

abbrev M (n k : ℕ) := variableIdeal n ^ k
abbrev Coord (n : ℕ) := Poly n →ₐ[ℂ] Poly n
abbrev var (i : Fin n) : Poly n := MvPolynomial.X i

theorem mem (i : Fin n) : var i ∈ variableIdeal n := Ideal.subset_span ⟨i,rfl⟩

theorem lower {x : Poly n} (h : x ∈ M n k) (he : e ≤ k) : x ∈ M n e :=
  Ideal.pow_le_pow_right he h

theorem times {x y : Poly n} (h : x ∈ M n k) (g : y ∈ M n e) :
    x*y ∈ M n (k+e) := by
  rw [M,pow_add]
  exact Ideal.mul_mem_mul h g

def Pointed (f : Poly n →ₐ[ℂ] Poly m) := ∀ i, f (var i) ∈ variableIdeal m

theorem Pointed.send {f : Poly n →ₐ[ℂ] Poly m} (h : Pointed f)
    {x : Poly n} (hx : x ∈ variableIdeal n) : f x ∈ variableIdeal m := by
  have hh : variableIdeal n ≤ Ideal.comap f (variableIdeal m) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hh hx

theorem Pointed.map {f : Poly n →ₐ[ℂ] Poly m} (h : Pointed f)
    {x : Poly n} (hx : x ∈ M n k) : f x ∈ M m k := by
  have he : Ideal.map f (variableIdeal n) ≤ variableIdeal m :=
    Ideal.map_le_iff_le_comap.mpr (fun _ ↦ h.send)
  have ht : Ideal.map f (M n k) ≤ M m k := by
    rw [M,Ideal.map_pow]
    exact pow_le_pow_left' he _
  exact ht (Ideal.mem_map_of_mem f hx)

def Near (f : Coord n) := ∀ i, f (var i) - var i ∈ M n 2

theorem Near.pointed {f : Coord n} (h : Near f) : Pointed f := by
  intro i
  have hi : f (var i) - var i ∈ variableIdeal n := by
    simpa [M] using lower (h i) (show 1 ≤ 2 by decide)
  simpa using (variableIdeal n).add_mem hi (mem i)

section
variable {f : Coord n} {p : Poly n}

theorem Near.diff (h : Near f) (p : Poly n) : f p - p ∈ M n 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact (M n 2).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,show f p * f (MvPolynomial.X i) - p * MvPolynomial.X i =
      f p * (f (var i) - var i) + (f p - p) * var i by unfold var;ring]
    exact (M n 2).add_mem (Ideal.mul_mem_left _ _ (h i)) (Ideal.mul_mem_right _ _ hp)

theorem Near.raise (h : Near f) (hp : p ∈ M n k) : f p - p ∈ M n (k+1) := by
  induction k generalizing p with
  | zero => exact lower (h.diff p) (by decide)
  | succ k ih =>
    rw [M,pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      rw [map_mul,show f x * f y - x*y = (f x - x)*f y + x*(f y - y) by ring]
      have hf : f y ∈ M n 1 := by rw [M,pow_one];exact h.pointed.send hy
      exact (M n _).add_mem (times (ih hx) hf) (times (k := k) hx (h.diff y))
    intro x y hx hy
    rw [map_add,add_sub_add_comm]
    exact (M n _).add_mem hx hy

theorem Near.approx (h : Near f) (p : Poly n) (k : ℕ) : ∃ q, f q - p ∈ M n k := by
  induction k with
  | zero => exact ⟨0,by simp [M,Ideal.one_eq_top]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q - (f q - p),?_⟩
    rw [map_sub,show f q - f (f q - p) - p = -(f (f q - p) - (f q - p)) by abel]
    exact (M n _).neg_mem (h.raise hq)

end

def Good (f : Coord n) : Prop :=
  Pointed f ∧ (Near f ∨ ∃ g : Coord n, ∀ p, f (g p) = p)

theorem Near.good {f : Coord n} (h : Near f) : Good f := ⟨h.pointed,.inl h⟩

theorem Good.approx {f : Coord n} (h : Good f) (p : Poly n) (k : ℕ) :
    ∃ q, f q - p ∈ M n k := by
  rcases h.2 with h|⟨g,hg⟩
  · exact h.approx p k
  exact ⟨g p,by rw [hg,sub_self];exact Ideal.zero_mem _⟩

/-- Coordinate changes of jets through degree e, in either direction. -/
inductive Same (e : ℕ) : Poly n → Poly n → Prop where
  | step {p q : Poly n} (f : Coord n) (hf : Good f)
      (h : f p - q ∈ M n (e+1)) : Same e p q
  | symm {p q} : Same e p q → Same e q p
  | trans {p q r} : Same e p q → Same e q r → Same e p r

section
variable {p q : Poly n}

theorem same (h : p - q ∈ M n (e+1)) : Same e p q :=
  .step (AlgHom.id ℂ _) (Near.good (by intro i; simp [M])) h

theorem Same.refl (p : Poly n) : Same e p p := same (by simp [M])

theorem Same.map (p : Poly n) {f : Coord n} (h : Good f) : Same e p (f p) :=
  .step f h (by simp [M])

end

section
open PlaneCubic (proj)
variable {H : HF}

theorem Good.induced {f : Coord (embDim H)} (h : Good f) :
    ∃ b : Trunc H ≃ₐ[ℂ] Trunc H, ∀ p, b (proj H p) = proj H (f p) := by
  let s := (proj H).comp f
  have hv (i : Fin (embDim H)) : s (var i) ∈ plusIdeal H :=
    Ideal.mem_map_of_mem _ (h.1 i)
  obtain ⟨a,_,ha⟩ := exists_trunc_hom (plusIdeal H) (plusIdeal_nilpotent H)
    (fun i ↦ s (var i)) hv
  have he : a.comp (proj H) = s := MvPolynomial.algHom_ext ha
  have hp (p) : a (proj H p) = proj H (f p) := DFunLike.congr_fun he p
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) y
    obtain ⟨q,hq⟩ := h.approx p (lastDegree H + 1)
    refine ⟨proj H q,?_⟩
    rw [hp]
    exact Ideal.Quotient.eq.mpr hq
  have ht := finiteDimensional_trunc H
  have hi : Function.Injective a :=
    (LinearMap.injective_iff_surjective (f := a.toLinearMap)).mpr hs
  exact ⟨AlgEquiv.ofBijective a ⟨hi,hs⟩,hp⟩

theorem Same.trunc {p q : Poly (embDim H)} (h : Same (lastDegree H) p q) :
    ∃ b : Trunc H ≃ₐ[ℂ] Trunc H, b (proj H p) = proj H q := by
  induction h with
  | step f hf h =>
    obtain ⟨b,hb⟩ := hf.induced (H := H)
    exact ⟨b,(hb _).trans (Ideal.Quotient.eq.mpr h)⟩
  | symm _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b.symm,by rw [← hb,b.symm_apply_apply]⟩
  | trans _ _ ih ig =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ig
    exact ⟨b.trans c,by rw [AlgEquiv.trans_apply,hb,hc]⟩

end

section
variable {p q : Poly n}

def up (n : ℕ) : Poly n →ₐ[ℂ] Poly (n+1) := rename Fin.succ
def head (n : ℕ) : Poly (n+1) := var 0
def adjoin (p : Poly n) := (head n)^2 + up n p

theorem up_var (i : Fin n) : up n (var i) = var i.succ := rename_X _ _
theorem up_mem : Pointed (up n) := fun i ↦ (up_var i).symm ▸ mem i.succ

def extend (p : Poly (n+1)) (f : Poly n →ₐ[ℂ] Poly (n+1)) : Coord (n+1) :=
  aeval (Fin.cases p (fun i ↦ f (var i)))

theorem extend_head (p : Poly (n+1)) (f : Poly n →ₐ[ℂ] Poly (n+1)) :
    extend p f (head n) = p := by simp [extend,head,var]

theorem extend_var (p : Poly (n+1)) (f : Poly n →ₐ[ℂ] Poly (n+1)) (i : Fin n) :
    extend p f (var i.succ) = f (var i) := by simp [extend,var]

theorem extend_up (p : Poly (n+1)) (f : Poly n →ₐ[ℂ] Poly (n+1)) (q : Poly n) :
    extend p f (up n q) = f q := by
  have h : (extend p f).comp (up n) = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show MvPolynomial.X i = var i from rfl,up_var,extend_var]
  exact DFunLike.congr_fun h q

def push (f : Coord n) := extend (head n) ((up n).comp f)

theorem push_up (f : Coord n) (p : Poly n) : push f (up n p) = up n (f p) :=
  extend_up _ _ _

theorem push_head (f : Coord n) : push f (head n) = head n := extend_head _ _

end

theorem Good.pushable {f : Coord n} (h : Good f) : Good (push f) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rw [show var (0 : Fin (n+1)) = head n from rfl,push_head]; exact mem _
    | succ i => rw [← up_var,push_up]; exact up_mem.send (h.1 i)
  rcases h.2 with hh|⟨g,hg⟩
  · left
    intro i
    cases i using Fin.cases with
    | zero => rw [show var (0 : Fin (n+1)) = head n from rfl,push_head,sub_self]
              exact Ideal.zero_mem _
    | succ i => rw [← up_var,push_up,← map_sub];exact up_mem.map (hh i)
  right
  have he : (push f).comp (push g) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change push f (push g (var i)) = var i
    cases i using Fin.cases with
    | zero => rw [show var (0 : Fin (n+1)) = head n from rfl,push_head,push_head]
    | succ i => rw [← up_var,push_up,push_up,hg]
  exact ⟨push g,fun p ↦ DFunLike.congr_fun he p⟩

theorem Same.add_square {p q : Poly n} (h : Same e p q) : Same e (adjoin p) (adjoin q) := by
  induction h with
  | step f hf h =>
    refine .step _ hf.pushable ?_
    rw [adjoin,adjoin,map_add,map_pow,push_head,push_up,add_sub_add_left_eq_sub,← map_sub]
    exact up_mem.map h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
end HilbertModality.Hypersurface
