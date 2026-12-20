import HilbertModality.CubicSyzygy
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! A linear syzygy forces a common linear factor in the two initial relations. -/
noncomputable section
namespace HilbertModality.Ternary.Syzygy
open Module MvPolynomial MonomialIdeal
variable {A : LocalModel}

section
variable {a b : L} {p q : Q}

theorem unit {u : Poly 3} (hu : u ≠ 0) (h : u.totalDegree = 0) : IsUnit u := by
  obtain ⟨c,hc⟩ : ∃ c : ℂ, u = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp h⟩
  rw [hc] at hu ⊢
  exact (isUnit_iff_ne_zero.mpr (fun hz ↦ hu (by rw [hz,map_zero]))).map C

theorem prime (ha : a.val ≠ 0) : Prime a.val := by
  have hd := ((mem_homogeneousSubmodule _ _).mp a.property).totalDegree ha
  apply Irreducible.prime
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h
    have hh := totalDegree_mul_of_isDomain ha (u⁻¹).ne_zero
    rw [← hu,Units.mul_inv,totalDegree_one] at hh
    rw [← hu] at hd
    omega
  intro x y h
  have hx : x ≠ 0 := fun he ↦ ha (by rw [h,he,zero_mul])
  have hy : y ≠ 0 := fun he ↦ ha (by rw [h,he,mul_zero])
  rw [h,totalDegree_mul_of_isDomain hx hy] at hd
  by_cases h₁ : x.totalDegree = 0
  · exact .inl (unit hx h₁)
  exact .inr (unit hy (by omega))

theorem not_dvd (ha : a.val ≠ 0) (hb : ∀ t : ℂ, b ≠ t • a) : ¬a.val ∣ b.val := by
  rintro ⟨u,hu⟩
  have hn : b.val ≠ 0 := fun h ↦ hb 0 (Subtype.ext (by simpa using h))
  have hv : u ≠ 0 := by intro h;apply hn;rw [hu,h,mul_zero]
  have hd := ((mem_homogeneousSubmodule _ _).mp b.property).totalDegree hn
  rw [hu,totalDegree_mul_of_isDomain ha hv,
    ((mem_homogeneousSubmodule _ _).mp a.property).totalDegree ha] at hd
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show totalDegree u = 0 by omega)
  refine hb (MvPolynomial.coeff 0 u) (Subtype.ext ?_)
  rw [hu,Submodule.coe_smul_of_tower,Algebra.smul_def,mul_comm]
  exact congrArg (· * a.val) hc

end

section
variable {a b : L} {p q : Q}

theorem factor (ha : a.val ≠ 0) (hq : q.val ≠ 0) (h : a.val ∣ q.val) :
    ∃ r : L, q.val = a.val * r.val := by
  obtain ⟨u,hu⟩ := h
  have hv : u ≠ 0 := fun he ↦ hq (by rw [hu,he,mul_zero])
  have ht := (mem_homogeneousSubmodule _ _).mp a.property
  have hd := ((mem_homogeneousSubmodule _ _).mp q.property).totalDegree hq
  rw [hu,totalDegree_mul_of_isDomain ha hv,ht.totalDegree ha] at hd
  have hr := sum_homogeneousComponent u
  rw [show totalDegree u = 1 by omega] at hr
  have hh : homogeneousComponent 2 q.val = q.val :=
    (homogeneousComponent_of_mem q.property).trans (if_pos rfl)
  rw [hu] at hh
  conv_lhs at hh => rw [← hr,Finset.sum_range_succ,Finset.sum_range_one,mul_add,map_add]
  rw [homogeneousComponent_of_mem (ht.mul (homogeneousComponent_isHomogeneous 0 u)),
    if_neg (by decide),zero_add,homogeneousComponent_of_mem
      (ht.mul (homogeneousComponent_isHomogeneous 1 u)),if_pos rfl] at hh
  exact ⟨⟨_,homogeneousComponent_mem 1 u⟩,hu.trans hh.symm⟩

theorem common (hp : p ≠ 0) (hq : ∀ t : ℂ, q ≠ t • p) (hn : (a,b) ≠ 0)
    (he : a.val*p.val = b.val*q.val) :
    a ≠ 0 ∧ (∀ t : ℂ, b ≠ t • a) ∧ ∃ r : L, r ≠ 0 ∧
      q.val = a.val*r.val ∧ p.val = b.val*r.val := by
  have h₁ : q.val ≠ 0 := fun h ↦ hq 0 (Subtype.ext (by simpa using h))
  have h₂ : p.val ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have ha : a.val ≠ 0 := by
    intro h
    rw [h,zero_mul,eq_comm] at he
    exact hn (Prod.ext (Subtype.ext h) (Subtype.ext ((mul_eq_zero.mp he).resolve_right h₁)))
  have hb (t : ℂ) : b ≠ t • a := by
    intro h
    rw [h,Submodule.coe_smul_of_tower,smul_mul_assoc,← mul_smul_comm] at he
    have hpq : p.val = t • q.val := mul_left_cancel₀ ha he
    have ht : t ≠ 0 := fun h ↦ h₂ (by rw [hpq,h,zero_smul])
    exact hq t⁻¹ (Subtype.ext (by rw [Submodule.coe_smul_of_tower,hpq,inv_smul_smul₀ ht]))
  obtain ⟨r,hr⟩ := factor ha h₁ (((prime ha).dvd_or_dvd (show a.val ∣ b.val*q.val from
    ⟨p.val,he.symm⟩)).resolve_left (not_dvd ha hb))
  refine ⟨fun h ↦ ha (congrArg Subtype.val h),hb,r,?_,hr,?_⟩
  · intro h
    apply h₁
    rw [hr,h,Submodule.coe_zero,mul_zero]
  apply mul_left_cancel₀ ha
  rw [he,hr,mul_left_comm]

end

theorem initial (h : HasHilbert A H) : Shape A := by
  obtain ⟨f,he,hd,ht⟩ := data h
  let I := initialIdeal f he
  letI : FiniteDimensional ℂ Q := finiteDimensional_forms _ _
  obtain ⟨p,hp,q,hq,hn,hb⟩ := pair _ hd
  have hu := (mem I p).mp hp
  have hv := (mem I q).mp hq
  obtain ⟨a,b,ha,hl⟩ := relation hu hv ht
  obtain ⟨ha,hb,r,hr,hf,hg⟩ := common hn hb ha hl
  exact shape he ha hb hr (hf ▸ hv) (hg ▸ hu)
end HilbertModality.Ternary.Syzygy
