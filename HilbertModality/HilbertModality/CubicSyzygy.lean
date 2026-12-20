import HilbertModality.NetExtension

/-! The relation among the six linear multiples of the initial quadrics for (1,3,4,5). -/
noncomputable section
namespace HilbertModality.Ternary.Syzygy
open Module MvPolynomial MonomialIdeal
variable {n i : ℕ} {A : LocalModel}

abbrev Forms (n i : ℕ) := homogeneousSubmodule (Fin n) ℂ i

theorem dimension (n i : ℕ) : finrank ℂ (Forms n i) = Nat.multichoose n i := by
  let a := fun w : Lex.box n i ↦ exponent n w.val
  let v := fun w : Lex.box n i ↦ monomial (a w) (1 : ℂ)
  have he (w) : word (a w) = w.val := word_exponent _ (Lex.mem_box.mp w.property).2
  have hi : Function.Injective a := fun w u h ↦
    Subtype.ext ((he w).symm.trans ((congrArg word h).trans (he u)))
  have hl : LinearIndependent ℂ v := by
    simpa only [coe_basisMonomials,Function.comp_def,v] using
      (basisMonomials (Fin n) ℂ).linearIndependent.comp a hi
  suffices hw : Forms n i = Submodule.span ℂ (Set.range v) by
    rw [hw,finrank_span_eq_card hl,Fintype.card_coe,Lex.box_card]
  apply le_antisymm
  · intro p hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro d hd
    have hw : word d ∈ Lex.box n i := by
      refine Lex.mem_box.mpr ⟨(word_card d).trans ?_,?_⟩
      · rw [Finsupp.degree_eq_weight_one]
        exact (mem_homogeneousSubmodule _ _).mp hp (mem_support_iff.mp hd)
      · intro j hj
        obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hj
        exact b.isLt
    rw [show monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.coeff d p • monomial d 1 by rw [smul_monomial,smul_eq_mul,mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨word d,hw⟩,
      by simp only [v,a,exponent_word]⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply (mem_homogeneousSubmodule _ _).mpr
    refine isHomogeneous_monomial _ ?_
    rw [← word_card,he]
    exact (Lex.mem_box.mp w.property).1

section
variable {f : Poly n →ₐ[ℂ] A.carrier}

abbrev kernel (I : Ideal (Poly n)) (i : ℕ) : Submodule ℂ (Forms n i) :=
  LinearMap.ker (((Ideal.Quotient.mkₐ ℂ I).toLinearMap).domRestrict (Forms n i))

theorem mem (I : Ideal (Poly n)) (p : Forms n i) :
    p ∈ kernel I i ↔ p.val ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem rank_ker (hs : Function.Surjective f) (he : Ideal.map f (variableIdeal n) = maximal A)
    (i : ℕ) :
    layerRank A i + finrank ℂ (kernel (initialIdeal f he) i) = Nat.multichoose n i := by
  let l := (Ideal.Quotient.mkₐ ℂ (initialIdeal f he)).toLinearMap
  letI := finiteDimensional_forms n i
  rw [← initialIdeal_finrank hs he,← dimension,← LinearMap.range_domRestrict]
  exact (l.domRestrict (Forms n i)).finrank_range_add_finrank_ker

theorem pair {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) (h : finrank ℂ W = 2) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ 0 ∧ ∀ t : ℂ, y ≠ t • x := by
  have hn : W ≠ ⊥ := by intro he; rw [he,finrank_bot] at h; contradiction
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hh : ¬ W ≤ Submodule.span ℂ {x} := by
    intro ht
    have hle := Submodule.finrank_mono ht
    rw [h,finrank_span_singleton hn] at hle
    contradiction
  obtain ⟨y,hy,hh⟩ := Set.not_subset.mp hh
  exact ⟨x,hx,y,hy,hn,fun t ht ↦ hh (Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩)⟩

abbrev L := Forms 3 1
abbrev Q := Forms 3 2

def mult (p q : Q) : (L × L) →ₗ[ℂ] Poly 3 where
  toFun a := a.1.val * p.val - a.2.val * q.val
  map_add' _ _ := by simp [add_mul]; ring
  map_smul' _ _ := by simp [smul_mul_assoc,smul_sub]

end

section
variable {I : Ideal (Poly 3)} {p q : Q}

theorem relation (hp : p.val ∈ I) (hq : q.val ∈ I) (hd : finrank ℂ (kernel I 3) = 5) :
    ∃ a b : L, (a,b) ≠ 0 ∧ a.val * p.val = b.val * q.val := by
  have hp' (u : L) (r : Q) : u.val * r.val ∈ Forms 3 3 :=
    (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp u.property).mul
      ((mem_homogeneousSubmodule _ _).mp r.property))
  let h := (mult p q).codRestrict (Forms 3 3)
    (fun a ↦ Submodule.sub_mem _ (hp' a.1 p) (hp' a.2 q))
  let g := h.codRestrict (kernel I 3) (fun a ↦ (mem I (h a)).mpr
    (I.sub_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq)))
  letI : FiniteDimensional ℂ L := finiteDimensional_forms _ _
  letI : FiniteDimensional ℂ (Forms 3 3) := finiteDimensional_forms _ _
  have hh : LinearMap.ker g ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt (K := ℂ) (V := L × L) (V₂ := kernel I 3) (f := g) ?_
    rw [hd,finrank_prod,show finrank ℂ L = 3 by simp [L,dimension]]
    decide
  obtain ⟨⟨a,b⟩,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  exact ⟨a,b,hn,sub_eq_zero.mp (congrArg (fun u ↦ u.val.val) (LinearMap.mem_ker.mp hv))⟩

abbrev H := [1,3,4,5]

theorem data (h : HasHilbert A H) :
    ∃ (f : Poly 3 →ₐ[ℂ] A.carrier) (he : Ideal.map f (variableIdeal 3) = maximal A),
      finrank ℂ (kernel (initialIdeal f he) 2) = 2 ∧
      finrank ℂ (kernel (initialIdeal f he) 3) = 5 := by
  obtain ⟨g,hs,_,hg⟩ := h.exists_trunc_projection
  let f : Poly 3 →ₐ[ℂ] A.carrier := g.comp (Ideal.Quotient.mkₐ ℂ (cutoff H))
  have hf : Function.Surjective f := hs.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have he : Ideal.map f (variableIdeal 3) = maximal A := by
    change Ideal.map (g.toRingHom.comp (Ideal.Quotient.mk (cutoff H))) _ = _
    rw [← Ideal.map_map]
    exact hg
  refine ⟨f,he,Nat.add_left_cancel (n := 4) ?_,Nat.add_left_cancel (n := 5) ?_⟩
  · have hh := rank_ker hf he 2
    rw [h.2.2.2] at hh
    rw [show Nat.multichoose 3 2 = 4+2 by rw [Nat.multichoose_eq];decide] at hh
    exact hh
  · have hh := rank_ker hf he 3
    rw [h.2.2.2] at hh
    rw [show Nat.multichoose 3 3 = 5+5 by rw [Nat.multichoose_eq];decide] at hh
    exact hh

end

local instance : FiniteDimensional ℂ L := finiteDimensional_forms _ _

theorem basis {a b c : L} (ha : a ≠ 0) (hb : ∀ t : ℂ, b ≠ t • a)
    (hc : c ∉ Submodule.span ℂ {a,b}) : Submodule.span ℂ {c,a,b} = ⊤ := by
  have h₁ : Submodule.span ℂ {a} < Submodule.span ℂ {a,b} := by
    refine lt_of_le_not_ge (Submodule.span_mono (by simp)) fun h ↦ ?_
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (h (Submodule.subset_span (by simp : b ∈ _)))
    exact hb t ht.symm
  have h₂ : Submodule.span ℂ {a,b} < Submodule.span ℂ {c,a,b} :=
    lt_of_le_not_ge (Submodule.span_mono (by simp)) fun h ↦ hc (h (Submodule.subset_span (by simp)))
  by_contra he
  have h₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  have u := Submodule.finrank_lt_finrank_of_lt h₁
  have v := Submodule.finrank_lt_finrank_of_lt h₂
  rw [finrank_span_singleton ha] at u
  rw [finrank_top,show finrank ℂ L = 3 by simp [L,dimension]] at h₃
  omega

theorem missing (a b : L) : ∃ c, c ∉ Submodule.span ℂ {a,b} := by
  classical
  by_contra! h
  have he : Submodule.span ℂ {a,b} = ⊤ := top_unique fun c _ ↦ h c
  have hr := finrank_span_finset_le_card (R := ℂ) ({a,b} : Finset L)
  rw [Set.finrank,show (({a,b} : Finset L) : Set L) = {a,b} by ext; simp,
    he,finrank_top] at hr
  rw [show finrank ℂ L = 3 by simp [L,dimension]] at hr
  have := Finset.card_insert_le a ({b} : Finset L)
  simp only [Finset.card_singleton] at this
  omega

section
variable {f : Poly 3 →ₐ[ℂ] A.carrier} {x y z : L}

theorem gen (he : Ideal.map f (variableIdeal 3) = maximal A)
    (hb : Submodule.span ℂ {z,x,y} = ⊤) : Gen A (f x.val) (f y.val) (f z.val) := by
  have hv (u : L) : f u.val ∈ maximal A := by
    rw [← he]
    exact Ideal.mem_map_of_mem _ (by simpa using homogeneous_mem_variable_power u.property)
  refine ⟨hv x,hv y,hv z,?_⟩
  have hh : maximal A ≤ Ideal.span ({f x.val,f y.val,f z.val} : Set A.carrier) := by
    rw [← he,variableIdeal,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    let u : L := ⟨MvPolynomial.X i,isHomogeneous_X ℂ i⟩
    have hu : u ∈ Submodule.span ℂ {z,x,y} := by rw [hb];exact Submodule.mem_top
    obtain ⟨a,v,hv,ha⟩ := Submodule.mem_span_insert.mp hu
    obtain ⟨b,c,rfl⟩ := Submodule.mem_span_pair.mp hv
    change f u.val ∈ _
    rw [ha]
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul]
    apply Ideal.add_mem
    · exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (by simp))
    · exact Ideal.add_mem _ (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (by simp)))
        (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (by simp)))
  intro u hu
  obtain ⟨a,w,hw,rfl⟩ := Ideal.mem_span_insert.mp (hh hu)
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨a,b,c,add_assoc _ _ _⟩

end

variable {f : Poly 3 →ₐ[ℂ] A.carrier} {a b r : L}

theorem different (ha : a ≠ 0) (hb : ∀ t : ℂ, b ≠ t • a) (r : L) :
    (∀ t : ℂ, a ≠ t • r) ∨ ∀ t : ℂ, b ≠ t • r := by
  by_contra! h
  obtain ⟨⟨u,hu⟩,v,hv⟩ := h
  have hn : u ≠ 0 := fun he ↦ ha (by rw [hu,he,zero_smul])
  exact hb (v/u) (by rw [hu,hv,smul_smul,div_mul_cancel₀ _ hn])

def Shape (A : LocalModel) :=
  ∃ x y z, Gen A x y z ∧ x*z ∈ maximal A ^ 3 ∧
    (y*z ∈ maximal A ^ 3 ∨ z*z ∈ maximal A ^ 3)

theorem shape (he : Ideal.map f (variableIdeal 3) = maximal A)
    (ha : a ≠ 0) (hb : ∀ t : ℂ, b ≠ t • a) (hr : r ≠ 0)
    (hu : a.val * r.val ∈ initialIdeal f he)
    (hv : b.val * r.val ∈ initialIdeal f he) : Shape A := by
  have hm (l : L) (h : l.val * r.val ∈ initialIdeal f he) :
      f l.val * f r.val ∈ maximal A ^ 3 := by
    rw [← map_mul]
    exact (mem_initialIdeal_iff he (i := 1+1)
      (((mem_homogeneousSubmodule _ _).mp l.property).mul
        ((mem_homogeneousSubmodule _ _).mp r.property))).mp h
  by_cases hc : r ∈ Submodule.span ℂ {a,b}
  · have hh : r.val * r.val ∈ initialIdeal f he := by
      obtain ⟨u,v,h⟩ := Submodule.mem_span_pair.mp hc
      nth_rw 1 [← h]
      simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,add_mul,smul_mul_assoc]
      exact Ideal.add_mem _ (Submodule.smul_of_tower_mem _ _ hu)
        (Submodule.smul_of_tower_mem _ _ hv)
    obtain ⟨l,hl,hd⟩ : ∃ l : L, (∀ t : ℂ, l ≠ t • r) ∧
        l.val * r.val ∈ initialIdeal f he := by
      rcases different ha hb r with h|h
      · exact ⟨a,h,hu⟩
      · exact ⟨b,h,hv⟩
    obtain ⟨c,hc⟩ := missing r l
    exact ⟨_,_,_,(gen he (basis hr hl hc)).swap.flip,hm l hd,.inr (hm r hh)⟩
  exact ⟨_,_,_,gen he (basis ha hb hc),hm a hu,.inl (hm b hv)⟩
end HilbertModality.Ternary.Syzygy
