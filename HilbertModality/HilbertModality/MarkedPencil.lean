import HilbertModality.FourScalarActive

/-! Derivations preserving a marked ternary pencil and its residual covector. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {D : ℂ →+ ℂ}
local notation (name := phiUFLine) "φ" => algebraMap ℂ A.carrier

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def Stable (Q T : Mat) :=
  ∀ D : ℂ →+ ℂ, Leibniz D → ∃ α β γ δ : ℂ,
    (∀ i j, D (Q i j) = α*Q i j+β*T i j) ∧ (∀ i j, D (T i j) = γ*Q i j+δ*T i j)

def Steady (Q T : Mat) (D : ℂ →+ ℂ) :=
  ∃ α γ δ : ℂ, (∀ i j, D (Q i j) = α*Q i j) ∧ (∀ i j, D (T i j) = γ*Q i j+δ*T i j)

def FittedPair (Q T : Mat) (a : Vec 3) (D : ℂ →+ ℂ) :=
  Steady Q T D ∧ ∃ (b : ℂ) (u : Vec 3), ∀ i, D (a i) = b*a i + Q.mulVecLin u i

theorem tangent_cone {p q r b c : ℂ} (hD : Leibniz D) (_hp : p ≠ 0) (h : p*r = q*q)
    (h₁ : D (D p) = b*p+c*D p) (h₂ : D (D q) = b*q+c*D q)
    (h₃ : D (D r) = b*r+c*D r) : p*D q = D p*q := by
  have hd := congrArg D h
  have he := congrArg D hd
  simp only [hD p r,hD q q,map_add,hD (D p) r,hD p (D r),hD (D q) q,hD q (D q),
    h₁,h₂,h₃] at he hd
  have hf : D p*D r = D q*D q := by linear_combination he/2 - b*h - c*hd/2
  have hg : (p*D q-D p*q)^2 = 0 := by
    linear_combination p*D p*hd - p^2*hf - (D p)^2*h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hg)

variable {Q T : Mat} {a : Vec 3}

theorem single (Q : Mat) (i : Fin 3) : Q.col i ∈ LinearMap.range Q.mulVecLin :=
  ⟨Pi.single i 1,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]⟩

theorem rankOne (hQ : Q ≠ 0) (hs : ∀ i j, Q i j = Q j i)
    (hk : finrank ℂ (LinearMap.range Q.mulVecLin) ≤ 1) :
    ∃ i, Q i i ≠ 0 ∧ ∀ j k, Q i i*Q j k = Q i j*Q i k := by
  have h : ∃ j, Q.col j ≠ 0 := by
    by_contra! hh
    exact hQ (Matrix.ext fun i j ↦ congrFun (hh j) i)
  obtain ⟨i,hi⟩ := h
  let V := LinearMap.range Q.mulVecLin
  let u : V := ⟨Q.col i,single Q i⟩
  have hu : u ≠ 0 := fun h ↦ hi (congrArg Subtype.val h)
  have hp : 0 < finrank ℂ V := finrank_pos_iff_exists_ne_zero.mpr ⟨u,hu⟩
  have he : finrank ℂ V = 1 := le_antisymm hk hp
  have hl (j) : ∃ c : ℂ, ∀ k, Q k j = c*Q k i := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one he hu ⟨Q.col j,single Q j⟩
    exact ⟨c,fun k ↦ (congrFun (congrArg Subtype.val hc) k).symm⟩
  refine ⟨i,?_,?_⟩
  · intro hh
    apply hi
    ext j
    obtain ⟨c,hc⟩ := hl j
    change Q j i = 0
    rw [hs,hc,hh,mul_zero]
  intro j k
  obtain ⟨c,hc⟩ := hl k
  rw [hc,hc i,hs j]
  ring

theorem Stable.line (h : Stable Q T) (hQ : Q ≠ 0) (hs : ∀ i j, Q i j = Q j i)
    (hk : finrank ℂ (LinearMap.range Q.mulVecLin) ≤ 1) (hD : Leibniz D) :
    Steady Q T D := by
  obtain ⟨α,β,γ,δ,hq,ht⟩ := h D hD
  by_cases hb : β = 0
  · exact ⟨α,γ,δ,by simp [hq,hb],ht⟩
  let c := α+δ+D β/β
  let b := D α+β*γ-α*(δ+D β/β)
  have hh (i j) : D (D (Q i j)) = b*Q i j+c*D (Q i j) := by
    rw [hq,map_add,hD α _,hD β _,hq,ht]
    unfold b c
    field_simp
    ring
  obtain ⟨i,hi,he⟩ := rankOne hQ hs hk
  have hf (j) := tangent_cone hD hi (he j j) (hh i i) (hh i j) (hh j j)
  refine ⟨D (Q i i)/Q i i,γ,δ,?_,ht⟩
  intro j k
  have hd := congrArg D (he j k)
  rw [hD _ _,hD _ _] at hd
  field_simp
  apply mul_left_cancel₀ hi
  linear_combination Q i i*hd + Q i k*hf j + Q i j*hf k - 2*D (Q i i)*he j k

theorem Stable.some (h : Stable Q T) {E : ℂ →+ ℂ} (hD : Leibniz D) (hE : Leibniz E) :
    ∃ b c : ℂ, (b ≠ 0 ∨ c ≠ 0) ∧ Steady Q T (b • D+c • E) := by
  obtain ⟨α,β,γ,δ,hq,ht⟩ := h D hD
  by_cases hb : β = 0
  · exact ⟨1,0,.inl one_ne_zero,α,γ,δ,by simp [hq,hb],by simpa⟩
  obtain ⟨a,b,c,d,hq',ht'⟩ := h E hE
  refine ⟨-b,β,.inr hb,-b*α+β*a,-b*γ+β*c,-b*δ+β*d,?_,?_⟩
  · intro i j
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul,hq,hq']
    ring
  intro i j
  simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul,ht,ht']
  ring

def room (Q : Mat) (a : Vec 3) :=
  LinearMap.range Q.mulVecLin ⊔ Submodule.span ℂ {a}

theorem fit (h : Steady Q T D) (ha : D ∘ a ∈ room Q a) : FittedPair Q T a D := by
  obtain ⟨_,⟨u,rfl⟩,_,hb,he⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨h,b,u,fun i ↦ ?_⟩
  exact (congrFun he i).symm.trans (add_comm _ _)

theorem Steady.fit (h : Steady Q T D) (hD : Leibniz D) (ha : a ∈ LinearMap.range Q.mulVecLin) :
    FittedPair Q T a D := by
  apply Tail.fit h
  apply (show LinearMap.range Q.mulVecLin ≤ room Q a from le_sup_left)
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨α,_,_,hq,_⟩ := h
  refine ⟨fun i ↦ α*u i+D (u i),?_⟩
  ext i
  simp only [Function.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    map_sum,hD _ _,hq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros;ring

theorem dependent (U : Submodule ℂ (Vec 3)) (h : 2 ≤ finrank ℂ U) (v w : Vec 3) :
    ∃ b c : ℂ, (b ≠ 0 ∨ c ≠ 0) ∧ b • v+c • w ∈ U := by
  by_cases hv : v ∈ U
  · exact ⟨1,0,.inl one_ne_zero,by simpa⟩
  have hu : U.mkQ v ≠ 0 := fun he ↦ hv ((Submodule.Quotient.mk_eq_zero U).mp he)
  have hp : 0 < finrank ℂ (Vec 3 ⧸ U) := finrank_pos_iff_exists_ne_zero.mpr ⟨U.mkQ v,hu⟩
  have he := U.finrank_quotient_add_finrank
  rw [show finrank ℂ (Vec 3) = 3 by simp [Vec]] at he
  have hh : finrank ℂ (Vec 3 ⧸ U) = 1 := by omega
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hh hu (U.mkQ w)
  refine ⟨-c,1,.inr one_ne_zero,(Submodule.Quotient.mk_eq_zero U).mp ?_⟩
  change U.mkQ _ = 0
  rw [map_add,map_smul,map_smul,neg_smul,hc,one_smul,neg_add_cancel]

theorem Stable.select (h : Stable Q T) (hQ : Q ≠ 0) (hs : ∀ i j, Q i j = Q j i)
    (a : Vec 3) {E : ℂ →+ ℂ} (hD : Leibniz D) (hE : Leibniz E) :
    ∃ b c : ℂ, (b ≠ 0 ∨ c ≠ 0) ∧ FittedPair Q T a (b • D+c • E) := by
  obtain ⟨u,v,hu,hv⟩ := h.some hD hE
  by_cases ha : a ∈ LinearMap.range Q.mulVecLin
  · exact ⟨u,v,hu,hv.fit (hD.linear hE _ _) ha⟩
  by_cases hr : room Q a = ⊤
  · exact ⟨u,v,hu,fit hv (by rw [hr];trivial)⟩
  have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hr)
  rw [finrank_top,show finrank ℂ (Vec 3) = 3 by simp [Vec]] at h₁
  have h₂ : LinearMap.range Q.mulVecLin < room Q a :=
    lt_of_le_not_ge le_sup_left fun he ↦ ha (he (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton _))))
  have h₃ := Submodule.finrank_lt_finrank_of_lt h₂
  have h₄ : 0 < finrank ℂ (LinearMap.range Q.mulVecLin) := by
    by_contra! he
    have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    apply hQ
    ext i j
    exact congrFun (show Q.col j = 0 from by
      have hh := single Q j
      rwa [hz,Submodule.mem_bot] at hh) i
  have hx : 2 ≤ finrank ℂ (room Q a) := Nat.le_trans (Nat.succ_le_succ h₄) h₃
  obtain ⟨b,c,hc,hb⟩ := dependent (room Q a) hx (D ∘ a) (E ∘ a)
  exact ⟨b,c,hc,fit (h.line hQ hs (by omega) (hD.linear hE _ _)) hb⟩
end HilbertModality.Quartet.Tail
