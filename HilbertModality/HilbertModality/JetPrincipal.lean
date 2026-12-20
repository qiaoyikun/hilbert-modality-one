import HilbertModality.JetSplitting

/-! The principal ideal test and modality bounds from coordinate normal forms. -/
noncomputable section
namespace HilbertModality.Hypersurface
open Module MvPolynomial
variable {n e k : ℕ}

section
variable {p q : Poly n} {d : ℕ}

set_option maxHeartbeats 600000 in
theorem initial_mul (hp : p ∈ M n d) (hq : q ∈ M n k)
    (h : p*q ∈ M n (d+k+1)) :
    homogeneousComponent d p * homogeneousComponent k q = 0 := by
  let a := homogeneousComponent d p
  let b := homogeneousComponent k q
  have ha : a ∈ M n d := homogeneous_mem_variable_power (homogeneousComponent_mem d p)
  have haa : a ∈ homogeneousSubmodule (Fin n) ℂ d := homogeneousComponent_mem d p
  have hbb : b ∈ homogeneousSubmodule (Fin n) ℂ k := homogeneousComponent_mem k q
  have hab : a*b ∈ homogeneousSubmodule (Fin n) ℂ (d+k) :=
    (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp haa).mul
      ((mem_homogeneousSubmodule _ _).mp hbb))
  have ht : a*b ∈ M n (d+k+1) := by
    rw [show a*b = p*q - a*(q-b) - (p-a)*q by ring]
    have h₁ : a*(q-b) ∈ M n (d+k+1) :=
      times (k := d) (e := k+1) ha (remainder_mem_variable_power hq)
    have h₂ : (p-a)*q ∈ M n (d+k+1) := by
      rw [show d+k+1 = d+1+k by omega]
      exact times (k := d+1) (e := k) (remainder_mem_variable_power hp) hq
    exact (M n (d+k+1)).sub_mem ((M n (d+k+1)).sub_mem h h₁) h₂
  have hz := component_zero_of_mem_variable_power ht (Nat.lt_succ_self _)
  rwa [homogeneousComponent_of_mem hab,if_pos rfl] at hz

theorem cancel (hp : p ∈ M n d) (hn : p ∉ M n (d+1))
    (h : p*q ∈ M n (d+k)) : q ∈ M n k := by
  induction k with
  | zero => simp [M,Ideal.one_eq_top]
  | succ k ih =>
    have hq := ih (lower h (by omega))
    have hh := initial_mul hp hq h
    have hne : homogeneousComponent d p ≠ 0 := by
      intro he
      apply hn
      simpa only [he,sub_zero] using remainder_mem_variable_power hp
    have he := (mul_eq_zero.mp hh).resolve_left hne
    simpa only [he,sub_zero] using remainder_mem_variable_power hq

end

section
open PlaneCubic (proj)

abbrev QuotientJet (n k : ℕ) := Poly n ⧸ M n k

theorem dimension {H : HF} {p : Poly (embDim H)} (hp : p ∈ M (embDim H) e)
    (hn : p ∉ M (embDim H) (e+1)) (hd : lastDegree H + 1 = e+k) :
    finrank ℂ (QuotientJet (embDim H) k) ≤
      finrank ℂ ((Ideal.span {proj H p} : Ideal (Trunc H)).restrictScalars ℂ) := by
  have ht := finiteDimensional_trunc H
  let b := (Ideal.Quotient.mkₐ ℂ (M (embDim H) k)).toLinearMap
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective b
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ (M (embDim H) k)))
  let a := (proj H).toLinearMap.comp ((LinearMap.mul ℂ _ p).comp s)
  have he (x) : a x = proj H (p*s x) := rfl
  have hi : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    rw [he] at hx
    have h : p*s x ∈ M (embDim H) (e+k) := by
      rw [← hd]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx
    refine (DFunLike.congr_fun hs x).symm.trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (cancel hp hn h)
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  rw [he,map_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

end

section
open PlaneCubic (proj power layers kernel_rank)
variable {H : HF} {A : LocalModel}

set_option synthInstance.maxHeartbeats 80000 in
theorem principal {f : Trunc H →ₐ[ℂ] A.carrier} (h : HasHilbert A H)
    (hs : Function.Surjective f) (hk : RingHom.ker f ≤ plusIdeal H ^ 2)
    (hm : Ideal.map f (plusIdeal H) = maximal A) (hd : lastDegree H + 1 = 2+k)
    (hr : finrank ℂ (Trunc H) = H.sum + finrank ℂ (QuotientJet (embDim H) k))
    (hl : finrank ℂ (power H 3) + H.sum < finrank ℂ (Trunc H) + (H.drop 3).sum) :
    ∃ p ∈ M (embDim H) 2, p ∉ M (embDim H) 3 ∧ RingHom.ker f = Ideal.span {proj H p} := by
  have ht := finiteDimensional_trunc H
  have hK := kernel_rank h hs
  have hlt : ¬RingHom.ker f ≤ plusIdeal H ^ 3 := by
    intro he
    have hb := layers h hs hm 3
    have hh : LinearMap.ker f.toLinearMap ≤ power H 3 := he
    rw [inf_eq_right.mpr hh] at hb
    omega
  obtain ⟨x,hx,hxx⟩ := Set.not_subset.mp hlt
  have hy := hk hx
  rw [plusIdeal,← Ideal.map_pow] at hy
  obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Ideal.Quotient.mk_surjective (I := cutoff H))).mp hy
  have hn : p ∉ M (embDim H) 3 := by
    intro hz
    apply hxx
    rw [plusIdeal,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hz
  refine ⟨p,hp,hn,?_⟩
  let I : Ideal (Trunc H) := Ideal.span {proj H p}
  have le : I ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have he : I.restrictScalars ℂ = LinearMap.ker f.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have hle : I.restrictScalars ℂ ≤ LinearMap.ker f.toLinearMap := le
    apply le_antisymm (Submodule.finrank_mono hle)
    rw [show finrank ℂ (LinearMap.ker f.toLinearMap) = finrank ℂ (QuotientJet (embDim H) k)
      from Nat.add_left_cancel (hK.trans hr)]
    exact dimension (H := H) hp hn hd
  exact Ideal.ext fun z ↦ Iff.symm (SetLike.ext_iff.mp he z)

end

/-- Finitely many affine lines in coefficient space meet all the indicated
coordinate orbits of jets through degree e. -/
def Lines (n e : ℕ) (P : Poly n → Prop) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (p q : σ → Poly n),
    ∀ x, P x → ∃ (i : σ) (u : ℂ), Same e x (p i + u • q i)

section
variable {P Q : Poly n → Prop}

theorem Lines.weaken (h : Lines n e P) (f : ∀ x, Q x → P x) : Lines n e Q := by
  obtain ⟨σ,hs,p,q,h⟩ := h
  exact ⟨σ,hs,p,q,fun x hx ↦ h x (f x hx)⟩

theorem Lines.union (h : Lines n e P) (g : Lines n e Q) :
    Lines n e (fun x ↦ P x ∨ Q x) := by
  obtain ⟨σ,hs,p,q,h⟩ := h
  obtain ⟨τ,ht,r,s,g⟩ := g
  refine ⟨σ ⊕ τ,inferInstance,Sum.elim p r,Sum.elim q s,fun x hx ↦ ?_⟩
  rcases hx with hx|hx
  · obtain ⟨i,u,hi⟩ := h x hx
    exact ⟨.inl i,u,hi⟩
  obtain ⟨i,u,hi⟩ := g x hx
  exact ⟨.inr i,u,hi⟩

def ofOrder (n k : ℕ) (p : Poly n) : Prop := p ∈ M n k ∧ p ∉ M n (k+1)

theorem Lines.square (he : 2 ≤ e) (h : Lines n e (· ∈ M n 2)) :
    Lines (n+1) e (ofOrder (n+1) 2) := by
  obtain ⟨σ,hs,p,q,h⟩ := h
  refine ⟨σ,hs,fun i ↦ adjoin (p i),fun i ↦ up n (q i),?_⟩
  rintro x ⟨hx,hn⟩
  obtain ⟨a,ha,hh⟩ := split_square he hx hn
  obtain ⟨i,u,hi⟩ := h a ha
  refine ⟨i,u,?_⟩
  have ht := hh.trans hi.add_square
  simpa only [adjoin,map_add,map_smul,add_assoc] using ht

theorem Lines.step (he : 2 ≤ e) (h : Lines n e (· ∈ M n 2))
    (g : Lines (n+1) e (· ∈ M (n+1) 3)) : Lines (n+1) e (· ∈ M (n+1) 2) :=
  ((h.square he).union g).weaken fun _ hp ↦ or_iff_not_imp_right.mpr fun hn ↦ ⟨hp,hn⟩

end

open PlaneCubic (proj power single)

theorem Same.shorten {p q : Poly n} (h : Same e p q) (hk : k ≤ e) : Same k p q := by
  induction h with
  | step f hf h => exact .step f hf (lower h (by omega))
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig

theorem Lines.shorten {P : Poly n → Prop} (h : Lines n e P) (hk : k ≤ e) :
    Lines n k P := by
  obtain ⟨σ,hs,p,q,h⟩ := h
  refine ⟨σ,hs,p,q,fun x hx ↦ ?_⟩
  obtain ⟨i,u,hh⟩ := h x hx
  exact ⟨i,u,hh.shorten hk⟩

theorem upper {H : HF} (hd : lastDegree H + 1 = 2+k)
    (hr : finrank ℂ (Trunc H) = H.sum + finrank ℂ (QuotientJet (embDim H) k))
    (hl : finrank ℂ (power H 3) + H.sum < finrank ℂ (Trunc H) + (H.drop 3).sum)
    (hp : Lines (embDim H) (lastDegree H) (ofOrder (embDim H) 2)) :
    ModalityAtMost H 1 := by
  obtain ⟨σ,hs,p,q,hp⟩ := hp
  apply single p q
  intro A h
  obtain ⟨f,hf,hk,hm⟩ := h.exists_trunc_projection
  obtain ⟨a,ha,hn,he⟩ := principal h hf hk hm hd hr hl
  obtain ⟨i,u,hi⟩ := hp a ⟨ha,hn⟩
  obtain ⟨b,hb⟩ := hi.trunc (H := H)
  refine ⟨f,i,u,b,hf,?_⟩
  rw [he,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun x ↦ Ideal.span {x}) hb
end HilbertModality.Hypersurface
