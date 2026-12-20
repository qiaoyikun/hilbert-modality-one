import HilbertModality.Generators
import HilbertModality.LawComparison
import HilbertModality.IdealToLaw

/-! Presenting a law by minimal generators and relations. -/
noncomputable section
namespace HilbertModality

open Module IsLocalRing

/-- The variables span the augmentation ideal modulo its square. -/
theorem exists_linear_part {H : HF} {T : Submodule ℂ (Trunc H)}
    (hT : ∀ i, truncVar H i ∈ T) (a : Trunc H) (ha : a ∈ plusIdeal H) :
    ∃ b ∈ T, a - b ∈ plusIdeal H ^ 2 := by
  rw [plusIdeal_eq_span] at ha
  change a ∈ Submodule.span (Trunc H) (Set.range (truncVar H)) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, hT i, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | zero => exact ⟨0, T.zero_mem, by rw [sub_zero]; exact Ideal.zero_mem _⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨b, hb, hx⟩ := h₁
    obtain ⟨c, hc, hy⟩ := h₂
    exact ⟨b + c, T.add_mem hb hc, by rw [add_sub_add_comm]; exact Ideal.add_mem _ hx hy⟩
  | smul r x hx ih =>
    obtain ⟨b, hb, hxb⟩ := ih
    obtain ⟨c, hc⟩ := sub_scalar_mem_plusIdeal H r
    have h : x ∈ plusIdeal H := by rw [plusIdeal_eq_span]; exact hx
    refine ⟨c • b, T.smul_mem _ hb, ?_⟩
    rw [smul_eq_mul, Algebra.smul_def]
    rw [show r * x - algebraMap ℂ (Trunc H) c * b =
        (r - algebraMap ℂ (Trunc H) c) * x + algebraMap ℂ (Trunc H) c * (x - b) by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    apply Ideal.add_mem
    · rw [sq]
      exact Ideal.mul_mem_mul hc h
    · exact Ideal.mul_mem_left _ _ hxb

theorem LocalModel.sub_scalar_mem (A : LocalModel) (a : A.carrier) :
    ∃ c : ℂ, a - algebraMap ℂ A.carrier c ∈ maximal A := by
  obtain ⟨c, hc⟩ := A.residue.surjective (IsLocalRing.residue A.carrier a)
  refine ⟨c, ?_⟩
  rw [maximal, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact hc.symm

theorem comap_maximal_trunc {H : HF} {A : LocalModel}
    (f : Trunc H →ₐ[ℂ] A.carrier) (hf : Ideal.map f (plusIdeal H) ≤ maximal A) :
    Ideal.comap f (maximal A) = plusIdeal H := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hf)
  intro t ht
  obtain ⟨c, hc⟩ := sub_scalar_mem_plusIdeal H t
  have hdiff : f (t - algebraMap ℂ (Trunc H) c) ∈ maximal A :=
    hf (Ideal.mem_map_of_mem f hc)
  rw [map_sub, f.commutes] at hdiff
  have hmem := (maximal A).sub_mem (show f t ∈ maximal A from ht) hdiff
  rw [sub_sub_cancel] at hmem
  have hz : c = 0 := by
    apply A.residue.injective
    rw [map_zero]
    exact (residue_eq_zero_iff _).mpr hmem
  simpa only [hz, map_zero, sub_zero] using hc

/-- Choosing a basis of the cotangent space gives a quotient presentation with
no linear relations. -/
theorem HasHilbert.exists_trunc_projection {A : LocalModel} {H : HF} (ha : HasHilbert A H) :
    ∃ f : Trunc H →ₐ[ℂ] A.carrier, Function.Surjective f ∧
      RingHom.ker f ≤ plusIdeal H ^ 2 ∧ Ideal.map f (plusIdeal H) = maximal A := by
  let U := powerSpace A 1
  have hu (x : A.carrier) : x ∈ U ↔ x ∈ maximal A := by
    rw [show U = Submodule.restrictScalars ℂ (maximal A) by simp [U, powerSpace]]
    rfl
  let Q := (powerSpace A 2).comap U.subtype
  have hd : finrank ℂ (U ⧸ Q) = embDim H := ha.2.2.2 1
  let b := Module.finBasisOfFinrankEq ℂ (U ⧸ Q) hd
  choose g hg using fun i ↦ Q.mkQ_surjective (b i)
  let l := b.constr ℂ g
  let p := b.constr ℂ (truncVar H)
  have hl : Q.mkQ.comp l = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, show l (b i) = g i from b.constr_basis ℂ g i]
    exact hg i
  obtain ⟨f, hf, hv⟩ := exists_trunc_hom (H := H) (maximal A) ha.2.2.1
    (fun i ↦ (g i).val) (fun i ↦ (hu _).mp (g i).property)
  have hcomp : f.toLinearMap.comp p = U.subtype.comp l := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      show p (b i) = truncVar H i from b.constr_basis ℂ (truncVar H) i,
      show l (b i) = g i from b.constr_basis ℂ g i]
    exact hv i
  have hfp (w : U ⧸ Q) : f (p w) = (l w).val := DFunLike.congr_fun hcomp w
  have hs : Function.Surjective f := by
    apply surjective_of_range_mod_sq f (maximal A) ha.2.2.1 A.sub_scalar_mem
    intro a hm
    let x : U := ⟨a, (hu _).mpr hm⟩
    refine ⟨(l (Q.mkQ x)).val, ⟨_, hfp _⟩, (hu _).mp (l _).property, ?_⟩
    change x - l (Q.mkQ x) ∈ Q
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (x - l (Q.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply Q.mkQ l, hl, LinearMap.id_apply, sub_self]
  have hpre := comap_maximal_trunc f hf
  refine ⟨f, hs, ?_, ?_⟩
  · intro t ht
    have ht₀ : f t = 0 := ht
    have ht₁ : t ∈ plusIdeal H := by
      rw [← hpre]
      change f t ∈ maximal A
      rw [ht₀]
      exact Ideal.zero_mem _
    have hT (i) : truncVar H i ∈ LinearMap.range p :=
      ⟨b i, b.constr_basis ℂ (truncVar H) i⟩
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_linear_part hT t ht₁
    have hh : Ideal.map f (plusIdeal H ^ 2) ≤ maximal A ^ 2 := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' hf 2
    have hh' : f (t - p w) ∈ maximal A ^ 2 := hh (Ideal.mem_map_of_mem _ hw)
    rw [map_sub, ht₀, zero_sub, hfp] at hh'
    have hq : l w ∈ Q := (maximal A ^ 2).neg_mem_iff.mp hh'
    have hw₀ : Q.mkQ (l w) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hq
    rw [← LinearMap.comp_apply Q.mkQ l, hl, LinearMap.id_apply] at hw₀
    simpa only [hw₀, map_zero, sub_zero] using hw
  · rw [← hpre, Ideal.map_comap_of_surjective f hs]

theorem map_quotientPower_of_projection {H : HF} {A : LocalModel}
    {f : Trunc H →ₐ[ℂ] A.carrier} (hs : Function.Surjective f)
    (hf : Ideal.map f (plusIdeal H) = maximal A) (i : ℕ) :
    (quotientPower H (RingHom.ker f) i).map
      (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearMap = powerSpace A i := by
  let J := RingHom.ker f
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have hmk (x : Trunc H) : e (Ideal.Quotient.mk J x) = f x := rfl
  have hw : Ideal.map f (plusIdeal H ^ i) = maximal A ^ i := by rw [Ideal.map_pow, hf]
  apply Submodule.ext
  intro a
  change (∃ b ∈ Ideal.map (Ideal.Quotient.mk J) (plusIdeal H ^ i), e b = a) ↔
    a ∈ maximal A ^ i
  rw [← hw, Ideal.mem_map_iff_of_surjective f hs]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hb
    exact ⟨x, hx, (hmk x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hx, hmk x⟩

/-- The incidence correspondence is total on the law side. -/
theorem exists_presents_of_mem_X {H : HF} {β : Law (radicalDim H)} (h : β ∈ X H) :
    ∃ J, Presents H β J := by
  obtain ⟨A, ha, hm⟩ := (lawRealization H).2.1 β h
  obtain ⟨f, hs, hk, hf⟩ := ha.exists_trunc_projection
  let J := RingHom.ker f
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have he (i : ℕ) : (quotientPower H J i).map e.toLinearMap = powerSpace A i :=
    map_quotientPower_of_projection hs hf i
  have hy : J ∈ Y H := by
    refine ⟨ha.1, hk, fun i _ _ ↦ ?_⟩
    rw [← ha.power_rank, ← he]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq
  exact ⟨J, presents_of_algEquiv hy h hm e (he 1)⟩

theorem nonempty_X_iff_nonempty_Y (H : HF) : (X H).Nonempty ↔ (Y H).Nonempty := by
  constructor
  · rintro ⟨β, h⟩
    obtain ⟨J, _, hy, _⟩ := exists_presents_of_mem_X h
    exact ⟨J, hy⟩
  · rintro ⟨J, h⟩
    obtain ⟨β, hx, _⟩ := exists_presents_of_mem_Y h
    exact ⟨β, hx⟩

end HilbertModality

