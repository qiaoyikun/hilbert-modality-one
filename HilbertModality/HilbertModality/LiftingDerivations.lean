import HilbertModality.LowSecondBounds

/-! Lifting through a presentation by bounding the dimension of its subalgebra of dual numbers. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Module TrivSqZeroExt
variable {H : HF} {A : LocalModel} {R : Type} [CommRing R] {ι : Type} {n e d : ℕ}
    {D : ℂ →+ ℂ} {x y z : A.carrier}
local notation (name := phiLInit) "φ" => algebraMap ℂ A.carrier

abbrev Thick (A : LocalModel) := TrivSqZeroExt A.carrier A.carrier

def tau (A : LocalModel) (a b : A.carrier) : Thick A := (a,b)

@[simp] theorem tau_fst (a b : A.carrier) : (tau A a b).fst = a := rfl
@[simp] theorem tau_snd (a b : A.carrier) : (tau A a b).snd = b := rfl

def twisted (A : LocalModel) (hD : Leibniz D) : ℂ →+* Thick A where
  toFun a := tau A (algebraMap ℂ A.carrier a) (algebraMap ℂ A.carrier (D a))
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp only [tau_fst,tau_snd,hD.one,map_one,map_zero,fst_one,snd_one]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp only [fst_mul,tau_fst,map_mul]
    simp only [tau_snd,snd_mul,tau_fst,hD a b,map_add,map_mul,smul_eq_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,add_comm]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp only [tau_fst,tau_snd,map_zero,fst_zero,snd_zero]
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp only [tau_fst,tau_snd,map_add,fst_add,snd_add]

def Lifts (A : LocalModel) (D : ℂ →+ ℂ) :=
  ∃ g : A.carrier →+* Thick A, (∀ a, (g a).fst = a) ∧
    ∀ c, (g (algebraMap ℂ A.carrier c)).snd = algebraMap ℂ A.carrier (D c)

theorem Lifts.stable {g : A.carrier →+* Thick A} (hf : ∀ a, (g a).fst = a)
    (hn : maximal A^(e+1) = ⊥) (a : A.carrier) (ha : a ∈ maximal A) :
    (g a).snd ∈ maximal A := by
  have hx : a^(e+1) = 0 := by
    have h := Ideal.pow_mem_pow ha (e+1)
    rwa [hn,Ideal.mem_bot] at h
  change ¬IsUnit _
  intro hu
  have aux (i : ℕ) (hi : a^i = 0) : False := by
    induction i with
    | zero => rw [pow_zero] at hi;exact one_ne_zero hi
    | succ i ih =>
      have ht : (g a)^(i+1) = 0 := by rw [← map_pow,hi,map_zero]
      have hh := congrArg TrivSqZeroExt.snd ht
      rw [snd_pow,hf,snd_zero,Nat.pred_succ,nsmul_eq_mul,smul_eq_mul] at hh
      have hp : IsUnit ((i+1 : ℕ) : A.carrier) := by
        rw [← map_natCast φ]
        exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))).map φ
      exact ih (hu.mul_left_eq_zero.mp (hp.mul_right_eq_zero.mp hh))
  exact aux _ hx

theorem Lifts.velocity {β : Law d} (hm : ModelsLaw A β)
    (hn : maximal A^(e+1) = ⊥) (h : Lifts A D) : Nonempty (Velocity β D) := by
  obtain ⟨f,hi,hr,hf⟩ := hm
  obtain ⟨g,hg,hc⟩ := h
  have hd (x : Vec d) : (g (f x)).snd ∈ LinearMap.range f := by
    rw [hr,powerSpace,pow_one]
    apply stable hg hn
    have hx := LinearMap.mem_range_self f x
    rw [hr,powerSpace,pow_one] at hx
    exact hx
  choose u hu using hd
  let v : Vec d →+ Vec d := {
    toFun := u
    map_zero' := hi (by rw [hu,map_zero,map_zero,snd_zero])
    map_add' x y := hi (by rw [hu,map_add,map_add,snd_add,map_add,hu,hu]) }
  have he (x) : f (v x) = (g (f x)).snd := hu x
  have mul (a b : A.carrier) : (g (a*b)).snd = a*(g b).snd+(g a).snd*b := by
    rw [map_mul,snd_mul,hg,hg,smul_eq_mul,MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
  refine ⟨v,?_,?_⟩
  · intro a x
    apply hi
    rw [he,map_smul f,map_add f,map_smul f,map_smul f,he,Algebra.smul_def,mul,hc,
      Algebra.smul_def,Algebra.smul_def,add_comm]
  intro x y
  apply hi
  rw [he,hf,mul,map_add,hf,hf,he,he,add_comm]

def OneDirection (A : LocalModel) :=
  ∀ D E : ℂ →+ ℂ, Leibniz D → Leibniz E →
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ Lifts A (a • D + b • E)

theorem intrinsic (h : ∀ A : LocalModel, HasHilbert A H → OneDirection A) :
    ModalityAtMost H 1 := by
  apply upper
  intro β hb D E hD hE
  obtain ⟨A,ha,hm⟩ := (lawRealization H).2.1 β hb
  obtain ⟨a,b,hu,h⟩ := h A ha D E hD hE
  exact ⟨a,b,hu,h.velocity hm ha.2.2.1⟩

def Size [Algebra ℂ R] (s : Set R) (n : ℕ) :=
  Module.Finite ℂ (Algebra.adjoin ℂ s) ∧ finrank ℂ (Algebra.adjoin ℂ s) ≤ n

theorem size [Algebra ℂ R] [Fintype ι] {s : Set R} (b : ι → R)
    (hn : Fintype.card ι ≤ n)
    (one : 1 ∈ Submodule.span ℂ (Set.range b))
    (closed : ∀ a ∈ s, ∀ i, a*b i ∈ Submodule.span ℂ (Set.range b)) :
    Size s n := by
  let V := Submodule.span ℂ (Set.range b)
  have hv (a) (ha : a ∈ Algebra.adjoin ℂ s) : ∀ v ∈ V, a*v ∈ V := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      suffices he : V ≤ V.comap (LinearMap.mul ℂ R a) from fun _ h ↦ he h
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact closed a ha i
    | algebraMap c =>
      intro v hv
      rw [← Algebra.smul_def]
      exact V.smul_mem c hv
    | add a b _ _ h k =>
      intro v hv
      rw [add_mul]
      exact V.add_mem (h _ hv) (k _ hv)
    | mul a b _ _ h k =>
      intro v hv
      rw [mul_assoc]
      exact h _ (k _ hv)
  have hu : Subalgebra.toSubmodule (Algebra.adjoin ℂ s) ≤ V := by
    intro a ha
    simpa only [mul_one] using hv a ha 1 one
  haveI : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  exact ⟨Module.Finite.of_injective _ (Submodule.inclusion_injective hu),
    (Submodule.finrank_mono hu).trans ((finrank_range_le_card b).trans hn)⟩

def BoundSize (ψ : ℂ →+* R) (s : Set R) (n : ℕ) :=
  letI := ψ.toAlgebra
  Size s n

def Generates (A : LocalModel) (s : Set A.carrier) :=
  ∀ S : Subalgebra ℂ A.carrier, s ⊆ S → S = ⊤

theorem generates_of_radical {s : Set A.carrier}
    (h : ∀ S : Subalgebra ℂ A.carrier, s ⊆ S → powerSpace A 1 ≤ S.toSubmodule) :
    Generates A s := by
  intro S hs
  apply top_unique
  intro a _
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  have hu : a-φ c ∈ S := h S hs (by rw [powerSpace,pow_one];exact hc)
  simpa only [sub_add_cancel] using S.add_mem hu (S.algebraMap_mem c)

theorem gen_three (h : Ternary.Gen A x y z) (hn : maximal A^(e+1) = ⊥) :
    Generates A {x,y,z} := by
  apply generates_of_radical
  intro S hs
  exact h.span hn _ (hs (by simp : x ∈ ({x,y,z} : Set _)))
    (hs (by simp : y ∈ ({x,y,z} : Set _))) (hs (by simp : z ∈ ({x,y,z} : Set _)))
    (fun _ hu _ hv ↦ S.mul_mem hu hv)

theorem gen_two (h : Binary.Gen A x y) (hn : maximal A^(e+1) = ⊥) :
    Generates A {x,y} := by
  apply generates_of_radical
  intro S hs
  exact h.span hn _ (hs (by simp : x ∈ ({x,y} : Set _))) (hs (by simp : y ∈ ({x,y} : Set _)))
    (fun _ hu _ hv ↦ S.mul_mem hu hv)

theorem Size.iso [Algebra ℂ R] {s : Set R} {t : Set A.carrier}
    (h : Size s n) (hd : finrank ℂ A.carrier = n)
    (f : R →ₐ[ℂ] A.carrier) (hg : Generates A t) (ht : t ⊆ f '' s) :
    Function.Bijective ((f.comp (Algebra.adjoin ℂ s).val) : Algebra.adjoin ℂ s → A.carrier) := by
  let F := f.comp (Algebra.adjoin ℂ s).val
  have hf : Function.Surjective F := by
    apply (AlgHom.range_eq_top F).mp
    apply hg
    intro a ha
    obtain ⟨b,hb,h⟩ := ht ha
    exact ⟨⟨b,Algebra.subset_adjoin hb⟩,h⟩
  haveI := h.1
  have h₀ := h.2
  have he := F.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective F.toLinearMap from hf),
    finrank_top,hd] at he
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega :
    finrank ℂ (LinearMap.ker F.toLinearMap) = 0)),hf⟩

theorem lifts (hD : Leibniz D) {s : Set (Thick A)} {t : Set A.carrier}
    (hd : finrank ℂ A.carrier = n) (hg : Generates A t) (ht : t ⊆ TrivSqZeroExt.fst '' s)
    (h : BoundSize (twisted A hD) s n) : Lifts A D := by
  letI : Algebra ℂ (Thick A) := (twisted A hD).toAlgebra
  let f : Thick A →ₐ[ℂ] A.carrier :=
    { (TrivSqZeroExt.fstHom A.carrier A.carrier A.carrier).toRingHom with
      commutes' := fun _ ↦ rfl }
  let S := Algebra.adjoin ℂ s
  let e := AlgEquiv.ofBijective (f.comp S.val) ((show Size s n from h).iso hd f hg ht)
  let g := S.val.comp e.symm.toAlgHom
  refine ⟨g.toRingHom,fun x ↦ e.apply_symm_apply x,fun c ↦ ?_⟩
  change (g (φ c)).snd = _
  rw [g.commutes]
  rfl

theorem size_of_hilbert (h : HasHilbert A H) : finrank ℂ A.carrier = H.sum := by
  have h₀ := h.power_rank 0
  rw [powerSpace,pow_zero,Ideal.one_eq_top,Submodule.restrictScalars_top,finrank_top] at h₀
  exact h₀

theorem oneParameter (p : ℂ) (h : ∀ D : ℂ →+ ℂ, Leibniz D → D p = 0 → Lifts A D) :
    OneDirection A := by
  intro D E hD hE
  by_cases hd : D p = 0
  · exact ⟨1,0,.inl one_ne_zero,h _ (hD.linear hE _ _) (by simp [hd])⟩
  exact ⟨-E p,D p,.inr hd,h _ (hD.linear hE _ _)
    (by change -E p * D p + D p * E p = 0;ring)⟩
end HilbertModality.Infinitesimal
