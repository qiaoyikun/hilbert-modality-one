import HilbertModality.HigherModalityBounds

/-! Constructible correspondences for parameterized presentations. -/
noncomputable section
namespace HilbertModality.Parametric
open Module Fibers
variable {H : HF} {ι κ σ : Type} {r : ℕ}

abbrev Laws (H : HF) := LawIndex (radicalDim H)

theorem upper [Finite σ] (R : σ → Relation (Fin r) (Laws H))
    (hr : ∀ i, ConstructibleSet (graph (R i))) (D : σ → Set (Vec r))
    (hc : ∀ β ∈ X H, ∃ i, ∃ u ∈ D i, lawCoordinates β ∈ R i u)
    (hu : ∀ i, ∀ u ∈ D i, ∀ β ∈ X H, ∀ γ ∈ X H,
      lawCoordinates β ∈ R i u → lawCoordinates γ ∈ R i u → γ ∈ lawOrbit β) :
    ModalityAtMost H r := by
  classical
  intro h
  obtain ⟨m,P,f,⟨hp,hf,he,hfin⟩,hd⟩ := (familyThresholds H (r+1)).mp h
  choose p heval using he
  let g := fun x : Vec m ↦ fun j ↦ MvPolynomial.eval x (p j)
  have hg {x} (hx : x ∈ P) : g x = lawCoordinates (f x) := funext fun j ↦ (heval j x hx).symm
  let S : σ → Relation (Fin r) (Fin m) := fun i u ↦ {x | x ∈ P ∧ g x ∈ R i u}
  have hs (i) : ConstructibleSet (graph (S i)) := by
    let q := fun z : Fin r ⊕ Fin m → ℂ ↦ Sum.elim (z ∘ Sum.inl) (g (z ∘ Sum.inr))
    have hq : ConstructibleSet (q ⁻¹' graph (R i)) := by
      apply (hr i).preimage
      rintro (j|j)
      · exact PolyOn.coord id _
      exact PolyOn.eval (y := fun z ↦ z ∘ Sum.inr) (fun j ↦ PolyOn.coord id _) (p j)
    exact (hp.2.1.constructible.preimage (f := fun z : Fin r ⊕ Fin m → ℂ ↦ z ∘ Sum.inr)
      (fun j ↦ PolyOn.coord id _)).inter hq
  let project := fun z : Fin r ⊕ Fin m → ℂ ↦ z ∘ Sum.inr
  obtain ⟨i,hi⟩ := max_cover (nonempty_of_dim hd)
    (fun i ↦ project '' overSet (S i) (D i)) (by
      intro x hx
      obtain ⟨i,u,hD,hm⟩ := hc _ (hf _ hx)
      exact ⟨i,Sum.elim u x,⟨hD,hx,show g x ∈ R i u by rw [hg hx];exact hm⟩,rfl⟩)
  have hv : affineDim (overSet (S i) (D i)) ≤ affineDim (D i) + natDim 0 := by
    apply (decomposition _ (hs i)).upper
    intro u hm
    apply affineDim_le_zero_of_finite
    rcases (S i u).eq_empty_or_nonempty with hh|⟨x,hx,ht⟩
    · rw [hh];exact Set.finite_empty
    apply (hfin _ (hf _ hx)).subset
    rintro y ⟨hy,hk⟩
    exact ⟨hy,hu i u hm _ (hf _ hx) _ (hf _ hy) (by rwa [← hg hx]) (by rwa [← hg hy])⟩
  have hproject (j) : PolyOn id (fun z ↦ project z j) :=
    PolyOn.coord id (Sum.inr j : Fin r ⊕ Fin m)
  have hl := (hd.trans hi).trans ((affineDim_polynomial_image _ (f := project) hproject).trans
    (hv.trans (add_le_add ((ringKrullDim_quotient_le _).trans (krull_polynomial r).le) le_rfl)))
  rw [← natDim_add,Nat.add_zero,natDim_le_natDim] at hl
  omega

section
variable {β : Law (radicalDim H)}

theorem present (hb : β ∈ X H) {A : LocalModel} (hm : ModelsLaw A β)
    (f : Trunc H →ₐ[ℂ] A.carrier) (hs : Function.Surjective f) :
    Presents H β (RingHom.ker f) ∧ ∃ L, Compatible H β L ∧
      Function.Surjective (wide H L) ∧ ∀ x, wide H L x = 0 ↔ f x = 0 := by
  obtain ⟨g,hi,hr,hg⟩ := hm
  have hmap : Ideal.comap f (maximal A) = plusIdeal H := by
    apply comap_maximal_trunc
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have h := Ideal.pow_mem_pow hx (lastDegree H + 1)
    rw [plusIdeal_nilpotent,Ideal.mem_bot] at h
    change ¬IsUnit (f x)
    intro hu
    exact (hu.pow (lastDegree H+1)).ne_zero (by rw [← map_pow,h,map_zero])
  have mem (x : Trunc H) : x ∈ plusIdeal H ↔ ∃ v, g v = f x := by
    change _ ↔ f x ∈ LinearMap.range g
    rw [hr,powerSpace,pow_one,← hmap];rfl
  obtain ⟨r,hrf⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := r.comp f.toLinearMap
  have he (x : Trunc H) (hx : x ∈ plusIdeal H) : g (L x) = f x := by
    obtain ⟨v,hv⟩ := (mem x).mp hx
    change g (r (f x)) = f x
    rw [← hv,← LinearMap.comp_apply r g,hrf,LinearMap.id_apply]
  have hh : Compatible H β L := by
    intro x hx y hy
    apply hi
    rw [hg,he _ hx,he _ hy,he _ (Ideal.mul_mem_left _ _ hy),map_mul]
  have hu : Function.Surjective (wide H L) := by
    apply (wide_surjective_iff _ _).mpr
    intro v
    obtain ⟨x,hx⟩ := hs (g v)
    have hp := (mem x).mpr ⟨v,hx.symm⟩
    exact ⟨x,hp,hi ((he x hp).trans hx)⟩
  have hk (x) : wide H L x = 0 ↔ f x = 0 := by
    rw [wide_eq_zero_iff]
    constructor
    · rintro ⟨hx,h⟩
      rw [← he x hx,h,map_zero]
    intro hx
    exact ⟨(mem x).mpr ⟨0,by rw [map_zero,hx]⟩,show r (f x) = 0 by rw [hx,map_zero]⟩
  obtain ⟨J,hj,hk'⟩ := compatible_presents hb hh hu
  have eq : RingHom.ker f = J := by
    ext x
    exact (hk x).symm.trans (hk' x)
  exact ⟨eq.symm ▸ hj,L,hh,hu,hk⟩

end

def Accept (H : HF) (P : κ → Trunc H) (β : Law (radicalDim H)) : Prop :=
  β ∈ X H ∧ ∃ L, Compatible H β L ∧ Function.Surjective (wide H L) ∧
    ∀ j, wide H L (P j) = 0

def SystemPoly (P : (ι → ℂ) → κ → Trunc H) :=
  ∀ {Ω : Type} (u : (Ω → ℂ) → ι → ℂ) (B : (Ω → ℂ) → Trunc H →ₗ[ℂ] Vec (radicalDim H+1)),
    (∀ i, PolyOn id (fun z ↦ u z i)) → (∀ v i, PolyOn id (fun z ↦ B z v i)) →
    ∀ j i, PolyOn id (fun z ↦ B z (P (u z) j) i)

theorem polyLine (p q : κ → Trunc H) :
    SystemPoly (H := H) (fun u : Vec 1 ↦ fun j ↦ p j + u 0 • q j) := by
  intro Ω u B hu hb j i
  refine ((hb (p j) i).add ((hu 0).mul (hb (q j) i))).congr fun z ↦ ?_
  rw [map_add,map_smul]
  rfl

theorem surjDef {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {F : (ι → ℂ) → V →ₗ[ℂ] Vec d} (hh : ∀ v i, PolyOn id (fun z ↦ F z v i)) :
    ConstructibleSet {z | Function.Surjective (F z)} := by
  have he := LawSpace.constructible_rank_eq (u := fun z ↦ (F z : V → Vec d)) hh
    (finrank ℂ (Vec d))
  convert he using 1
  ext z
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,← LinearMap.range_eq_top,
    show Set.range (⇑(F z)) = ↑(LinearMap.range (F z)) by rfl,Submodule.span_eq]
  exact ⟨fun h ↦ by rw [h,finrank_top],Submodule.eq_top_of_finrank_eq⟩

theorem compatibleDef {B : (ι → ℂ) → BottomMap H} {β : (ι → ℂ) → Law (radicalDim H)}
    (hb : ∀ v i, PolyOn id (fun z ↦ B z v i))
    (hp : ∀ i, PolyOn id (fun z ↦ lawCoordinates (β z) i)) :
    AlgebraicSet {z | Compatible H (β z) (B z)} := by
  have he : {z | Compatible H (β z) (B z)} =
      {z | ∀ x y : plusIdeal H, B z (x.val*y.val) = β z (B z x.val) (B z y.val)} := by
    ext z
    exact ⟨fun h x y ↦ h _ x.property _ y.property,
      fun h x hx y hy ↦ h ⟨x,hx⟩ ⟨y,hy⟩⟩
  rw [he]
  apply algebraic_forall
  intro x
  apply algebraic_forall
  intro y
  exact algebraic_vec_eq (hb (x.val*y.val))
    (PolyOn.law_apply hp (hb x.val) (hb y.val))

theorem widePoly {B : (ι → ℂ) → BottomMap H}
    (hb : ∀ v i, PolyOn id (fun z ↦ B z v i)) (v) (j : QuotIndex H) :
    PolyOn id (fun z ↦ wide H (B z) v j) := by
  cases j using Fin.cases with
  | zero => exact PolyOn.const id _
  | succ j => simpa only [wide_succ] using hb v j
end HilbertModality.Parametric
