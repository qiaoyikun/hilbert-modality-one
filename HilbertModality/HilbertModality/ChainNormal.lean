import HilbertModality.ChainLaw
import HilbertModality.OneOutput

/-!
# Normal forms for stretched algebras

Choose one long chain. Products of vectors in the complementary kernel
land in the last line of the chain. Their squares give a single quadratic
form, so over the complex numbers a finite set of Boolean masks suffices.
-/

noncomputable section
namespace HilbertModality.Chain
open Module OneOutput

variable {n s d : ℕ}

def Normal (β : Law d) (s : ℕ) (w : Fin n → Bool) : Prop :=
  ∃ g : (Vec (s+1) × Vec n) ≃ₗ[ℂ] Vec d, ∀ v,
    β (g v) (g v) = g (table s v.1 v.1 + form w v.2 • unitVec s s, 0)

private theorem functional {z : Vec d} (hz : z ≠ 0) :
    ∃ p : Vec d →ₗ[ℂ] ℂ, ∀ v ∈ ℂ ∙ z, p v • z = v := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  let p : Vec d →ₗ[ℂ] ℂ := (z i)⁻¹ • LinearMap.proj i
  have hp : p z = 1 := inv_mul_cancel₀ hi
  refine ⟨p, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, hp, smul_eq_mul, mul_one]

theorem normal {β : Law (n+s)} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hc : ∀ u v, β u v = β v u) (ha : ∀ u v w, β (β u v) w = β u (β v w))
    (hz : powerFromOne β (s+1) = ⊥)
    (hd : ∀ t ≤ s + 1, finrank ℂ (powerFromOne β t) = if t = 0 then n+s else s+1-t) :
    ∃ w : Fin (n-1) → Bool, Normal β s w := by
  obtain ⟨x,hr,hx⟩ := exists_stretched_generator hs hc ha hz hd
  let T : End ℂ (Vec (n+s)) := β x
  have hz' : (T ^ (s+1)) x = 0 := by
    have hh := law_pow_mem (β := β) (t := 0) (y := x) x Submodule.mem_top (s+1)
    rw [zero_add, hz] at hh
    exact hh
  have hr' : finrank ℂ (LinearMap.range T) = s := by
    rw [show LinearMap.range T = _ from hr, hd 1 (by omega)]
    simp
  obtain ⟨U,hu,hdim,htop,hl⟩ := Chain.split hx hz' hr'
  have hdim' : finrank ℂ U = n-1 := by
    rw [show finrank ℂ (Vec (n+s)) = n+s by simp [Vec]] at hdim
    omega
  obtain ⟨p,hp⟩ := functional hx
  let Q := p.compQuadraticMap ((LinearMap.BilinMap.toQuadraticMap β).comp U.subtype)
  obtain ⟨w,g,hg⟩ := diagonalize Q hdim'
  let a := coords T x s
  let b := U.subtype.comp g.toLinearMap
  let f := a.coprod b
  have hb (v) : b v = (g v).val := rfl
  have hsur : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod]
    have he : LinearMap.range b = U := by
      ext u
      constructor
      · rintro ⟨v, rfl⟩
        exact (g v).property
      · intro h
        obtain ⟨v,hv⟩ := g.surjective ⟨u,h⟩
        exact ⟨v, by rw [hb, hv]⟩
    rw [he]
    exact htop
  have hbij : Function.Bijective f := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hsur, hsur⟩
    simp [Vec, finrank_prod]
    omega
  have hker (v) : β x (b v) = 0 := hu (g v).property
  have hsq (v) : β (b v) (b v) = form w v • (T ^ s) x := by
    have hmem : β (b v) (b v) ∈ ℂ ∙ (T ^ s) x := by
      apply hl
      constructor
      · rw [hr]
        exact law_mul_mem _ (t := 0) Submodule.mem_top
      · change β x (β (b v) (b v)) = 0
        rw [← ha, hker, map_zero, LinearMap.zero_apply]
    rw [← hg]
    exact (hp _ hmem).symm
  refine ⟨w, LinearEquiv.ofBijective f hbij, ?_⟩
  intro v
  change β (a v.1 + b v.2) (a v.1 + b v.2) =
    a (table s v.1 v.1 + form w v.2 • unitVec s s) + b 0
  have hmix : β (a v.1) (b v.2) = 0 := coords_mixed ha (hker _) _
  have hmul : β (a v.1) (a v.1) = a (table s v.1 v.1) := coords_mul ha hz' _ _
  have hlast : a (unitVec s s) = (T ^ s) x := coords_unit T hz' s
  simp only [map_add, LinearMap.add_apply, hc (b v.2) (a v.1), hmul, hmix, hsq,
    map_zero, map_smul, hlast, zero_add, add_zero]


theorem normal_orbit {β γ : Law d} {w : Fin n → Bool}
    (hb : ∀ u v, β u v = β v u) (hc : ∀ u v, γ u v = γ v u)
    (hβ : Normal β s w) (hγ : Normal γ s w) : γ ∈ lawOrbit β := by
  exact orbit_of_square_table (fun v : Vec (s+1) × Vec n ↦ (table s v.1 v.1 + form w v.2 • unitVec s s, 0)) hb hc hβ hγ

end HilbertModality.Chain
