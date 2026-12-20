import HilbertModality.RowSlices
import HilbertModality.ExtraOrbit
import HilbertModality.Finiteness

/-! For infinitude alone the representatives need not depend polynomially
on the parameters. Only the upper bounds for single orbits use polynomials. -/
noncomputable section
namespace HilbertModality.Rows
section
open Fibers TopLayer
variable {H : HF} {ι κ : Type} [Fintype ι] [Fintype κ] {k n : ℕ}

omit [Fintype ι] in
theorem count (P : Set (ι → ℂ)) (R : (ι → ℂ) → System)
    (hv : ∀ x ∈ P, Valid H (R x)) (hd : natDim (k+1) ≤ affineDim P)
    (hs : ∀ y ∈ P, ∀ C : Model H (R y), ∃ T, affineDim T ≤ natDim k ∧
      ∀ x ∈ P, ∀ B : Model H (R x), Arrow B C → x ∈ T) : ModalityAtLeast H 1 := by
  classical
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have := hS.to_subtype
  let F := fun β : S ↦ {x ∈ P | ∃ B : Model H (R x), B.law ∈ lawOrbit β.val}
  have hu (x) (hx : x ∈ P) : ∃ β, x ∈ F β := by
    obtain ⟨B⟩ := (hv x hx).model
    obtain ⟨β,hβ,hb⟩ := hc _ B.mem
    exact ⟨⟨β,hβ⟩,hx,B,hb⟩
  obtain ⟨β,hβ⟩ := max_cover (nonempty_of_dim hd) F hu
  obtain ⟨y,hy,C,hC⟩ := nonempty_of_dim (hd.trans hβ)
  obtain ⟨T,hT,ht⟩ := hs y hy C
  have he : F β ⊆ T := by
    rintro x ⟨hx,B,hb⟩
    obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hb) hC
    exact ht x hx B ⟨g,hg⟩
  exact Nat.not_succ_le_self k (natDim_le_natDim.mp
    (hd.trans (hβ.trans ((affineDim_mono he).trans hT))))

theorem polynomial_count (P : Set (ι → ℂ)) (R : (ι → ℂ) → System)
    (hv : ∀ x ∈ P, Valid H (R x)) (hd : natDim (Fintype.card κ + 1) ≤ affineDim P)
    (hs : ∀ y ∈ P, ∀ C : Model H (R y), ∃ f : (κ → ℂ) → ι → ℂ,
      (∀ i, PolyOn id (fun z ↦ f z i)) ∧
      ∀ x ∈ P, ∀ B : Model H (R x), Arrow B C → ∃ z, f z = x) : ModalityAtLeast H 1 := by
  refine count P R hv hd ?_
  intro y hy C
  obtain ⟨f,hf,ht⟩ := hs y hy C
  refine ⟨f '' Set.univ,(affineDim_polynomial_image _ hf).trans_eq Extra.univ_dim,?_⟩
  intro x hx B u
  obtain ⟨z,hz⟩ := ht x hx B u
  exact ⟨z,Set.mem_univ _,hz⟩

theorem distinguish (R : ℕ → System) (hv : ∀ t, Valid H (R t))
    (hi : ∀ s t, ∀ B : Model H (R s), ∀ C : Model H (R t), Arrow B C → s = t) :
    ModalityAtLeast H 1 := by
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have := hS.to_subtype
  have hh (s) : ∃ β : S, ∃ B : Model H (R s), B.law ∈ lawOrbit β.val := by
    obtain ⟨B⟩ := (hv s).model
    obtain ⟨β,hβ,hb⟩ := hc _ B.mem
    exact ⟨⟨β,hβ⟩,B,hb⟩
  choose f hf using hh
  have hin : Function.Injective f := by
    intro s t he
    obtain ⟨B,hB⟩ := hf s
    obtain ⟨C,hC⟩ := hf t
    rw [he] at hB
    obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hB) hC
    exact hi _ _ B C ⟨g,hg⟩
  have := Finite.of_injective f hin
  exact not_finite ℕ

end

open TopLayer

variable {H : HF} {n k : ℕ} {R S : System}

theorem letters_box (B : Model H R) (hb : R 1 = plain (Lex.box n 1))
    (hhom : ∀ k, 1 < k → ∀ f ∈ R k, ∀ i : ℕ, n ≤ i → f {i} = 0) : B.letters n := by
  intro i hi
  apply B.vanishes (by simp)
  intro j hj f hf
  rcases (show 1 ≤ j from hj).eq_or_lt with he|he
  · subst j
    rw [hb] at hf
    exact (box_mem hf).2 _ (fun h ↦ (h i (by simp)).not_ge hi)
  exact hhom j he f hf i hi

theorem single_change {B : Model H R} {C : Model H S} (u : Arrow B C)
    (hr : Valid H R) (hk : 0 < k)
    {f g : Row} (hf : R k = {f}) (hg : g ∈ S k) (hz : Supported k g)
    (hn : ∃ a : W, a.card = k ∧ g a ≠ 0)
    (hb : B.letters n) (hc : C.letters n) :
    ∃ A : Mat n n, ∀ a : W, a.card = k → pull (sub A) a g = f a := by
  obtain ⟨A,hA⟩ := u.matrix hb hc
  have hg' := read hk hg
  obtain ⟨p,hp,he⟩ := u.transport hA hr hk hg' (fun a ha ↦ hz a (by omega))
  rw [hf,Submodule.mem_span_singleton] at hp
  obtain ⟨c,rfl⟩ := hp
  obtain ⟨L,hL⟩ := C.observer hg'
  have h0 (a : W) (ha : k < a.card) : L (C.val a) = 0 :=
    (hL a (by omega)).trans (hz a (by omega))
  have hc' : c ≠ 0 := by
    intro h
    obtain ⟨a,ha,hn⟩ := hn
    apply hn
    have hkill : ∀ b : W, k-1 < b.card → (L.comp u.g.toLinearMap) (B.val b) = 0 := by
      intro b hbb
      change L (u.g (B.val b)) = 0
      rcases (show k ≤ b.card by omega).eq_or_lt with h'|h'
      · have hu := u.leading hA (show 0 < b.card by omega)
        rw [← h'] at hu
        rw [C.component h0 hu,pull_map,pull_congr _ _ (g := g)
          (fun d hd _ ↦ hL d (by omega)),he _ h'.symm,h,zero_smul,Pi.zero_apply]
      exact C.kills h0 (u.mem (B.positive h'))
    have hx := B.kills hkill (u.inv.mem (C.positive (show k-1 < a.card by omega)))
    change L (u.g (u.g.symm (C.val a))) = 0 at hx
    rwa [LinearEquiv.apply_symm_apply,hL _ (by omega)] at hx
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hk
  refine ⟨r • A,fun a ha ↦ ?_⟩
  have hsub : sub (r • A) = fun i ↦ r • sub A i := by
    funext i j
    by_cases hi : i < n <;> simp [sub,hi]
  rw [hsub,pull_smul,ha,hr,he _ ha,Pi.smul_apply,inv_smul_smul₀ hc']

theorem single_lower {ι : Type} [Fintype ι] (P : Set (ι → ℂ))
    (R : (ι → ℂ) → System) (hv : ∀ x ∈ P, Valid H (R x))
    (hb : ∀ x ∈ P, ∀ B : Model H (R x), B.letters n) (hk : 0 < k)
    (f : (ι → ℂ) → Row) (hf : ∀ x ∈ P, R x k = {f x}) (hz : ∀ x ∈ P, Supported k (f x))
    (hn : ∀ x ∈ P, ∃ a : W, a.card = k ∧ f x a ≠ 0)
    (w : ι → W) (hw : ∀ i, (w i).card = k) (he : ∀ x ∈ P, ∀ i, f x (w i) = x i)
    (hd : natDim (n*n+1) ≤ affineDim P) : ModalityAtLeast H 1 := by
  refine polynomial_count (κ := Fin n × Fin n) P R hv (by simpa using hd) ?_
  intro y hy C
  refine ⟨fun A i ↦ pull (sub A) (w i) (f y),fun _ ↦ pull_poly sub_poly _ _,?_⟩
  intro x hx B u
  obtain ⟨A,hA⟩ := single_change u (hv x hx) hk (hf x hx)
    (by rw [hf y hy];exact Set.mem_singleton _) (hz y hy) (hn y hy) (hb x hx B) (hb y hy C)
  exact ⟨A,funext fun i ↦ (hA _ (hw i)).trans (he x hx i)⟩
end HilbertModality.Rows
