import HilbertModality.QuadraticLaws
import HilbertModality.ScalingBound

/-!
# Bounding fibers of the quadratic family

An isomorphism induces a change of variables on the cotangent space
and a change of values on the square. The first matrix occurs twice,
so scaling it and compensating in the second saves one parameter.
-/

noncomputable section
namespace HilbertModality.Quad

variable {n q : ℕ}

abbrev Entries (n q : ℕ) := (Fin n × Fin n) ⊕ (Fin q × Fin q)

def column (z : Entries n q → ℂ) (i : Fin n) : Vec n := fun j ↦ z (.inl (i,j))

def transformed (c : Index n q → ℂ) (z : Entries n q → ℂ) : Index n q → ℂ :=
  fun (a,k) ↦ ∑ l, (Sym2.lift
    ⟨fun i j ↦ pairing c (column z i) (column z j),
      fun _ _ ↦ pairing_comm _ _ _⟩ a) l * z (.inr (l,k))

theorem transformed_mk (c : Index n q → ℂ) (z : Entries n q → ℂ) (i j : Fin n) (k : Fin q) :
    transformed c z (s(i,j),k) = ∑ l, pairing c (column z i) (column z j) l *
      z (.inr (l,k)) := rfl

theorem transformed_poly (c : Index n q → ℂ) (b : Index n q) :
    PolyOn id (fun z ↦ transformed c z b) := by
  obtain ⟨a,k⟩ := b
  induction a using Sym2.inductionOn with
  | _ i j =>
    simp only [transformed_mk,pairing_expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine PolyOn.sum (f := fun z l ↦
      (∑ t, column z j t * ∑ u, column z i u * dir c s(u,t) l) * z (.inr (l,k))) ?_
    intro l
    refine PolyOn.mul (PolyOn.sum (f := fun z t ↦
      column z j t * ∑ u, column z i u * dir c s(u,t) l) ?_) (PolyOn.coord id _)
    intro t
    refine PolyOn.mul (PolyOn.coord (id : (Entries n q → ℂ) → (Entries n q → ℂ)) (.inl (j,t))) (PolyOn.sum
      (f := fun z u ↦ column z i u * dir c s(u,t) l) ?_)
    exact fun u ↦ (PolyOn.coord (id : (Entries n q → ℂ) → (Entries n q → ℂ)) (.inl (i,u))).mul (PolyOn.const id _)

theorem transformed_scale (c : Index n q → ℂ) (z : Entries n q → ℂ) (t : ℂ) (ht : t ≠ 0) :
    transformed c (Sum.elim (fun i ↦ t * z (.inl i)) (fun i ↦ (t^2)⁻¹ * z (.inr i))) =
      transformed c z := by
  funext ⟨a,k⟩
  induction a using Sym2.inductionOn with
  | _ i j =>
    rw [transformed_mk,transformed_mk]
    apply Finset.sum_congr rfl
    intro l _
    change pairing c (t • column z i) (t • column z j) l * ((t^2)⁻¹ * z (.inr (l,k))) = _
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc t t, ← pow_two, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero 2 ht),
      one_mul]

theorem transformed_of_iso {c c' : Index n q → ℂ}
    (h : law c' ∈ lawOrbit (law c)) : ∃ z, transformed c z = c' := by
  obtain ⟨g,hg⟩ := h
  let A := fun i ↦ front n q (g.symm (left n q (basisVector i)))
  let B := (back n q).comp (g.toLinearMap.comp (right n q))
  let z : Entries n q → ℂ := Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B (basisVector p.1) p.2)
  have hb (v : Vec q) (k : Fin q) : ∑ l, v l * z (.inr (l,k)) = B v k := by
    have e : ∑ l, v l • basisVector l = v := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
        (Pi.basisFun ℂ (Fin q)).sum_repr v
    conv_rhs => rw [← e]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  refine ⟨z,?_⟩
  funext ⟨a,k⟩
  induction a using Sym2.inductionOn with
  | _ i j =>
    rw [transformed_mk,hb]
    change back n q (g (law c (g.symm (left n q (basisVector i)))
      (g.symm (left n q (basisVector j))))) k = _
    rw [hg,g.apply_symm_apply,g.apply_symm_apply,law_basis,back_right]
    rfl

theorem transformed_nonzero {c : Index n q → ℂ} {z : Entries n q → ℂ}
    (hq : 0 < q) (h : transformed c z ∈ good n q) : ∃ i, z (.inl i) ≠ 0 := by
  by_contra! hz
  have hcol (i) : column z i = 0 := funext fun j ↦ hz (i,j)
  have hzero (a) : dir (transformed c z) a = 0 := by
    induction a using Sym2.inductionOn with
    | _ i j =>
      funext k
      simp [dir, transformed_mk,hcol]
  have hle : Submodule.span ℂ (Set.range (dir (transformed c z))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [hzero]
    exact Submodule.zero_mem (⊥ : Submodule ℂ (Vec q))
  have htop : Submodule.span ℂ (Set.range (dir (transformed c z))) = ⊤ := h
  rw [htop] at hle
  let i : Fin q := ⟨0,hq⟩
  have e : basisVector i ∈ (⊥ : Submodule ℂ (Vec q)) := hle (by trivial)
  rw [Submodule.mem_bot] at e
  simpa [basisVector] using congrFun e i

theorem orbit_bound (hq : 0 < q) (β : Law (n+q)) :
    affineDim {c ∈ good n q | law c ∈ lawOrbit β} ≤ natDim (n*n + q*q - 1) := by
  let S := {c ∈ good n q | law c ∈ lawOrbit β}
  rcases S.eq_empty_or_nonempty with he | ⟨c,_,hc⟩
  · change affineDim S ≤ _
    rw [he,affineDim_empty]
    exact bot_le
  have hu := affineDim_scaling (transformed c) (transformed_poly c) (transformed_scale c)
  simp only [Fintype.card_prod,Fintype.card_fin] at hu
  refine (affineDim_mono ?_).trans hu
  rintro c' ⟨hg,hc'⟩
  obtain ⟨z,hz⟩ := transformed_of_iso (lawOrbit_trans (lawOrbit_symm hc) hc')
  exact ⟨z,transformed_nonzero hq (by rw [hz]; exact hg),hz⟩

end HilbertModality.Quad
