import HilbertModality.Laws

/-! Linear coordinates for a nilpotent endomorphism with one long chain. -/

noncomputable section
namespace HilbertModality.Chain
open Module Submodule

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {s : ℕ} {T : End ℂ V} {x : V}

/-- Each new vector in the chain contributes a dimension, as seen by applying
the highest power that does not kill the initial vector. -/
private theorem chain_rank (W : Submodule ℂ V) (h : (T ^ s) x ≠ 0)
    (hz : (T ^ (s+1)) x = 0) (hw : ∀ i ≤ s, (T ^ i) x ∈ W) :
    s+1 ≤ finrank ℂ W := by
  induction s generalizing x W with
  | zero =>
    apply (show 1 ≤ finrank ℂ (ℂ ∙ (T ^ 0) x) by rw [finrank_span_singleton h]).trans
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr (hw 0 le_rfl))
  | succ s ih =>
    let U := W ⊓ LinearMap.ker (T ^ (s+1))
    have hlt : U < W := by
      refine lt_of_le_not_ge inf_le_left fun he ↦ h ?_
      have hx : x ∈ W := by simpa using hw 0 (Nat.zero_le _)
      exact (he hx).2
    have hi : (T ^ s) (T x) ≠ 0 := by rwa [← End.mul_apply, ← pow_succ]
    have hj : (T ^ (s+1)) (T x) = 0 := by rwa [← End.mul_apply, ← pow_succ]
    apply (Nat.succ_le_succ (ih U hi hj ?_)).trans (finrank_lt_finrank_of_lt hlt)
    intro i hi
    rw [← End.mul_apply, ← pow_succ]
    refine ⟨hw _ (by omega), LinearMap.mem_ker.mpr ?_⟩
    rw [← End.mul_apply, ← pow_add, show s+1+(i+1) = i+(s+2) by omega,
      pow_add, End.mul_apply, hz, map_zero]

def coords (T : End ℂ V) (x : V) (s : ℕ) : Vec (s+1) →ₗ[ℂ] V :=
  (Pi.basisFun ℂ (Fin (s+1))).constr ℂ (fun i ↦ (T ^ i.val) x)

omit [FiniteDimensional ℂ V] in
theorem coords_basis (T : End ℂ V) (x : V) (s : ℕ) (i : Fin (s+1)) :
    coords T x s ((Pi.basisFun ℂ (Fin (s+1))) i) = (T ^ i.val) x :=
  Basis.constr_basis _ _ _ _

omit [FiniteDimensional ℂ V] in
private theorem coords_mem (i : ℕ) (hi : i ≤ s) :
    (T ^ i) x ∈ LinearMap.range (coords T x s) :=
  ⟨_, coords_basis T x s ⟨i, by omega⟩⟩

private theorem tail_le (U : Submodule ℂ V) (h : (T ^ s) x ≠ 0)
    (hz : (T ^ (s+1)) x = 0) (hr : finrank ℂ (LinearMap.range T) = s)
    (hu : ∀ i < s, (T ^ (i+1)) x ∈ U) : LinearMap.range T ≤ U := by
  suffices he : LinearMap.range T ⊓ U = LinearMap.range T from he ▸
    (show LinearMap.range T ⊓ U ≤ U from inf_le_right)
  apply eq_of_le_of_finrank_le inf_le_left
  rw [hr]
  cases s with
  | zero => exact Nat.zero_le _
  | succ s =>
    have hi : (T ^ s) (T x) ≠ 0 := by rwa [← End.mul_apply, ← pow_succ]
    have hj : (T ^ (s+1)) (T x) = 0 := by rwa [← End.mul_apply, ← pow_succ]
    refine chain_rank _ hi hj ?_
    intro i hi
    rw [← End.mul_apply, ← pow_succ]
    exact ⟨⟨_, by rw [pow_succ' T i, End.mul_apply]⟩, hu _ (by omega)⟩


/-- The cyclic subspace accounts for the image of T. Its intersection with
the kernel is exactly the last line, so a complement can be chosen inside
the kernel. -/
theorem split (h : (T ^ s) x ≠ 0) (hz : (T ^ (s+1)) x = 0)
    (hr : finrank ℂ (LinearMap.range T) = s) :
    ∃ U : Submodule ℂ V, U ≤ LinearMap.ker T ∧
      finrank ℂ U + (s+1) = finrank ℂ V ∧
      LinearMap.range (coords T x s) ⊔ U = ⊤ ∧
      LinearMap.range T ⊓ LinearMap.ker T ≤ ℂ ∙ (T ^ s) x := by
  let W := LinearMap.range (coords T x s)
  let L := ℂ ∙ (T ^ s) x
  let K := LinearMap.ker T
  have hw : finrank ℂ W = s+1 := by
    apply le_antisymm
    · simpa [Vec] using LinearMap.finrank_range_le (coords T x s)
    · exact chain_rank W h hz (fun i hi ↦ coords_mem i hi)
  have hle : LinearMap.range T ≤ W := tail_le W h hz hr fun i hi ↦ coords_mem _ hi
  have hmw : LinearMap.range T ≤ W.map T := by
    refine tail_le _ h hz hr ?_
    intro i hi
    exact ⟨(T ^ i) x, coords_mem _ hi.le, by rw [pow_succ' T i, End.mul_apply]⟩
  have htop : W ⊔ K = ⊤ := by
    rw [show K = LinearMap.ker T from rfl, ← Submodule.comap_map_eq, eq_top_iff]
    exact fun y _ ↦ hmw (LinearMap.mem_range_self _ y)
  have hl : L = W ⊓ K := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ?_) ?_
    · exact ⟨coords_mem _ le_rfl, LinearMap.mem_ker.mpr
        (by rw [← End.mul_apply, ← pow_succ', hz])⟩
    · have ha := finrank_sup_add_finrank_inf_eq W K
      rw [htop, finrank_top, hw] at ha
      have hb : s + finrank ℂ K = finrank ℂ V := by
        simpa only [hr] using LinearMap.finrank_range_add_finrank_ker T
      rw [show finrank ℂ L = 1 from finrank_span_singleton h]
      omega
  obtain ⟨Z, hc⟩ := L.exists_isCompl
  let U := Z ⊓ K
  have hsum : L ⊔ U = K := by
    rw [show U = Z ⊓ K from rfl, ← sup_inf_assoc_of_le _ (hl.le.trans inf_le_right),
      hc.sup_eq_top, top_inf_eq]
  refine ⟨U, inf_le_right, ?_, ?_, (inf_le_inf_right _ hle).trans hl.ge⟩
  · have ha := finrank_sup_add_finrank_inf_eq L U
    have hdis : L ⊓ U = ⊥ := (hc.disjoint.mono_right (show U ≤ Z from inf_le_left)).eq_bot
    rw [hsum, hdis, finrank_bot, show finrank ℂ L = 1 from finrank_span_singleton h] at ha
    have hb : s + finrank ℂ K = finrank ℂ V := by
      simpa only [hr] using LinearMap.finrank_range_add_finrank_ker T
    omega
  · rw [← hsum, ← sup_assoc, sup_eq_left.mpr (hl.le.trans inf_le_left)] at htop
    exact htop

end HilbertModality.Chain
