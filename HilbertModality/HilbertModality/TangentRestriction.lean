import HilbertModality.TangentCount

/-! Full or prescribed matrix entries as isomorphism parameters. -/
noncomputable section
namespace HilbertModality.Rows.Motion
open Module Fibers TopLayer Lex
variable {H : HF} {ι : Type} {r k n : ℕ}
variable {R : (ι → ℂ) → System} {P : Set (ι → ℂ)} {S : System}

section
variable {m b : ℕ} [Fintype ι]

theorem lower (f : Family H P R n) (hu : m ≤ n) (hd : natDim (r+(b+k)) ≤ affineDim P)
    (hc : Changes H P R (fun _ _ A ↦ Closed (n := n) A m))
    (V : Set (Mat m m)) (hV : affineDim V ≤ natDim b)
    (hv : ∀ s t : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
        ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → part hu A ∈ V)
    (hf : ∀ t : P, ∃ U : Set (ι → ℂ), affineDim U ≤ natDim k ∧
      ∀ s : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
        ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → Fix (sub A) m → s.val ∈ U) :
    ModalityAtLeast H r := by
  choose U hdim h using hf
  exact tangent f hu hd hc (fun y ↦ ⟨V,hV,fun s ↦ hv s y⟩) U hdim
    (fun s t ↦ h t s)

theorem free (f : Family H P R n) (hu : m ≤ n)
    (hd : natDim (r+(m*m+k)) ≤ affineDim P)
    (hc : Changes H P R (fun _ _ A ↦ Closed (n := n) A m))
    (hf : ∀ t : P, ∃ U : Set (ι → ℂ), affineDim U ≤ natDim k ∧
      ∀ s : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
        ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → Fix (sub A) m → s.val ∈ U) :
    ModalityAtLeast H r := by
  exact lower f hu hd hc Set.univ (by rw [Extra.univ_dim];simp) (by intros;trivial) hf

theorem mask (f : Family H P R n) (hu : m ≤ n) (D : Finset (Fin m × Fin m))
    (hd : natDim (r+(D.card+k)) ≤ affineDim P)
    (hc : Changes H P R (fun _ _ A ↦ Closed (n := n) A m))
    (hz : Changes H P R (fun _ _ (A : Subst n) ↦
      ∀ i j : Fin m, (i,j) ∉ D → A i.val (j.castLE hu) = 0))
    (hf : ∀ t : P, ∃ U : Set (ι → ℂ), affineDim U ≤ natDim k ∧
      ∀ s : P, ∀ B : Model H (R s), ∀ C : Model H (R t),
        ∀ u : Arrow B C, ∀ A : Mat n n, u.Has (sub A) → Fix (sub A) m → s.val ∈ U) :
    ModalityAtLeast H r := by
  refine lower f hu hd hc (Mask.mat D '' Set.univ) ?_ ?_ hf
  · refine (affineDim_polynomial_image _ (Mask.entries D)).trans_eq ?_
    rw [Extra.univ_dim,Fintype.card_coe]
  intro s t B C u A hA
  obtain ⟨a,ha⟩ := Mask.pack (S := D) (part hu A) (fun i j hij ↦ by
    have h := hz s t B C u A hA i j hij
    rw [sub,dif_pos (i.isLt.trans_le hu)] at h
    exact h)
  exact ⟨a,Set.mem_univ _,ha⟩

end

variable {m : ℕ} {A : Subst n}

theorem Fix.entry (ha : Fix A m) (i) (j : Fin n) (hj : j.val < m) :
    A i j = axis j.val i := by rw [← act_axis A j,ha _ hj]

theorem Fix.pull (ha : Fix A m) (hu : m ≤ n) {a : W} (hw : fits m a)
    {p : Row} (hp : Bounded m p) : Rows.pull A a p = p a := by
  rw [scalar_pull hu (s := 1) (fun i hi ↦ by rw [one_smul,ha i hi]) hw hp,one_pow,one_mul]

theorem Fix.closed (ha : Fix A m) : Closed A m := by
  intro i hi j hj
  rw [ha.entry _ _ hj,axis,if_neg (by omega)]

theorem Fix.lin (ha : Fix A n) {C : Model H S} (hc : C.letters n) (i) :
    C.lin (A i) = C.val {i} := by
  by_cases hi : i < n
  · have hv : A i = basisVector (⟨i,hi⟩ : Fin n) := by
      funext j
      rw [ha.entry _ _ j.isLt]
      simp [axis,basisVector,Pi.single_apply,Fin.ext_iff,eq_comm]
    rw [hv]
    simp [Model.lin,basisVector,Pi.single_apply,ite_smul]
  have hv : A i = 0 := funext fun j ↦ ha.closed i (by omega) j j.isLt
  simp [hv,Model.lin,hc i (by omega)]
end HilbertModality.Rows.Motion
