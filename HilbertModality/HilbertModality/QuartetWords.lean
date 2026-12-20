import HilbertModality.QuartetRestore

/-! Spanning by the two chains and the transverse generators. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n e : ℕ}
local notation (name := phiQRange) "φ" => algebraMap ℂ A.carrier

section
variable {d : ℕ}

theorem Gen.span (h : Gen A x y z w) (hn : maximal A ^ (e+1) = ⊥)
    (S : Submodule ℂ A.carrier) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) : powerSpace A 1 ≤ S := by
  have approx (n : ℕ) (a : A.carrier) (ha : a ∈ maximal A) :
      ∃ b ∈ S, a-b ∈ maximal A ^ (n+1) := by
    induction n generalizing a with
    | zero => exact ⟨0,S.zero_mem,by simpa using ha⟩
    | succ n ih =>
      obtain ⟨p,q,r,t,rfl⟩ := h.write a ha
      obtain ⟨c,hc⟩ := A.sub_scalar_mem p
      obtain ⟨l,hl⟩ := A.sub_scalar_mem q
      obtain ⟨k,hk⟩ := A.sub_scalar_mem r
      obtain ⟨j,hj⟩ := A.sub_scalar_mem t
      obtain ⟨u,hu,hu'⟩ := ih _ hc
      obtain ⟨v,hv,hv'⟩ := ih _ hl
      obtain ⟨v',hxv,hvv⟩ := ih _ hj
      obtain ⟨b,hb,hb'⟩ := ih _ hk
      refine ⟨c • x + u*x + (l • y + v*y) + (k • z + b*z) + (j • w + v'*w),
        S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hx) (hm _ hu _ hx))
          (S.add_mem (S.smul_mem _ hy) (hm _ hv _ hy)))
          (S.add_mem (S.smul_mem _ hz) (hm _ hb _ hz)))
          (S.add_mem (S.smul_mem _ hw) (hm _ hxv _ hw)),?_⟩
      rw [pow_succ _ (n+1),Algebra.smul_def,Algebra.smul_def,
        Algebra.smul_def,Algebra.smul_def]
      convert Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Ideal.mul_mem_mul hu' h.left) (Ideal.mul_mem_mul hv' h.mid))
        (Ideal.mul_mem_mul hb' h.right)) (Ideal.mul_mem_mul hvv h.last) using 1
      ring
  intro a ha
  rw [powerSpace,pow_one] at ha
  obtain ⟨b,hb,hb'⟩ := approx e a ha
  rw [hn,Ideal.mem_bot,sub_eq_zero] at hb'
  exact hb'.symm ▸ hb

theorem Gen.range (h : Gen A x y z w) (hn : maximal A ^ (e+1) = ⊥)
    (f : Vec d →ₗ[ℂ] A.carrier) (hx : x ∈ LinearMap.range f) (hy : y ∈ LinearMap.range f)
    (hz : z ∈ LinearMap.range f) (hw : w ∈ LinearMap.range f)
    (hb : ∀ i, f (basisVector i) ∈ maximal A)
    (hp : ∀ i j, f (basisVector i)*f (basisVector j) ∈ LinearMap.range f) :
    LinearMap.range f = powerSpace A 1 := by
  let B := Pi.basisFun ℂ (Fin d)
  have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  have hv (i : Fin d) : B i = basisVector i := Pi.basisFun_apply ℂ (Fin d) i
  apply le_antisymm
  · rw [he, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [powerSpace, pow_one, Function.comp_apply, hv]
    exact hb i
  · apply h.span hn _ hx hy hz hw
    apply Submodule.mul_le.mp
    conv_lhs => rw [he, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    simpa only [Function.comp_apply, hv] using hp i j

end

abbrev Index (n : ℕ) := Fin (n+3) ⊕ Fin (n+3) ⊕ Bool
variable {n d : ℕ} (I : Index n ≃ Fin d)

def pureVec (i : ℕ) : Vec d :=
  if h : i < n+3 then basisVector (I (.inl ⟨i,h⟩)) else 0

def otherVec (i : ℕ) : Vec d :=
  if h : i < n+3 then basisVector (I (.inr (.inl ⟨i,h⟩))) else 0

def radVec (b : Bool) : Vec d := basisVector (I (.inr (.inr b)))

variable (x z w : A.carrier) (v : ℕ → A.carrier)

def words : Index n → A.carrier :=
  Sum.elim (fun i ↦ x^(i.val+1)) (Sum.elim (fun i ↦ v i.val) (fun b ↦ if b then w else z))

def readWords : Vec d →ₗ[ℂ] A.carrier :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (words (A := A) x z w v ∘ I.symm)

theorem read_basis (i : Index n) :
    readWords (A := A) I x z w v (basisVector (I i)) = words (A := A) x z w v i := by
  rw [show basisVector (I i) = Pi.basisFun ℂ (Fin d) (I i) from
    (Pi.basisFun_apply ℂ (Fin d) (I i)).symm]
  simp only [readWords,Basis.constr_basis,Function.comp_apply,I.symm_apply_apply]

theorem read_pure (hx : x^(n+4) = 0) (i : ℕ) :
    readWords (A := A) I x z w v (pureVec I i) = x^(i+1) := by
  unfold pureVec
  split
  · rw [read_basis];rfl
  · rw [map_zero,pow_eq_zero_of_le (by omega : n+4 ≤ i+1) hx]

theorem read_other (hv : ∀ i, n+3 ≤ i → v i = 0) (i : ℕ) :
    readWords (A := A) I x z w v (otherVec I i) = v i := by
  unfold otherVec
  split
  · rw [read_basis];rfl
  · rw [map_zero,hv i (by omega)]

theorem read_range {y : A.carrier} (h : Gen A x y z w) (hn : maximal A ^ (n+4) = ⊥)
    (hy : v 0 = y) (hv : ∀ i, v i ∈ maximal A)
    (hp : ∀ i j : Index n, words (A := A) x z w v i * words (A := A) x z w v j ∈
      LinearMap.range (readWords (A := A) I x z w v)) :
    LinearMap.range (readWords (A := A) I x z w v) = powerSpace A 1 := by
  apply h.range hn
  · exact ⟨basisVector (I (.inl 0)),by rw [read_basis];simp [words]⟩
  · exact ⟨basisVector (I (.inr (.inl 0))),by rw [read_basis];exact hy⟩
  · exact ⟨radVec I false,by rw [radVec,read_basis];rfl⟩
  · exact ⟨radVec I true,by rw [radVec,read_basis];rfl⟩
  · intro i
    obtain ⟨i,rfl⟩ := I.surjective i
    rw [read_basis]
    rcases i with i | i | i
    · change x^(i.val+1) ∈ maximal A
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ h.left
    · exact hv _
    · cases i
      · exact h.right
      exact h.last
  · intro i j
    obtain ⟨i,rfl⟩ := I.surjective i
    obtain ⟨j,rfl⟩ := I.surjective j
    rw [read_basis,read_basis]
    exact hp i j
end HilbertModality.Quartet
