import HilbertModality.CubicTensorLift

/-! One cubic relation in embedding dimension three. -/
noncomputable section
namespace HilbertModality.PlaneCubic
open Module

section
open MvPolynomial

variable {H : HF} {σ : Type}

theorem single [Finite σ] (p : σ → Poly (embDim H)) (q : σ → Poly (embDim H))
    (hc : ∀ A, HasHilbert A H →
      ∃ (f : Trunc H →ₐ[ℂ] A.carrier) (i : σ) (u : ℂ) (e : Trunc H ≃ₐ[ℂ] Trunc H),
        Function.Surjective f ∧
        Ideal.map e (RingHom.ker f) = Ideal.span {proj H (p i + u • q i)}) :
    ModalityAtMost H 1 := by
  apply Parametric.lines (H := H) (fun i (_ : Unit) ↦ proj H (p i)) (fun i _ ↦ proj H (q i))
  intro A h
  obtain ⟨f,i,u,e,hf,he⟩ := hc A h
  refine ⟨i,u,⟨(Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    (Ideal.quotientEquivAlg (RingHom.ker f) _ e ?_)⟩⟩
  refine Eq.trans ?_ he.symm
  rw [map_add,map_smul,Set.range_const]

theorem poly (i : Index) (u : ℂ) : PolyOn id (fun x : Vec 3 ↦ rep i u (Conics.coords x)) := by
  change PolyOn id (fun x : Vec 3 ↦ rep i u (x 0,x 1,x 2))
  simp only [rep,cubic]
  repeat' first
    | exact PolyOn.const id _
    | exact PolyOn.coord id _
    | apply PolyOn.add
    | apply PolyOn.mul

theorem linear_poly (i : Index) :
    ∃ p q : Poly 3, ∀ (u : ℂ) x,
      MvPolynomial.eval x (p + u • q) = rep i u (Conics.coords x) := by
  obtain ⟨p,hp⟩ := poly i 0
  obtain ⟨q,hq⟩ := poly i 1
  refine ⟨p,q-p,fun u x ↦ ?_⟩
  simp only [id_eq] at hp hq
  rw [line i u,hp,hq]
  simp [Algebra.smul_def]

end

abbrev last (k : ℕ) : HF := [1,3,6,k]

theorem r3 (k : ℕ) : finrank ℂ (Trunc (last k)) = 20 :=
  f1_trunc_rank (H := last 10) (by decide)

theorem p3 (k : ℕ) : finrank ℂ (power (last k) 3) = 10 :=
  rank_full (H := last 10) (by decide) 3

theorem late3 {k : ℕ} {A : LocalModel} (h : HasHilbert A (last k))
    {f : Trunc (last k) →ₐ[ℂ] A.carrier} (hs : Function.Surjective f)
    (hm : Ideal.map f (plusIdeal (last k)) = maximal A) :
    RingHom.ker f ≤ plusIdeal (last k) ^ 3 := by
  apply late h hs hm
  rw [p3,r3]
  simp [last]
  omega

set_option maxHeartbeats 600000 in
theorem nine : ModalityAtMost [1,3,6,9] 1 := by
  choose p q hq using linear_poly
  apply single (H := last 9) p q
  intro A h
  obtain ⟨f,hs,_,hm⟩ := h.exists_trunc_projection
  have hd : finrank ℂ (LinearMap.ker f.toLinearMap) = 1 := by
    have hh := kernel_rank h hs
    rw [r3] at hh
    change 19 + finrank ℂ (LinearMap.ker f.toLinearMap) = 20 at hh
    omega
  obtain ⟨z,hz,hk⟩ := principal f hd
  obtain ⟨s,hs',rfl⟩ := top (H := last 9) rfl (late3 h hs hm hz)
  obtain ⟨S,hS⟩ := lift hs'
  obtain ⟨i,u,G,hG⟩ := classify S
  obtain ⟨e,he⟩ := OneRelation.substitute (H := last 9) G
  obtain ⟨t,ht,het⟩ := he s
  have ht' : t = p i + u • q i := by
    apply MvPolynomial.funext
    intro v
    exact (het v).trans ((hS _).trans ((hG v).trans (hq i u v).symm))
  refine ⟨f,i,u,e,hs,?_⟩
  rw [hk,Ideal.map_span,Set.image_singleton,← ht']
  exact congrArg (fun a ↦ Ideal.span {a}) ht
end HilbertModality.PlaneCubic
