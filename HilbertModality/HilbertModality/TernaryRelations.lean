import HilbertModality.ConicIdeals

/-! Two quadratic relations on three generators, up to a simultaneous
linear substitution of the variables and a change of the generating pair. -/
noncomputable section
namespace HilbertModality.Conics
open MvPolynomial

theorem normalize_relations {x y : T4} (hx : x ∈ plusIdeal H4 ^ 2)
    (hy : y ∈ plusIdeal H4 ^ 2) :
    ∃ (i : Code) (e : T4 ≃ₐ[ℂ] T4),
      Ideal.map e (Ideal.span ({x,y} : Set T4)) = relations i := by
  obtain ⟨p,A,hp,hA⟩ := OneRelation.quadratic_lift (H := H4) rfl hx
  obtain ⟨t,B,ht,hB⟩ := OneRelation.quadratic_lift (H := H4) rfl hy
  let j := coords.symm.toLinearMap
  obtain ⟨i,g,h,hh⟩ := quadrics (A.comp j) (B.comp j)
  let G := (coords.trans g).trans coords.symm
  obtain ⟨e,he⟩ := OneRelation.substitute (H := H4) G
  obtain ⟨p',hp',hA'⟩ := he p
  obtain ⟨t',ht',hB'⟩ := he t
  refine ⟨i,e,?_⟩
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,← hp,← ht]
  change Ideal.span ({e (proj p),e (proj t)} : Set T4) = _
  rw [show e (proj p) = proj p' from hp',show e (proj t) = proj t' from ht']
  apply span_model h
  intro v
  exact (congrArg₂ Prod.mk ((hA' v).trans (hA (G v)))
    ((hB' v).trans (hB (G v)))).trans (hh (coords v))

theorem classify {A : LocalModel} (h : HasHilbert A H4) :
    ∃ i : Code, Nonempty (A.carrier ≃ₐ[ℂ] (T4 ⧸ relations i)) := by
  obtain ⟨f,hf,hk,_⟩ := h.exists_trunc_projection
  obtain ⟨x,hx,y,hy,he⟩ := two_generators h f hf hk
  obtain ⟨i,e,hi⟩ := normalize_relations hx hy
  exact ⟨i,⟨(Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    (Ideal.quotientEquivAlg (RingHom.ker f) (relations i) e (by rw [he];exact hi.symm))⟩⟩

end HilbertModality.Conics

namespace HilbertModality
open Conics

theorem finite_134 : FinitelyManyClasses [1,3,4] := by
  exact FinitelyManyClasses.of_models (fun i ↦ T4 ⧸ relations i) fun _ ha ↦ Conics.classify ha

end HilbertModality
