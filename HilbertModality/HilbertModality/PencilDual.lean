import HilbertModality.PencilFour
import HilbertModality.ParametricIdeals

/-! Pencils of quadratic relations on four generators. -/
noncomputable section
namespace HilbertModality.Pencil4
open Module Conics
open MvPolynomial

def basis : Vec 4 ≃ₗ[ℂ] U :=
  let p : Vec 4 →ₗ[ℂ] U :=
    (LinearMap.proj 0).prod ((LinearMap.proj 1).prod
      ((LinearMap.proj 2).prod (LinearMap.proj 3)))
  have hi : Function.Injective p := by
    intro x y h
    change (x 0,x 1,x 2,x 3) = (y 0,y 1,y 2,y 3) at h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  LinearEquiv.ofBijective p ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [U,V,W,Vec,finrank_prod])).mp hi⟩

abbrev H8 : HF := [1,4,8]
abbrev T8 := Trunc H8
def proj : Poly 4 →ₐ[ℂ] T8 := Ideal.Quotient.mkₐ ℂ (cutoff H8)

/-- Take all linear combinations of the two scalar coordinates of the model. -/
def relations (i : Label) (u : ℂ) : Ideal T8 :=
  Ideal.span {z | ∃ (p : Poly 4) (l : W →ₗ[ℂ] ℂ), proj p = z ∧
    ∀ v : Vec 4, MvPolynomial.eval v p = l (rep i u (basis v))}

theorem span_model {i : Label} {u : ℂ} (h : W ≃ₗ[ℂ] W) (p t : Poly 4)
    (he : ∀ v : Vec 4, (MvPolynomial.eval v p, MvPolynomial.eval v t) =
      h (rep i u (basis v))) :
    Ideal.span ({proj p,proj t} : Set T8) = relations i u := by
  exact span_coordinates proj (fun v ↦ rep i u (basis v)) h p t he

theorem two_generators {A : LocalModel} (h : HasHilbert A H8)
    (f : T8 →ₐ[ℂ] A.carrier) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ plusIdeal H8 ^ 2) :
    ∃ x ∈ plusIdeal H8 ^ 2, ∃ y ∈ plusIdeal H8 ^ 2,
      RingHom.ker f = Ideal.span {x,y} := by
  refine kernel_pair h ?_ f hf hk
  change finrank ℂ (Trunc [1,4,8]) = _
  rw [trunc_rank_three 4 8 (by decide)]
  rfl

theorem normalize_relations {x y : T8} (hx : x ∈ plusIdeal H8 ^ 2)
    (hy : y ∈ plusIdeal H8 ^ 2) :
    ∃ (i : Label) (u : ℂ) (e : T8 ≃ₐ[ℂ] T8),
      Ideal.map e (Ideal.span ({x,y} : Set T8)) = relations i u := by
  obtain ⟨p,A,hp,hA⟩ := OneRelation.quadratic_lift (H := H8) rfl hx
  obtain ⟨t,B,ht,hB⟩ := OneRelation.quadratic_lift (H := H8) rfl hy
  let j := basis.symm.toLinearMap
  obtain ⟨i,u,g,h,hh⟩ := classify (A.comp j) (B.comp j)
  let G := (basis.trans g).trans basis.symm
  obtain ⟨e,he⟩ := OneRelation.substitute (H := H8) G
  obtain ⟨p',hp',hA'⟩ := he p
  obtain ⟨t',ht',hB'⟩ := he t
  refine ⟨i,u,e,?_⟩
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,← hp,← ht]
  change Ideal.span ({e (proj p),e (proj t)} : Set T8) = _
  rw [show e (proj p) = proj p' from hp',show e (proj t) = proj t' from ht']
  apply span_model h
  intro v
  exact (congrArg₂ Prod.mk ((hA' v).trans (hA (G v)))
    ((hB' v).trans (hB (G v)))).trans (hh (basis v))

theorem dualForm {A : LocalModel} (h : HasHilbert A H8) :
    ∃ i u, Nonempty (A.carrier ≃ₐ[ℂ] (T8 ⧸ relations i u)) := by
  obtain ⟨f,hf,hk,_⟩ := h.exists_trunc_projection
  obtain ⟨x,hx,y,hy,he⟩ := two_generators h f hf hk
  obtain ⟨i,u,e,hi⟩ := normalize_relations hx hy
  exact ⟨i,u,⟨(Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    (Ideal.quotientEquivAlg (RingHom.ker f) (relations i u) e (by rw [he];exact hi.symm))⟩⟩

theorem poly (k : Label) (u : ℂ) :
    ∃ p q : Poly 4, ∀ v, (MvPolynomial.eval v p,MvPolynomial.eval v q) = rep k u (basis v) := by
  have hh : PolyOn id (fun v : Vec 4 ↦ (rep k u (basis v)).1) ∧
      PolyOn id (fun v : Vec 4 ↦ (rep k u (basis v)).2) := by
    rcases k with ⟨⟨r,s,t,a,b,c,d,e⟩,i,j⟩|⟨a,b,c,d,e,f,g,h⟩ <;>
      change PolyOn id (fun v : Vec 4 ↦ (rep _ u (v 0,v 1,v 2,v 3)).1) ∧
        PolyOn id (fun v : Vec 4 ↦ (rep _ u (v 0,v 1,v 2,v 3)).2) <;>
      simp only [rep,model,Prod.fst_add,Prod.snd_add] <;> constructor
    all_goals
      repeat' first
        | exact PolyOn.const id _
        | exact PolyOn.coord id _
        | apply PolyOn.add
        | apply PolyOn.mul
  obtain ⟨⟨p,hp⟩,q,hq⟩ := hh
  exact ⟨p,q,fun v ↦ Prod.ext (hp v).symm (hq v).symm⟩

theorem dualLines (k : Label) :
    ∃ p q : Bool → T8, ∀ u : ℂ,
      relations k u = Ideal.span (Set.range fun i ↦ p i+u • q i) := by
  obtain ⟨a,b,h⟩ := poly k 0
  obtain ⟨c,d,g⟩ := poly k 1
  let p : Bool → T8 := fun i ↦ if i then proj a else proj b
  let q : Bool → T8 := fun i ↦ if i then proj (c-a) else proj (d-b)
  refine ⟨p,q,?_⟩
  intro u
  have he : Ideal.span ({proj (a+u • (c-a)),proj (b+u • (d-b))} : Set T8) =
      relations k u := by
    apply span_model (LinearEquiv.refl ℂ W)
    intro v
    rw [LinearEquiv.refl_apply,rep_line k u,← h,← g]
    simp [Algebra.smul_def]
  rw [← he,map_add,map_add,map_smul,map_smul]
  apply congrArg Ideal.span
  ext z
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  rintro ⟨i,rfl⟩
  cases i
  · exact .inr rfl
  exact .inl rfl

theorem dualUpper : ModalityAtMost [1,4,8] 1 := by
  choose p q he using dualLines
  apply Parametric.lines (H := H8) p q
  intro A ha
  obtain ⟨k,u,h⟩ := dualForm ha
  exact ⟨k,u,by rw [← he];exact h⟩
end HilbertModality.Pencil4
