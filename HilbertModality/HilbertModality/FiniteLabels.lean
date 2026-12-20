import HilbertModality.OrbitPaths

/-! Finite labels are stationary under velocities tangent to a substitution orbit. -/
noncomputable section
namespace HilbertModality.Infinitesimal
open Module Fibers Rows
variable {ι : Type}
open Filter Polynomial

def Kills (D : ℂ →+ ℂ) (s : Set ℂ) : Prop := ∀ a ∈ s, D a = 0

theorem Kills.mono {D : ℂ →+ ℂ} {s t : Set ℂ} (h : Kills D s) (he : t ⊆ s) :
    Kills D t := fun a ha ↦ h a (he ha)

def Follows (f : (ι → ℂ) → ℂ) (s : Set ℂ) :=
  ∀ D : ℂ →+ ℂ, Leibniz D → Kills D s → ∀ (x : ι → ℂ) (g : ℂ → ι → ℂ),
    (∀ i, Arc (fun t ↦ g t i) (x i) (D (x i))) →
    Arc (fun t ↦ f (g t)) (f x) (D (f x))

theorem mvEval (p : MvPolynomial ι ℂ) :
    ∃ s : Set ℂ, s.Finite ∧ Follows (fun x ↦ MvPolynomial.eval x p) s := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c},Set.finite_singleton _,?_⟩
    intro D _ he x g _
    simp only [MvPolynomial.eval_C,he c rfl]
    exact Arc.const _
  | add p q hp hq =>
    obtain ⟨s,hs,hp⟩ := hp
    obtain ⟨t,ht,hq⟩ := hq
    refine ⟨_,hs.union ht,?_⟩
    intro D hD he x g hg
    simp only [map_add]
    exact (hp D hD (he.mono Set.subset_union_left) x g hg).add
      (hq D hD (he.mono Set.subset_union_right) x g hg)
  | mul_X p i hp =>
    obtain ⟨s,hs,hp⟩ := hp
    refine ⟨_,hs,?_⟩
    intro D hD he x g hg
    simp only [map_mul,MvPolynomial.eval_X,hD _ _]
    exact (hp D hD he x g hg).mul (hg i)

open Line

def atLabel (p : Eqn ι) (x : ι → ℂ) (y : ℂ) := (specialize p x).eval y

theorem times_label (p : Eqn ι) (x : ι → ℂ) (y : ℂ) :
    atLabel (p * Polynomial.X) x y = atLabel p x y * y := by
  simp [atLabel,specialize]

theorem d_times (p : Eqn ι) (x : ι → ℂ) (y : ℂ) :
    atLabel (derivative (p * Polynomial.X)) x y =
      atLabel (derivative p) x y * y + atLabel p x y := by
  simp [atLabel,specialize,derivative_mul]

theorem labelRule (p : Eqn ι) :
    ∃ s : Set ℂ, s.Finite ∧
    ∀ D : ℂ →+ ℂ, Leibniz D → Kills D s → ∀ (x : ι → ℂ) (g : ℂ → ι → ℂ),
      (∀ i, Arc (fun t ↦ g t i) (x i) (D (x i))) → ∀ y,
      Arc (fun t ↦ atLabel p (g t) y) (atLabel p x y)
        (D (atLabel p x y) - atLabel (derivative p) x y * D y) := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨s,hs,hc⟩ := mvEval c
    refine ⟨_,hs,?_⟩
    intro D hD he x g hg y
    simpa [atLabel,specialize] using hc D hD he x g hg
  | add p q hp hq =>
    obtain ⟨s,hs,hp⟩ := hp
    obtain ⟨t,ht,hq⟩ := hq
    refine ⟨_,hs.union ht,?_⟩
    intro D hD he x g hg y
    have h := (hp D hD (he.mono Set.subset_union_left) x g hg y).add
      (hq D hD (he.mono Set.subset_union_right) x g hg y)
    refine h.congr (fun _ ↦ by simp [atLabel,specialize]) (by simp [atLabel,specialize]) ?_
    simp only [map_add,atLabel,specialize,Polynomial.map_add,eval_add]
    ring
  | monomial n a hp =>
    obtain ⟨s,hs,hp⟩ := hp
    refine ⟨_,hs,?_⟩
    intro D hD he x g hg y
    rw [pow_succ,← mul_assoc]
    simp only [d_times,times_label,hD _ _]
    exact ((hp D hD he x g hg y).mul (Arc.const y)).congr (fun _ ↦ rfl) rfl (by ring)

def SimpleAt (p : Eqn ι) (x : ι → ℂ) (y : ℂ) :=
  atLabel p x y = 0 ∧ atLabel (derivative p) x y ≠ 0

theorem simpleRoots (p : Eqn ι) :
    ∃ G : Set (Eqn ι), G.Finite ∧
      ∀ x y, specialize p x ≠ 0 → atLabel p x y = 0 → ∃ q ∈ G, SimpleAt q x y := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hd
    refine ⟨∅,Set.finite_empty,?_⟩
    intro x y hn he
    simp only [atLabel,specialize,map_C,eval_C] at he
    exact (hn (by simp [specialize,he])).elim
  obtain ⟨G,hG,hg⟩ := simpleRoots (derivative p)
  refine ⟨_,hG.insert p,?_⟩
  intro x y hn he
  by_cases hd' : atLabel (derivative p) x y = 0
  · have hu : specialize (derivative p) x ≠ 0 := by
      intro hz
      rw [specialize,← derivative_map] at hz
      obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_of_derivative_eq_zero hz)
      change C c = specialize p x at hc
      rw [atLabel,← hc,eval_C] at he
      exact hn (by rw [← hc,he,map_zero])
    obtain ⟨q,hq,h⟩ := hg x y hu hd'
    exact ⟨q,Set.mem_insert_of_mem _ hq,h⟩
  exact ⟨p,Set.mem_insert _ _,he,hd'⟩
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hd

theorem equations [Fintype ι] {S : Set (ι ⊕ Unit → ℂ)} (hs : ConstructibleSet S) :
    ∃ G : Set (Eqn ι), G.Finite ∧ ∀ x, (lineFiber S x).Finite →
      ∀ y ∈ lineFiber S x, ∃ p ∈ G, SimpleAt p x y := by
  obtain ⟨F,hF,hf⟩ := (Line.description hs).2
  choose G hG hg using simpleRoots (ι := ι)
  refine ⟨_,hF.biUnion (t := G) (fun i _ ↦ hG i),?_⟩
  intro x ht y hy
  obtain ⟨p,hp,hn,he⟩ := hf x ht y hy
  obtain ⟨q,hq,hu⟩ := hg p x y hn he
  exact ⟨_,Set.mem_biUnion hp hq,hu⟩

/-- Equations for a finite label that persist under every generic change of basis
force the label to be stationary. -/
theorem fixed [Fintype ι] {S : Set (ι ⊕ Unit → ℂ)} (hs : ConstructibleSet S) :
    ∃ C : Set ℂ, C.Finite ∧ ∀ (U : Set (ι → ℂ)), U.Nonempty → ∀ y,
    (∀ x ∈ U, (lineFiber S x).Finite ∧ y ∈ lineFiber S x) →
    ∀ D : ℂ →+ ℂ, Leibniz D → Kills D C →
    (∀ x ∈ U, ∃ g : ℂ → ι → ℂ, (∀ᶠ t in cofinite, g t ∈ U) ∧
      ∀ i, Arc (fun t ↦ g t i) (x i) (D (x i))) → D y = 0 := by
  obtain ⟨G,hG,he⟩ := equations hs
  choose C hC hc using labelRule (ι := ι)
  refine ⟨_,hG.biUnion (t := C) (fun p _ ↦ hC p),?_⟩
  intro U hu y hy D hD hd ha
  let F := fun x ↦ {p ∈ G | atLabel p x y ≠ 0}
  have hf : (F '' U).Finite := hG.powerset.subset (by
    rintro _ ⟨x,_,rfl⟩
    exact Set.mem_powerset fun _ h ↦ h.1)
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := Set.Finite.exists_maximalFor id _ hf (hu.image F)
  obtain ⟨g,hg,h⟩ := ha x hx
  have hw (p) (hp : p ∈ G) :=
    hc p D hD (hd.mono (fun _ h ↦ Set.mem_biUnion hp h)) x g h y
  have hmax : ∀ᶠ t in cofinite, F x ⊆ F (g t) := by
    rw [show (fun t ↦ F x ⊆ F (g t)) = (fun t ↦ ∀ p ∈ F x, p ∈ F (g t)) from rfl,
      eventually_all_finite (hG.subset (show F x ⊆ G from fun _ h ↦ h.1))]
    intro p hp
    exact ((hw p hp.1).ne hp.2).mono fun t ht ↦ ⟨hp.1,ht⟩
  obtain ⟨p,hp,hp₀,hp₁⟩ := he x (hy x hx).1 _ (hy x hx).2
  have he' := (hw p hp).flat (by
    filter_upwards [hg,hmax] with t ht hu
    by_contra hn
    exact (hm (show F (g t) ∈ F '' U from ⟨_,ht,rfl⟩) hu
      (show p ∈ F (g t) from ⟨hp,hn⟩)).2 hp₀)
  rw [hp₀,map_zero,zero_sub,neg_eq_zero,mul_eq_zero] at he'
  exact he'.resolve_left hp₁
end HilbertModality.Infinitesimal
