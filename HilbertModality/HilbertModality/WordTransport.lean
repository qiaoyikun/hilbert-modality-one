import HilbertModality.RowCounting

/-! Constructibility for isomorphisms with prescribed coordinates on the generators. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {ι κ : Type} {d : ℕ}

section
variable {R S : System}

theorem Model.matching (B C : Model H R) :
    ∃ g : Space H ≃ₗ[ℂ] Space H, ∀ a, 0 < a.card → g (B.val a) = C.val a := by
  have hv (X Y : Model H R) : ∃ L : Space H →ₗ[ℂ] Space H,
      ∀ a, 0 < a.card → L (X.val a) = Y.val a := by
    choose f hf he using fun j : Fin (radicalDim H) ↦ Y.coords.complete (LinearMap.proj j)
    choose L hL using fun j ↦ X.coords.observed (f j) (hf j)
    exact ⟨LinearMap.pi L,fun a ha ↦ funext fun j ↦ (hL j a ha).trans (he j _).symm⟩
  obtain ⟨L,hL⟩ := hv B C
  obtain ⟨M,hM⟩ := hv C B
  refine ⟨LinearEquiv.ofLinear L M ?_ ?_,hL⟩
  · apply on_words C.gen
    intro a ha
    rw [LinearMap.comp_apply,hM _ ha,hL _ ha,LinearMap.id_apply]
  apply on_words B.gen
  intro a ha
  rw [LinearMap.comp_apply,hL _ ha,hM _ ha,LinearMap.id_apply]

theorem Arrow.of_table {B : Model H R} {C : Model H S}
    (g : Space H ≃ₗ[ℂ] Space H) (h : Table (g ∘ B.val) C.law) :
    ∃ u : Arrow B C, u.g = g := by
  let L := fun x ↦ g.toLinearMap.comp (B.law x)
  let M := fun x ↦ (C.law (g x)).comp g.toLinearMap
  refine ⟨⟨g,?_⟩,rfl⟩
  intro x y
  suffices he : L x = M x from DFunLike.congr_fun he y
  apply on_words B.gen
  intro b hb
  have hl : g.toLinearMap.comp (B.law.flip (B.val b)) =
      (C.law.flip (g (B.val b))).comp g.toLinearMap := by
    apply on_words B.gen
    intro a ha
    change g (B.law (B.val a) (B.val b)) = _
    rw [B.tab _ _ ha hb]
    exact (h a b ha hb).symm
  exact DFunLike.congr_fun hl x

end

namespace Motion
variable {R : (ι → ℂ) → System} {P : Set (ι → ℂ)} {S : System}

abbrev Index (ι : Type) (d : ℕ) := ι ⊕ (Bool × Fin d × Fin d)

def move (z : Index ι d → ℂ) (b : Bool) : Vec d →ₗ[ℂ] Vec d where
  toFun u k := ∑ i, u i * z (.inr (b,i,k))
  map_add' u v := by funext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by funext k; simp [Finset.mul_sum, mul_assoc]

theorem poly_move (b : Bool) {u : (Index ι d → ℂ) → Vec d}
    (hu : ∀ i, PolyOn id (fun z ↦ u z i)) (k : Fin d) :
    PolyOn id (fun z ↦ move z b (u z) k) :=
  PolyOn.sum (f := fun z i ↦ u z i * z (.inr (b,i,k)))
    (fun i ↦ (hu i).mul (PolyOn.coord id (Sum.inr (b,i,k) : Index ι d)))

def record (x : ι → ℂ) (g : Vec d ≃ₗ[ℂ] Vec d) : Index ι d → ℂ :=
  Sum.elim x (fun (b,i,k) ↦ if b then g (basisVector i) k else g.symm (basisVector i) k)

theorem eval_linear (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) (k : Fin d) :
    ∑ i, u i * g (basisVector i) k = g u k := by
  have he : ∑ j, u j • basisVector j = u := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr u
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem forward (x : ι → ℂ) (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) :
    move (record x g) true u = g u := funext (eval_linear g u)

theorem backward (x : ι → ℂ) (g : Vec d ≃ₗ[ℂ] Vec d) (u : Vec d) :
    move (record x g) false u = g.symm u := funext (eval_linear g.symm u)

def space (v : (ι → ℂ) → W → Vec d) (m : Law d) : Set (Index ι d → ℂ) :=
  {z | (∀ b u, move z b (move z (!b) u) = u) ∧ Table ((move z true) ∘ v (z ∘ Sum.inl)) m}

theorem poly_image {v : (ι → ℂ) → W → Vec d} (hv : ∀ a j, PolyOn id (fun x ↦ v x a j))
    (a : W) (j : Fin d) : PolyOn id fun z : Index ι d → ℂ ↦ move z true (v (z ∘ Sum.inl) a) j := by
  refine poly_move true (u := fun z ↦ v (z ∘ Sum.inl) a) (fun i ↦ ?_) j
  obtain ⟨p,hp⟩ := hv a i
  exact (PolyOn.eval (y := fun z : Index ι d → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _) p).congr fun z ↦ (hp (z ∘ Sum.inl)).symm

theorem algebraic {v : (ι → ℂ) → W → Vec d} (hv : ∀ a j, PolyOn id (fun x ↦ v x a j))
    (m : Law d) : AlgebraicSet (space v m) := by
  let t := fun (z : Index ι d → ℂ) a ↦ move z true (v (z ∘ Sum.inl) a)
  have ht (a j) : PolyOn id (fun z ↦ t z a j) := poly_image hv a j
  change AlgebraicSet ({z : Index ι d → ℂ | ∀ b u, move z b (move z (!b) u) = u} ∩
    {z | Table (t z) m})
  apply AlgebraicSet.inter
  · refine algebraic_forall fun b ↦ algebraic_forall fun u ↦ ?_
    have hu (i) : PolyOn id (fun z : Index ι d → ℂ ↦ move z (!b) u i) :=
      poly_move _ (u := fun _ ↦ u) (fun _ ↦ .const _ _) i
    exact algebraic_vec_eq (f := fun z ↦ move z b (move z (!b) u)) (g := fun _ ↦ u)
      (poly_move _ (u := fun z ↦ move z (!b) u) hu) (fun _ ↦ .const _ _)
  let A := {a : W // 0 < a.card}
  convert (algebraic_forall (P := fun z (i : A × A) ↦
    m (t z i.1.val) (t z i.2.val) = t z (i.1.val+i.2.val)) (fun i ↦
      algebraic_vec_eq (PolyOn.law_apply (β := fun _ ↦ m) (u := fun z ↦ t z i.1.val)
        (v := fun z ↦ t z i.2.val) (fun _ ↦ .const _ _) (ht _) (ht _)) (ht _))) using 1
  ext z
  constructor
  · exact fun h i ↦ h _ _ i.1.property i.2.property
  exact fun h i j hi hj ↦ h (⟨i,hi⟩,⟨j,hj⟩)

theorem linear {Ω : Type} {x : Ω → ι → ℂ} {u : Ω → Vec d}
    (hu : ∀ i, PolyOn x (fun t ↦ u t i)) (L : Vec d →ₗ[ℂ] ℂ) :
    PolyOn x fun t ↦ L (u t) :=
  PolyOn.linear_apply hu (LinearMap.pi (fun _ : Fin 1 ↦ L)) 0

def fiber (P : Set (ι → ℂ)) (R : (ι → ℂ) → System) (C : Model H S)
    (i : κ → ℕ) (L : κ → Space H →ₗ[ℂ] ℂ) : Relation κ ι :=
  fun a ↦ {x ∈ P | ∃ B : Model H (R x), ∃ u : Arrow B C,
    ∀ j, L j (u.g (B.val {i j})) = a j}

variable [Fintype ι] [Fintype κ]

theorem graph_def (hp : ConstructibleSet P) (hv : ∀ x ∈ P, Valid H (R x))
    (h : Vary H P R) (C : Model H S) (i : κ → ℕ) (L : κ → Space H →ₗ[ℂ] ℂ) :
    ConstructibleSet (graph (fiber P R C i L)) := by
  obtain ⟨v,hv',hc⟩ := h.values hv
  let X := Index ι (radicalDim H)
  let π := fun z : X → ℂ ↦ z ∘ Sum.inl
  have hp' : ConstructibleSet (π ⁻¹' P) :=
    hp.preimage (f := π) (fun j ↦ PolyOn.coord id (Sum.inl j : X))
  let F := fun z : X → ℂ ↦
    Sum.elim (fun j ↦ L j (move z true (v (π z) {i j}))) (π z)
  have hF (a) : PolyOn id fun z ↦ F z a := by
    rcases a with j|j
    · exact linear (poly_image hv' _) (L j)
    exact PolyOn.coord id (Sum.inl j : X)
  convert (hp'.inter (algebraic hv' C.law).constructible).image hF using 1
  ext z
  constructor
  · rintro ⟨hz,B,u,he⟩
    let x := z ∘ Sum.inr
    obtain ⟨D,hD⟩ := Coordinates.model (hv x hz) (hc x hz)
    obtain ⟨g,hg⟩ := D.matching B
    let G := g.trans u.g
    have ht (a : W) (ha : 0 < a.card) : G (v x a) = u.g (B.val a) := by
      rw [← hD,LinearEquiv.trans_apply,hg a ha]
    refine ⟨record x G,⟨hz,?_,?_⟩,?_⟩
    · intro b w
      cases b <;> simp [forward,backward]
    · change Table (move (record x G) true ∘ v x) C.law
      intro a b ha hb
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,forward,forward,forward,
        ht a ha,ht b hb,ht _ (by simp;omega),← u.mult,B.tab a b ha hb]
    funext j
    rcases j with j|j
    · change L j (move (record x G) true (v x {i j})) = _
      rw [forward,ht _ (by simp)]
      exact he _
    rfl
  rintro ⟨w,⟨hw,ht,hg⟩,rfl⟩
  obtain ⟨B,hB⟩ := Coordinates.model (hv _ hw) (hc _ hw)
  let g : Space H ≃ₗ[ℂ] Space H := LinearEquiv.ofLinear (move w true) (move w false)
    (LinearMap.ext (ht true)) (LinearMap.ext (ht false))
  have he : Table (g ∘ B.val) C.law := by rw [hB];exact hg
  obtain ⟨u,hu⟩ := Arrow.of_table g he
  refine ⟨hw,B,u,fun j ↦ ?_⟩
  rw [hu,hB]
  rfl
end Motion
end HilbertModality.Rows
