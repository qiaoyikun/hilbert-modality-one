import HilbertModality.FlagPowers
import HilbertModality.LayerSpace
import HilbertModality.FlagLaw

/-! On the annihilator of the square, the chain contributes no products. -/
noncomputable section
namespace HilbertModality.FlagPencil
open Module Drop
variable {e d i j : ℕ} (B : Frame e 3 d)

variable {B} {c c' : Coeff}

theorem vanish (he : 3 ≤ e) {v} (hv : product B c (P B 1) v = 0) :
    B.repr v (.inl ⟨0,by omega⟩) = 0 := by
  have hr : (B.coord (.inl ⟨2,by omega⟩)).comp (product B c (P B 1)) =
      B.coord (.inl ⟨0,by omega⟩) := by
    apply B.ext
    rintro (a|a|a) <;> rw [LinearMap.comp_apply]
    · rw [← P_fin,pp']
      unfold P
      split
      · simp [Basis.coord_apply,Finsupp.single_apply,Fin.ext_iff,
          show 1+a.val+1=2 ↔ a.val=0 by omega]
      simp [Basis.coord_apply,Finsupp.single_apply,Fin.ext_iff,show a.val ≠ 0 by omega]
    · rw [show B (.inr (.inl a)) = V B a from rfl,pv]
      simp [Basis.coord_apply,Finsupp.single_apply,V]
    · rw [← z_fin,symm,zz']
      simp [Basis.coord_apply,Finsupp.single_apply,Z]
  rw [← Basis.coord_apply,← hr,LinearMap.comp_apply,hv,map_zero]

theorem recover (he : 3 ≤ e) {u v}
    (hu : ∀ x ∈ powerFromOne (product B c) 1, product B c x u = 0)
    (hv : ∀ x ∈ powerFromOne (product B c) 1, product B c x v = 0) :
    product B c u v = out B (Quad.pairing c (component B u) (component B v)) := by
  have hv' := vanish he (hv _ (pure_le B c 1 (pmem B le_rfl)))
  have hs : v ∈ Submodule.span ℂ (B '' {a | a ≠ .inl ⟨0,by omega⟩}) := by
    apply B.mem_span_image.mpr
    intro i hi
    rintro rfl
    exact Finsupp.mem_support_iff.mp hi hv'
  suffices hl : Submodule.span ℂ (B '' {a | a ≠ .inl ⟨0,by omega⟩}) ≤
      LinearMap.ker (chain B u) by
    rw [formula,show chain B u v = 0 from hl hs,zero_add]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change chain B u (B a) = 0
  rw [chain_comm]
  cases a with
  | inr a => rw [silent];rfl
  | inl a =>
    simp [Fin.ext_iff] at ha
    rw [← P_fin]
    have heq := hu _ (pure_le B c 1 (pmem B (by omega : 1 ≤ a.val)))
    simpa [formula,cp] using heq

variable (he : 3 ≤ e) (hc : c ∈ Quad.good 3 2) (hc' : c' ∈ Quad.good 3 2)
    {g : Vec d ≃ₗ[ℂ] Vec d} (hg : ∀ u v, g (product B c u v) = product B c' (g u) (g v))
include he hc' hg in
theorem kill (a : Fin 3) (x) (hx : x ∈ powerFromOne (product B c) 1) :
    product B c x (g.symm (V B a)) = 0 := by
  have hr : TopLayer.Respects (product B c) (product B c') g.toLinearMap := hg
  have hm : g x ∈ powerFromOne (product B c') 1 := by
    rw [← hr.powers g.surjective]
    exact ⟨x,hx,rfl⟩
  apply g.injective
  rw [hg,g.apply_symm_apply,map_zero,symm]
  rw [square B he hc'] at hm
  obtain ⟨w,hw,y,hy,hh⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← hh,map_add,map_smul,symm B c' _ (Z B),zz',smul_zero,add_zero]
  have hw' : component B w = 0 := by
    ext j
    exact entry B hw (a := .inr (.inl j)) (by simp [allowed])
  rw [formula,hw',V,silent]
  simp

end HilbertModality.FlagPencil

/-! The output matrix preserves the last radical power. -/
namespace HilbertModality.FlagPencil
open Module Drop
variable {e d i j : ℕ} (B : Frame e 3 d)

def read (he : 3 ≤ e) : Vec d →ₗ[ℂ] Vec 2 :=
  LinearMap.pi (fun i ↦ if i = 0 then B.coord (.inr (.inr ())) else
    B.coord (.inl ⟨e-1,by omega⟩))

theorem read_out (he : 3 ≤ e) (u) : read B he (out B u) = u := by
  ext i
  fin_cases i <;> simp [read,output,Z,Xtop,P,show e-1 < e by omega,
    Basis.coord_apply,Finsupp.single_apply]

variable {B} {c c' : Coeff}
theorem orbit (he : 3 ≤ e) (hc' : c' ∈ Quad.good 3 2)
    (ho : product B c' ∈ lawOrbit (product B c)) :
    ∃ z, Quad.transformed c z = c' ∧ z (.inr (1,0)) = 0 := by
  obtain ⟨g,hg⟩ := ho
  let A := fun i ↦ component B (g.symm (V B i))
  let F := (read B he).comp (g.toLinearMap.comp (out B))
  let z : Quad.Entries 3 2 → ℂ :=
    Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ F (basisVector p.1) p.2)
  have hb (v : Vec 2) (k : Fin 2) : ∑ l, v l * z (.inr (l,k)) = F v k := by
    have eq : ∑ l, v l • basisVector l = v := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
        (Pi.basisFun ℂ (Fin 2)).sum_repr v
    conv_rhs => rw [← eq]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  refine ⟨z,?_,?_⟩
  · funext ⟨a,k⟩
    induction a using Sym2.inductionOn with
    | _ i j =>
      rw [Quad.transformed_mk,hb]
      change read B he (g (out B (Quad.pairing c (component B (g.symm (V B i)))
        (component B (g.symm (V B j)))))) k = _
      rw [← recover he (kill he hc' hg i) (kill he hc' hg j),hg,
        g.apply_symm_apply,g.apply_symm_apply,vv,read_out]
      rfl
  · change read B he (g (out B (basisVector 1))) 0 = 0
    rw [out1]
    have hr : TopLayer.Respects (product B c) (product B c') g.toLinearMap := hg
    have hm : g (Xtop B) ∈ powerFromOne (product B c') (0+2) := by
      rw [← hr.powers g.surjective]
      exact ⟨_,pure_le B c _ (pmem B (by omega)),rfl⟩
    rw [powers B he hc'] at hm
    exact entry B hm (a := .inr (.inr ())) (by simp [allowed])
abbrev Params := (Fin 3 × Fin 3) ⊕ (Fin 2 ⊕ Unit)

def extend (z : Params → ℂ) : Quad.Entries 3 2 → ℂ :=
  Sum.elim (z ∘ Sum.inl) fun p ↦ if p.1 = 0 then z (.inr (.inl p.2))
    else if p.2 = 0 then 0 else z (.inr (.inr ()))

theorem extend_exists (z : Quad.Entries 3 2 → ℂ) (hz : z (.inr (1,0)) = 0) :
    ∃ w, extend w = z := by
  refine ⟨Sum.elim (z ∘ Sum.inl) (Sum.elim (fun i ↦ z (.inr (0,i)))
      (fun _ ↦ z (.inr (1,1)))),?_⟩
  funext a
  rcases a with a|⟨a,b⟩
  · rfl
  fin_cases a <;> fin_cases b <;> simp [extend,hz]

theorem scaled (c : Quad.Index 3 2 → ℂ) :
    affineDim ((fun z ↦ Quad.transformed c (extend z)) '' {z | ∃ i, z (.inl i) ≠ 0})
      ≤ natDim 11 := by
  have hp (a : Quad.Entries 3 2) : PolyOn id (fun z ↦ extend z a) := by
    rcases a with a|⟨i,j⟩
    · exact PolyOn.coord id (Sum.inl a : Params)
    fin_cases i <;> fin_cases j <;> simp [extend] <;>
      first | exact PolyOn.const id _ | exact PolyOn.coord id _
  have hp' (i) : PolyOn id (fun z ↦ Quad.transformed c (extend z) i) := by
    obtain ⟨p,hp'⟩ := Quad.transformed_poly c i
    exact (PolyOn.eval (y := extend) hp p).congr fun z ↦ (hp' _).symm
  have hd : Fintype.card (Fin 3 × Fin 3) + Fintype.card (Fin 2 ⊕ Unit) - 1 = 11 := by
    simp
  rw [← hd]
  apply affineDim_scaling _ hp'
  intro z t ht
  refine Eq.trans (congrArg (Quad.transformed c) ?_) (Quad.transformed_scale c (extend z) t ht)
  funext a
  rcases a with a|⟨i,j⟩
  · rfl
  fin_cases i <;> fin_cases j <;> simp [extend]

theorem bound (he : 3 ≤ e) (γ : Law d) :
    affineDim {c ∈ Quad.good 3 2 | product B c ∈ lawOrbit γ} ≤ natDim 11 := by
  let S := {c ∈ Quad.good 3 2 | product B c ∈ lawOrbit γ}
  rcases S.eq_empty_or_nonempty with hem|⟨c,_,hc'⟩
  · change affineDim S ≤ _
    rw [hem,affineDim_empty]
    exact bot_le
  refine (affineDim_mono ?_).trans (scaled c)
  rintro c' ⟨h,h'⟩
  obtain ⟨z,hz,h0⟩ := orbit he h (lawOrbit_trans (lawOrbit_symm hc') h')
  obtain ⟨w,rfl⟩ := extend_exists z h0
  exact ⟨w,Quad.transformed_nonzero (c := c) (z := extend w) (by decide)
    (by rw [hz];exact h),hz⟩

theorem lower {s : ℕ} (hs : 1 ≤ s) : ModalityAtLeast (H s) 1 := by
  have hd : Fintype.card (Fin (radicalDim (H s))) = Fintype.card (Words (s+2) 3) := by
    simp [Words,radicalDim,H,block,List.sum_replicate]
    omega
  let D : Frame (s+2) 3 (radicalDim (H s)) :=
    (Pi.basisFun ℂ (Fin (radicalDim (H s)))).reindex (Fintype.equivOfCardEq hd)
  refine FamilyComparison.modality_of_parameters (k := 11) (f := product D)
    (Quad.good_constructible 3 2) (fun c hc ↦ mem_X D hs hc (associative D c)) ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp⟩ := poly D i
    exact ⟨p,fun x _ ↦ hp x⟩
  · exact fun γ _ ↦ bound (B := D) (by omega) γ
  · rw [Quad.good_dim (by decide : 2 ≤ monomialCount 3 2),natDim_le_natDim]
    decide

end HilbertModality.FlagPencil
