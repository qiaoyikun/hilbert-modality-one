import HilbertModality.ExtraBounds

/-! With a single extra generator its scalar can be absorbed in the
tangent matrix by taking a root. This saves a parameter even at zero. -/
noncomputable section
namespace HilbertModality.Extra
open TopLayer

variable {b d p q e n u : ℕ} {E : Vec b ≃ₗ[ℂ] Vec d × Vec 1}
    {T : Vec d ≃ₗ[ℂ] Vec p × Vec q} {β : Law d} {U : Vec d ≃ₗ[ℂ] Vec n × Vec u}


theorem single_bound (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥)
    (hi : ∀ x, (∀ y, β x y ∈ powerFromOne β 2) → x ∈ powerFromOne β 1)
    (γ : Law b) :
    affineDim {c ∈ Set.univ | law E T β c ∈ lawOrbit γ} ≤ natDim (n*n) := by
  classical
  let S := {c ∈ Set.univ | law E T β c ∈ lawOrbit γ}
  rcases S.eq_empty_or_nonempty with hem | ⟨c,_,hc⟩
  · change affineDim S ≤ _
    rw [hem,affineDim_empty]
    exact bot_le
  choose a hp hscale hf using fun i : Fin q ↦ graded_computes hU hU ha e (top hT (basisVector i))
  let f := fun i z ↦ down T (a i z)
  have hpoly := polynomial c f (fun i ↦ PolyOn.linear_apply (u := a i) (hp i) (down T))
  let point := fun m : Mat n n ↦ Sum.elim (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ)) m
  have hp' (j : Quad.Entries 1 n) : PolyOn id (fun m ↦ point m j) := by
    rcases j with j|j
    · exact PolyOn.const id _
    · exact PolyOn.coord id _
  have hp'' (i) : PolyOn id (fun m ↦ Quad.transformed c (matrices f (point m)) i) := by
    obtain ⟨p,hp⟩ := hpoly i
    exact (PolyOn.eval (y := point) hp' p).congr fun m ↦ (hp _).symm
  have hu := affineDim_polynomial_image Set.univ
    (f := fun m ↦ Quad.transformed c (matrices f (point m))) hp''
  rw [univ_dim,Fintype.card_prod,Fintype.card_fin] at hu
  refine (affineDim_mono ?_).trans hu
  rintro c' ⟨_,hc'⟩
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hc) hc'
  let F := blockMap E g
  let B := (down T).comp (F.comp (up T))
  let z : Quad.Entries 1 n → ℂ := Sum.elim (entries (lastMap E g.symm)) (tangent U U F)
  have hb : (fun ij : Fin q × Fin q ↦ matrices f z (.inr ij)) = entries B := by
    funext ⟨i,j⟩
    have hh := hf i F (graded hT he hg)
    rw [hn,Submodule.mem_bot,sub_eq_zero] at hh
    change down T (a i (tangent U U F)) j = down T (F (up T (basisVector i))) j
    rw [hh]
  let t := z (.inl (0,0))
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t*t) (by omega : 0 < e+1)
  let m := tangent U U F
  have hw : Quad.transformed c (matrices f (point (r • m))) =
      Quad.transformed c (matrices f z) := by
    have hcol (i) : Quad.column (matrices f z) i =
        t • Quad.column (matrices f (point (r • m))) i := by
      funext j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i j
      change t = t * 1
      rw [mul_one]
    funext ⟨v,l⟩
    induction v using Sym2.inductionOn with
    | _ i j =>
      rw [Quad.transformed_mk,Quad.transformed_mk,hcol i,hcol j]
      apply Finset.sum_congr rfl
      intro u _
      have heq : matrices f (point (r • m)) (.inr (u,l)) =
          t*t * matrices f z (.inr (u,l)) := by
        change down T (a u (r • m)) l = t*t * down T (a u m) l
        rw [hscale,hr,map_smul,Pi.smul_apply,smul_eq_mul]
      simp only [heq,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
      ring
  refine ⟨r • m,Set.mem_univ _,hw.trans ?_⟩
  funext ⟨v,l⟩
  induction v using Sym2.inductionOn with
  | _ i j =>
    let w := Quad.pairing c (lastMap E g.symm (basisVector i)) (lastMap E g.symm (basisVector j))
    change (∑ t, w t * matrices f z (.inr (t,l))) = _
    refine (apply_eq (fun ij : Fin q × Fin q ↦ matrices f z (.inr ij)) w l).symm.trans ?_
    rw [hb,entries_apply]
    have hr := recover hT he hs ha hn hi hg (basisVector i) (basisVector j)
    rw [Quad.pairing_basis] at hr
    exact congrFun hr.symm l

end HilbertModality.Extra

namespace HilbertModality
open Module TopLayer
variable {n q r : ℕ} {L : HF}

theorem single_extra_lower (ha : Admissible (seq n L q)) (he : 1 ≤ L.length)
    (hmin : ∀ a < n, monomialCount a 2 < coeff (seq n L q) 2)
    (hd : r + n*n ≤ q) :
    ModalityAtLeast (seq (n+1) L q) r := by
  obtain ⟨β,hb⟩ := ha.nonempty_X
  obtain ⟨U,hU⟩ := split_first hb
  obtain ⟨T,hT⟩ := split_last hb
  have hn := hb.2.2.2.1
  rw [degree] at hn
  let E : Vec (radicalDim (seq (n+1) L q)) ≃ₗ[ℂ] Vec (radicalDim (seq n L q)) × Vec 1 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [size,size]; simp [Vec,finrank_prod]; omega)
  refine FamilyComparison.modality_of_parameters (k := n*n)
    (f := Extra.law E T β) constructible_univ (fun c _ ↦ Extra.mem hb hT he E c) ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp⟩ := Extra.poly E T β i
    exact ⟨p,fun x _ ↦ hp x⟩
  · intro γ _
    exact Extra.single_bound hU hT (by omega) hb.2.1 hb.2.2.1 hn
      (fun _ hx ↦ intrinsic hb (by rw [degree];omega) hmin hx) γ
  · rw [Extra.univ_dim,Quad.card_index,natDim_le_natDim]
    rw [show monomialCount 1 2 = 1 by decide, one_mul]
    exact hd

end HilbertModality
