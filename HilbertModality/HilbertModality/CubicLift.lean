import HilbertModality.QuadraticBounds

/-! Symmetric trilinear forms whose first contractions span the dual space. -/
noncomputable section
namespace HilbertModality.CubicForm
open Module
variable {n : ℕ}

abbrev Index (n : ℕ) := Sym (Fin n) 3
abbrev Form (n : ℕ) := Index n → ℂ
def idx (i j k : Fin n) : Index n := i ::ₛ j ::ₛ k ::ₛ Sym.nil
def flat (c : Form n) : Quad.Index n n → ℂ :=
  fun a ↦ Sym2.lift ⟨fun i j ↦ c (idx i j a.2),
    fun i j ↦ congrArg c (Sym.cons_swap i j _)⟩ a.1

theorem rep (a : Index n) : ∃ i j k, a = idx i j k := by
  obtain ⟨i,t,rfl⟩ := Sym.exists_eq_cons_of_succ a
  obtain ⟨j,u,rfl⟩ := Sym.exists_eq_cons_of_succ t
  obtain ⟨k,v,rfl⟩ := Sym.exists_eq_cons_of_succ u
  rw [Sym.eq_nil_of_card_zero v]
  exact ⟨i,j,k,rfl⟩

theorem flat_poly (a : Quad.Index n n) : PolyOn id (fun c : Form n ↦ flat c a) := by
  obtain ⟨a,k⟩ := a
  induction a using Sym2.inductionOn with
  | _ i j => exact PolyOn.coord id (idx i j k)

/-- Extra degree-two directions may be killed by every generator. -/
structure Lift (n w : ℕ) where
  ext : Form n → Quad.Index n w → ℂ
  pr : Vec w →ₗ[ℂ] Vec n
  onto : Function.Surjective pr
  recover : ∀ c a, pr (Quad.dir (ext c) a) = Quad.dir (flat c) a
  poly : ∀ a, PolyOn id (fun c ↦ ext c a)
  full : ∃ c, ext c ∈ Quad.good n w

variable {w : ℕ} (F : Lift n w)
def good := {c | F.ext c ∈ Quad.good n w}
theorem bad_algebraic : AlgebraicSet (good F)ᶜ := by
  let u := fun c : Form n ↦ Quad.dir (F.ext c)
  have hu (a i) : PolyOn id (fun c ↦ u c a i) := F.poly (a,i)
  have he : (good F)ᶜ =
      {c | finrank ℂ (Submodule.span ℂ (Set.range (u c))) < w} := by
    ext c
    let W := Submodule.span ℂ (Set.range (u c))
    change W ≠ ⊤ ↔ finrank ℂ W < w
    have hq : finrank ℂ (Vec w) = w := by simp [Vec]
    constructor
    · intro h
      exact (Submodule.finrank_lt h).trans_eq hq
    · intro h he
      rw [he, finrank_top, hq] at h
      exact lt_irrefl _ h
  rw [he]
  exact LawSpace.algebraic_rank_lt (u := u) hu w

theorem size : affineDim (good F) = natDim (monomialCount n 3) := by
  rw [Quad.dim_of_algebraic_compl (bad_algebraic F) F.full,
    Sym.card_sym_fin_eq_multichoose,Nat.multichoose_eq]
  rfl

theorem projected (c : Form n) (x y) :
    F.pr (Quad.pairing (F.ext c) x y) = Quad.pairing (flat c) x y := by
  simp only [Quad.pairing_expand,map_sum,map_smul,F.recover]

set_option maxHeartbeats 750000 in
theorem exists_lift (hn : n ≤ w) (hw : w ≤ monomialCount n 2) : Nonempty (Lift n w) := by
  classical
  let k := w-n
  have hcard : Fintype.card (Fin w) = Fintype.card (Fin n ⊕ Fin k) := by simp [k];omega
  let B := (Pi.basisFun ℂ (Fin w)).reindex (Fintype.equivOfCardEq hcard)
  let U : Vec n →ₗ[ℂ] Vec w := (Pi.basisFun ℂ (Fin n)).constr ℂ (fun i ↦ B (.inl i))
  let P : Vec w →ₗ[ℂ] Vec n := LinearMap.pi (fun i ↦ B.coord (.inl i))
  have hp : P.comp U = LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    rw [LinearMap.comp_apply,show U _ = B (.inl i) from Basis.constr_basis _ _ _ _]
    ext j
    simp [P,Basis.coord_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
  have hpu (x) : P (U x) = x := DFunLike.congr_fun hp x
  have hcast : Fintype.card (Fin k) ≤ Fintype.card {a : Sym2 (Fin n) // ¬a.IsDiag} := by
    rw [Sym2.card_subtype_not_diag,Fintype.card_fin,Fintype.card_fin]
    rw [show monomialCount n 2 = n + n.choose 2 by
      simp [monomialCount,Nat.choose_succ_succ]] at hw
    unfold k;omega
  obtain ⟨J⟩ := Function.Embedding.nonempty_of_card_le hcast
  let j := fun i ↦ (J i).val
  have hj : Function.Injective j := fun _ _ h ↦ J.injective (Subtype.ext h)
  let R := Function.extend j (fun i ↦ B (.inr i)) (fun _ ↦ 0)
  have hr (a) : P (R a) = 0 := by
    by_cases ha : ∃ i, j i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [show R (j i) = _ from hj.extend_apply _ _ i]
      ext l
      simp [P,Basis.coord_apply,Finsupp.single_apply]
    simp [R,Function.extend,ha]
  let f := fun (c : Form n) (a : Quad.Index n w) ↦
    (U (Quad.dir (flat c) a.1) + R a.1) a.2
  have hdir (c a) : Quad.dir (f c) a = U (Quad.dir (flat c) a) + R a := rfl
  refine ⟨f,P,fun x ↦ ⟨U x,hpu x⟩,?_,?_,?_⟩
  · intro c a
    rw [hdir,map_add,hpu,hr,add_zero]
  · rintro ⟨a,i⟩
    change PolyOn id (fun c : Form n ↦ U (Quad.dir (flat c) a) i + R a i)
    exact (PolyOn.linear_apply (u := fun c ↦ Quad.dir (flat c) a)
      (fun l ↦ flat_poly (a,l)) U i).add (PolyOn.const id (R a i))
  let c : Form n := fun a ↦ if ∃ i, a = idx i i i then 1 else 0
  have hs : Set.range B ⊆ Set.range (Quad.dir (f c)) := by
    rintro _ ⟨i,rfl⟩
    have diag (a b l : Fin n) :
        (∃ t, idx a b l = idx t t t) ↔ b = a ∧ l = a := by
      constructor
      · rintro ⟨t,h⟩
        have ha : a ∈ idx t t t := h ▸ (show a ∈ idx a b l by simp [idx])
        have hb : b ∈ idx t t t := h ▸ (show b ∈ idx a b l by simp [idx])
        have hl : l ∈ idx t t t := h ▸ (show l ∈ idx a b l by simp [idx])
        simp [idx] at ha hb hl
        exact ⟨hb.trans ha.symm,hl.trans ha.symm⟩
      rintro ⟨rfl,rfl⟩
      exact ⟨_,rfl⟩
    rcases i with i|i
    · refine ⟨s(i,i),?_⟩
      have hv : Quad.dir (flat c) s(i,i) = Pi.basisFun ℂ (Fin n) i := by
        ext l
        change c (idx i i l) = _
        simp [c,diag,Pi.single_apply]
      have hj' : ¬∃ a, j a = s(i,i) := by
        rintro ⟨a,he⟩
        exact (J a).property (by change (j a).IsDiag;rw [he,Sym2.mk_isDiag_iff])
      rw [hdir,hv,show R s(i,i) = 0 by simp [R,Function.extend,hj'],add_zero]
      exact Basis.constr_basis _ _ _ _
    · refine ⟨j i,?_⟩
      have hv (a : Sym2 (Fin n)) (ha : ¬a.IsDiag) : Quad.dir (flat c) a = 0 := by
        induction a using Sym2.inductionOn with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at ha
          ext l
          change c (idx a b l) = 0
          simp [c,diag,Ne.symm ha]
      rw [hdir,hv _ (J i).property,map_zero,zero_add]
      exact hj.extend_apply _ _ i
  have h := Submodule.span_mono (R := ℂ) hs
  rw [B.span_eq] at h
  exact ⟨c,top_unique h⟩

end HilbertModality.CubicForm
