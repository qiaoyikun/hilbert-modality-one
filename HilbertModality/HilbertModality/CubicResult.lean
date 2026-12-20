import HilbertModality.CubicSplit
import HilbertModality.SocleMonotone
import HilbertModality.ExtraOrbit

/-! A change of variables and the change of the socle coordinate
are accounted for by a single matrix. -/
noncomputable section
namespace HilbertModality.CubicForm
open Module
variable {n w d : ℕ}

open TopLayer

theorem scale (c : Form n) (r : ℂ) (x y z : Vec n) :
    tri c (r • x) (r • y) (r • z) = r^3 * tri c x y z := by
  simp only [tri,map_smul,LinearMap.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

set_option maxHeartbeats 550000 in
theorem tri_poly (c : Form n) (i j k : Fin n) :
    PolyOn id (fun A : Mat n n ↦ tri c (fun a ↦ A (i,a)) (fun a ↦ A (j,a))
      (fun a ↦ A (k,a))) := by
  simp only [tri,dotProduct,Quad.pairing_expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine PolyOn.sum (f := fun (A : Mat n n) (t : Fin n) ↦ (∑ s, A (j,s) *
    ∑ r, A (i,r) * Quad.dir (flat c) s(r,s) t) * A (k,t)) ?_
  intro t
  refine PolyOn.mul (PolyOn.sum (f := fun (A : Mat n n) (s : Fin n) ↦ A (j,s) *
    ∑ r, A (i,r) * Quad.dir (flat c) s(r,s) t) ?_) (PolyOn.coord id _)
  intro s
  refine PolyOn.mul (PolyOn.coord (id : Mat n n → Mat n n) (j,s)) (PolyOn.sum
    (f := fun (A : Mat n n) (r : Fin n) ↦ A (i,r) * Quad.dir (flat c) s(r,s) t) ?_)
  exact fun r ↦ (PolyOn.coord id _).mul (PolyOn.const id _)

theorem orbit {E : Split n w d} {F : Lift n w} (γ : Law d) :
    affineDim {c ∈ good F | law E F c ∈ lawOrbit γ} ≤ natDim (n*n) := by
  classical
  let S := {c ∈ good F | law E F c ∈ lawOrbit γ}
  rcases S.eq_empty_or_nonempty with hem | ⟨c,_,hc⟩
  · change affineDim S ≤ _
    rw [hem,affineDim_empty]
    exact bot_le
  choose i j k hijk using rep (n := n)
  let col := fun (A : Mat n n) (l : Fin n) (u : Fin n) ↦ A (l,u)
  let f := fun (A : Mat n n) (a : Index n) ↦
    tri c (col A (i a)) (col A (j a)) (col A (k a))
  have hd := affineDim_polynomial_image Set.univ (f := f)
    (fun a ↦ tri_poly c (i a) (j a) (k a))
  rw [Extra.univ_dim,Fintype.card_prod,Fintype.card_fin] at hd
  refine (affineDim_mono ?_).trans hd
  rintro c' ⟨_,hc'⟩
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hc) hc'
  let v := fun l ↦ g.symm (left E (basisVector l))
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (E (g (top E))).2.2 (by decide : 0 < 3)
  let A : Mat n n := fun p ↦ r * (E (v p.1)).1 p.2
  refine ⟨A,Set.mem_univ _,?_⟩
  funext a
  let x := v (i a)
  let y := v (j a)
  let z := v (k a)
  have he := hg (law E F c x y) z
  rw [triple,hg,triple,map_smul] at he
  have hv (l) : (E (g (v l))).1 = basisVector l := by simp [v]
  have hval := congrArg (fun u ↦ (E u).2.2) he
  simp only [x,y,z,map_smul,Prod.smul_snd,smul_eq_mul,hv,tri_basis,top_apply,mul_one,
    ← hijk a] at hval
  change tri c (r • (E x).1) (r • (E y).1) (r • (E z).1) = c' a
  rw [scale,hr,mul_comm]
  exact hval

theorem lower {r : ℕ} (hn : 0 < n) (h : n ≤ w) (hw : w ≤ monomialCount n 2)
    (hr : r + n*n ≤ monomialCount n 3) :
    ModalityAtLeast [1,n,w,1] r := by
  obtain ⟨F⟩ := exists_lift h hw
  let E : Split n w (radicalDim [1,n,w,1]) := LinearEquiv.ofFinrankEq _ _
    (by simp [Vec,radicalDim,finrank_prod])
  have hc : ConstructibleSet (good F) := by
    simpa only [compl_compl] using (bad_algebraic F).constructible.compl
  refine FamilyComparison.modality_of_parameters (k := n*n) (f := law E F)
    hc (fun _ hc ↦ mem_X F (by omega) E hn hc) ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp⟩ := poly E F i
    exact ⟨p,fun x _ ↦ hp x⟩
  · exact fun γ _ ↦ orbit γ
  · rw [size,natDim_le_natDim]
    omega

theorem count (hn : 3 ≤ n) : 1 + n*n ≤ monomialCount n 3 := by
  rw [monomialCount,← Nat.multichoose_eq]
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.multichoose_eq];decide
  | succ n hn ih =>
    have h : (n+1+1)*(n+1) = Nat.multichoose (n+1) 2 * 2 := by
      simpa [Nat.multichoose_eq] using Nat.succ_mul_choose_eq (n+1) 1
    rw [Nat.multichoose_succ_succ n 2]
    nlinarith only [ih,h,hn]

theorem positive (hn : 3 ≤ n) (hw : 3 ≤ w) (hm : w ≤ monomialCount n 2) :
    ModalityAtLeast [1,n,w,1] 1 := by
  rcases le_total n w with h|h
  · exact lower (by omega) h hm (count hn)
  have hq : w ≤ monomialCount w 2 := by
    rw [show monomialCount w 2 = w + w.choose 2 by
      simp [monomialCount,Nat.choose_succ_succ]]
    omega
  exact modality_mono_embedding (L := [w,1]) (lower (by omega) le_rfl hq (count hw)) h

end HilbertModality.CubicForm
