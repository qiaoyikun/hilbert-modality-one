import HilbertModality.AxesLaw
import HilbertModality.SocleMonotone

/-! The linear change on two chains lies on a finite union of two-dimensional
coordinate planes. Pass to one affine parameter and a common scalar. -/
noncomputable section
namespace HilbertModality.Axes
open TopLayer

abbrev Chart := (Fin 2 → Fin 2) × Fin 2

def matrix (a : Chart) (t : ℂ) : Mat 2 2 :=
  fun ij ↦ if ij.1 = a.1 ij.2 then (if ij.2 = a.2 then 1 else t) else 0

theorem factor (m : Mat 2 2) (h : ∀ i, m (0,i) = 0 ∨ m (1,i) = 0) :
    ∃ (a : Chart) (s t : ℂ), m = s • matrix a t := by
  have hrow (i : Fin 2) : ∃ j : Fin 2, ∀ k, k ≠ j → m (k,i) = 0 := by
    rcases h i with hi|hi
    · refine ⟨1,?_⟩
      intro k hk
      fin_cases k
      · exact hi
      · contradiction
    refine ⟨0,?_⟩
    intro k hk
    fin_cases k
    · contradiction
    · exact hi
  choose f hf using hrow
  let v := fun i ↦ m (f i,i)
  have hpair : ∃ (j : Fin 2) (s t : ℂ), ∀ i, v i = s * (if i = j then 1 else t) := by
    by_cases h0 : v 0 = 0
    · refine ⟨1,v 1,0,?_⟩
      intro i
      fin_cases i <;> simp [h0]
    refine ⟨0,v 0,v 1/v 0,?_⟩
    intro i
    fin_cases i <;> simp [h0,mul_div_cancel₀]
  obtain ⟨j,s,t,hv⟩ := hpair
  refine ⟨(f,j),s,t,?_⟩
  funext ⟨k,i⟩
  change m (k,i) = s * (if k = f i then (if i = j then 1 else t) else 0)
  split
  · rename_i hh
    rw [hh];exact hv i
  · rename_i hh
    rw [hf i _ hh,mul_zero]

abbrev Params (k : ℕ) := (Fin k × Fin k) ⊕ Unit

variable {k : ℕ} (c : Extra.Coeff k 2) (f : Fin 2 → Mat 2 2 → Vec 2)

def point (a : Chart) (z : Params k → ℂ) : Quad.Entries k 2 → ℂ :=
  Sum.elim (z ∘ Sum.inl) (fun ij ↦ matrix a (z (.inr ())) ij)

theorem poly (hp : ∀ i j, PolyOn id (fun m ↦ f i m j)) (a : Chart) (i : Quad.Index k 2) :
    PolyOn id (fun z ↦ Quad.transformed c (Extra.matrices f (point a z)) i) := by
  have hh (j : Quad.Entries k 2) : PolyOn id (fun z ↦ point (k := k) a z j) := by
    rcases j with j | ⟨l,r⟩
    · exact PolyOn.coord id (Sum.inl j : Params k)
    change PolyOn id (fun z : Params k → ℂ ↦
      if l = a.1 r then (if r = a.2 then 1 else z (.inr ())) else 0)
    by_cases hl : l = a.1 r
    · by_cases hr : r = a.2
      · simp only [hl,hr,if_true]; exact PolyOn.const id _
      simp only [hl,if_true,if_neg hr]; exact PolyOn.coord id _
    simp only [if_neg hl];exact PolyOn.const id _
  obtain ⟨p,he⟩ := Extra.polynomial c f hp i
  exact (PolyOn.eval (y := point a) hh p).congr fun z ↦ (he _).symm

theorem absorb {e : ℕ} (hs : ∀ i m (s : ℂ), f i (s • m) = s^(e+1) • f i m)
    (w : Quad.Entries k 2 → ℂ) (h : ∀ i, w (.inr (0,i)) = 0 ∨ w (.inr (1,i)) = 0) :
    ∃ a z, Quad.transformed c (Extra.matrices f (point a z)) =
      Quad.transformed c (Extra.matrices f w) := by
  obtain ⟨a,s,t,hm⟩ := factor (w ∘ Sum.inr) h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (s^(e+1)) (by decide : 0 < 2)
  let z : Params k → ℂ := Sum.elim (fun j ↦ u*w (.inl j)) (fun _ ↦ t)
  refine ⟨a,z,?_⟩
  funext ⟨v,j⟩
  induction v using Sym2.inductionOn with
  | _ l r =>
    rw [Quad.transformed_mk,Quad.transformed_mk]
    apply Finset.sum_congr rfl
    intro i _
    let M := Extra.matrices f w
    change Quad.pairing c (u • Quad.column M l) (u • Quad.column M r) i *
      f i (matrix a t) j =
      Quad.pairing c (Quad.column M l) (Quad.column M r) i * f i (w ∘ Sum.inr) j
    rw [hm,hs]
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc u u,← pow_two,hu]
    ring

end HilbertModality.Axes

/-! An orbit in the family with k additional generators has dimension
at most k² + 1 in the space of coefficients. -/
namespace HilbertModality.Axes
open TopLayer

variable {b d p k e u : ℕ} {E : Vec b ≃ₗ[ℂ] Vec d × Vec k}
    {T : Vec d ≃ₗ[ℂ] Vec p × Vec 2} {β : Law d} {U : Vec d ≃ₗ[ℂ] Vec 2 × Vec u}

theorem bound (hU : ∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne β 1)
    (hT : ∀ x, (T x).1 = 0 ↔ x ∈ powerFromOne β e) (he : 2 ≤ e)
    (hs : ∀ x y, β x y = β y x) (ha : ∀ x y z, β (β x y) z = β x (β y z))
    (hn : powerFromOne β (e+1) = ⊥)
    (hi : ∀ x, (∀ y, β x y ∈ powerFromOne β 2) → x ∈ powerFromOne β 1)
    (hsp : ∀ F, OnGraded β β F → ∀ i, tangent U U F (0,i) = 0 ∨ tangent U U F (1,i) = 0)
    (γ : Law b) :
    affineDim {c ∈ Set.univ | Extra.law E T β c ∈ lawOrbit γ} ≤ natDim (k*k+1) := by
  classical
  let S := {c ∈ Set.univ | Extra.law E T β c ∈ lawOrbit γ}
  rcases S.eq_empty_or_nonempty with hem | ⟨c,_,hc⟩
  · change affineDim S ≤ _
    rw [hem,affineDim_empty]
    exact bot_le
  choose a hp hscale hf using fun i : Fin 2 ↦
    graded_computes hU hU ha e (Extra.top hT (basisVector i))
  let f := fun i z ↦ down T (a i z)
  have hpoly (i) : ∀ j, PolyOn id (fun z ↦ f i z j) :=
    PolyOn.linear_apply (u := a i) (hp i) (down T)
  have hs' (i) (z : Mat 2 2) (s : ℂ) : f i (s • z) = s^(e+1) • f i z := by
    simp only [f,hscale,map_smul]
  let image := fun j : Chart ↦
    (fun z : Params k → ℂ ↦ Quad.transformed c (Extra.matrices f (point j z))) '' Set.univ
  have hu : affineDim (⋃ j, image j) ≤ natDim (k*k+1) := by
    apply affineDim_iUnion_le
    intro j
    have hh := affineDim_polynomial_image Set.univ
      (f := fun z : Params k → ℂ ↦ Quad.transformed c (Extra.matrices f (point j z)))
      (poly c f hpoly j)
    rw [Extra.univ_dim] at hh
    simpa only [Params,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_unit] using hh
  refine (affineDim_mono ?_).trans hu
  rintro c' ⟨_,hc'⟩
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hc) hc'
  let F := Extra.blockMap E g
  let B := (down T).comp (F.comp (up T))
  let z : Quad.Entries k 2 → ℂ := Sum.elim (entries (Extra.lastMap E g.symm)) (tangent U U F)
  have hb : (fun ij : Fin 2 × Fin 2 ↦ Extra.matrices f z (.inr ij)) = entries B := by
    funext ⟨i,j⟩
    have hh := hf i F (Extra.graded hT he hg)
    rw [hn,Submodule.mem_bot,sub_eq_zero] at hh
    change down T (a i (tangent U U F)) j = down T (F (up T (basisVector i))) j
    rw [hh]
  obtain ⟨j,v,hv⟩ := absorb c f hs' z (hsp F (Extra.graded hT he hg))
  refine Set.mem_iUnion.mpr ⟨j,v,Set.mem_univ _,hv.trans ?_⟩
  funext ⟨v,l⟩
  induction v using Sym2.inductionOn with
  | _ i j =>
    let w := Quad.pairing c (Extra.lastMap E g.symm (basisVector i))
      (Extra.lastMap E g.symm (basisVector j))
    change (∑ t, w t * Extra.matrices f z (.inr (t,l))) = _
    refine (apply_eq (fun ij : Fin 2 × Fin 2 ↦ Extra.matrices f z (.inr ij)) w l).symm.trans ?_
    rw [hb,entries_apply]
    have hr := Extra.recover hT he hs ha hn hi hg (basisVector i) (basisVector j)
    rw [Quad.pairing_basis] at hr
    exact congrFun hr.symm l

end HilbertModality.Axes

/-! A lower bound uniform in the length of a plateau of twos. -/
namespace HilbertModality.Axes
open Module TopLayer

theorem lower (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ModalityAtLeast (H (2+k) t) (k-1) := by
  have hd : Fintype.card (Fin (radicalDim (H 2 t))) = Fintype.card (Fin 2 × Fin (t+1+1)) := by
    rw [size]
    simp [block,List.sum_replicate]
    omega
  let B : Frame (t+1) (radicalDim (H 2 t)) :=
    (Pi.basisFun ℂ (Fin (radicalDim (H 2 t)))).reindex (Fintype.equivOfCardEq hd)
  have hb := mem_X B
  obtain ⟨U,hU,hcoord⟩ := chart B
  obtain ⟨T,hT⟩ := split_last hb
  have hn := hb.2.2.2.1
  rw [degree] at hn
  have he : 1 ≤ (block 2 t).length := by simpa [block] using ht
  have hmin : ∀ a < embDim (H 2 t), monomialCount a 2 < coeff (H 2 t) 2 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' ht
    change ∀ a < 2, monomialCount a 2 < 2
    intro a ha
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> decide
  let E : Vec (radicalDim (H (2+k) t)) ≃ₗ[ℂ] Vec (radicalDim (H 2 t)) × Vec k :=
    LinearEquiv.ofFinrankEq _ _ (by rw [size,size];simp [Vec,finrank_prod];omega)
  refine FamilyComparison.modality_of_parameters (k := k*k+1)
    (f := Extra.law E T (law B)) constructible_univ (fun c _ ↦ Extra.mem hb hT he E c) ?_ ?_ ?_
  · intro i
    obtain ⟨p,hp⟩ := Extra.poly E T (law B) i
    exact ⟨p,fun x _ ↦ hp x⟩
  · intro γ _
    exact bound hU hT (by omega) (comm B) (assoc B) hn
      (fun _ hx ↦ intrinsic hb (by rw [degree];omega) hmin hx)
      (fun _ hf ↦ sparse (by omega) hcoord hf) γ
  · rw [Extra.univ_dim,Quad.card_index,natDim_le_natDim]
    have hm : (k+1)*k = monomialCount k 2 * 2 := by
      simpa [monomialCount] using Nat.succ_mul_choose_eq k 1
    rw [← hm,add_mul,one_mul]
    omega

end HilbertModality.Axes

namespace HilbertModality

theorem plateau_lower {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    ModalityAtLeast ([1,n] ++ block 2 t) (n-3) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ht
  by_cases h : t = 0
  · subst t
    exact pencil_lower hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  rw [← Axes.shape,show 2+k-3=k-1 by omega]
  exact Axes.lower k t (by omega) (by omega)

theorem plateau_four_lower {t : ℕ} (ht : 1 ≤ t) :
    ModalityAtLeast ([1,4] ++ block 2 t) 1 :=
  plateau_lower (by decide) ht

theorem plateau_off_lower {n t : ℕ} (hn : 5 ≤ n) (ht : 1 ≤ t) :
    ModalityAtLeast ([1,n] ++ block 2 t) 2 :=
  modality_mono_embedding (n := 5) (L := block 2 t) (plateau_lower (by decide) ht) hn

end HilbertModality
