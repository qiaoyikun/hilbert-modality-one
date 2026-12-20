import HilbertModality.ExtraBounds

/-! Two disjoint chains of length e+1. The radical basis consists of their positive powers. -/
noncomputable section
namespace HilbertModality.Axes
open Module

abbrev Frame (e d : ℕ) := Basis (Fin 2 × Fin (e+1)) ℂ (Vec d)
variable {e d : ℕ} (B : Frame e d)

def P (i : Fin 2) (n : ℕ) : Vec d := if h : n ≤ e then B (i,⟨n,by omega⟩) else 0

theorem P_fin (i : Fin 2) (j : Fin (e+1)) : P B i j.val = B (i,j) := by
  simp [P,Nat.le_of_lt_succ j.isLt]

theorem P_zero (i : Fin 2) {n : ℕ} (hn : e < n) : P B i n = 0 := dif_neg (not_le.mpr hn)

def law : Law d :=
  B.constr ℂ (fun i ↦ B.constr ℂ (fun j ↦
    if i.1 = j.1 then P B i.1 (i.2.val+j.2.val+1) else 0))

theorem prod (i j : Fin 2) (n m : ℕ) :
    law B (P B i n) (P B j m) = if i = j then P B i (n+m+1) else 0 := by
  by_cases hn : n ≤ e
  · by_cases hm : m ≤ e
    · rw [show P B i n = _ from P_fin B i ⟨_,by omega⟩,
        show P B j m = _ from P_fin B j ⟨_,by omega⟩]
      simp only [law,Basis.constr_basis]
    rw [P_zero B j (by omega : e < m),map_zero,P_zero B i (by omega : e < n+m+1),ite_self]
  rw [P_zero B i (by omega : e < n),map_zero,LinearMap.zero_apply,
    P_zero B i (by omega : e < n+m+1),ite_self]

theorem comm (u v : Vec d) : law B u v = law B v u := by
  have h : law B = LinearMap.flip (law B) := by
    apply B.ext
    rintro ⟨i,n⟩
    apply B.ext
    rintro ⟨j,m⟩
    change law B (B (i,n)) (B (j,m)) = law B (B (j,m)) (B (i,n))
    rw [← P_fin,← P_fin,prod,prod]
    by_cases hi : i = j
    · simp [hi,Nat.add_comm]
    simp [hi,Ne.symm hi]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem assoc (u v w : Vec d) : law B (law B u v) w = law B u (law B v w) := by
  let m := law B
  have h₁ (i j) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro k
    change law B (law B (B i) (B j)) (B k) = law B (B i) (law B (B j) (B k))
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    obtain ⟨k,c⟩ := k
    rw [← P_fin,← P_fin,← P_fin,prod,prod]
    by_cases hi : i = j
    · subst j
      by_cases hk : i = k
      · simp [hk,prod,show a.val+b.val+1+c.val+1=a.val+(b.val+c.val+1)+1 by omega]
      simp [hk,prod]
    by_cases hj : j = k
    · subst k
      simp [hi,prod]
    simp [hi,hj]
  have h₂ (i) : (LinearMap.flip m w).comp (m (B i)) = (m (B i)).comp (LinearMap.flip m w) :=
    B.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u

end HilbertModality.Axes

/-! Each nonzero power has a basis given by the two remaining chain segments. -/
namespace HilbertModality.Axes
open Module TopLayer
variable {e d : ℕ} (B : Frame e d)

abbrev High (e n : ℕ) := {p : Fin 2 × Fin (e+1) // n ≤ p.2.val}
def space (n : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (Set.range (fun p : High e n ↦ B p.val))

theorem mem (i : Fin 2) {n j : ℕ} (h : n ≤ j) : P B i j ∈ space B n := by
  unfold P
  split
  · exact Submodule.subset_span ⟨⟨_,h⟩,rfl⟩
  · exact Submodule.zero_mem _

theorem first : space B 0 = ⊤ := by
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨⟨j,Nat.zero_le _⟩,rfl⟩

theorem powers (n : ℕ) : powerFromOne (law B) n = space B n := by
  induction n with
  | zero => rw [powerFromOne,first]
  | succ n ih =>
    rw [powerFromOne,ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,v,hv,rfl⟩
      suffices hl : Submodule.map₂ (law B) (space B 0) (space B n) ≤ space B (n+1) from
        hl (Submodule.apply_mem_map₂ _ (show u ∈ space B 0 by rw [first];trivial) hv)
      rw [space,space,Submodule.map₂_span_span,Submodule.span_le]
      rintro _ ⟨_,⟨⟨⟨i,a⟩,_⟩,rfl⟩,_,⟨⟨⟨j,b⟩,hb⟩,rfl⟩,rfl⟩
      change law B (B (i,a)) (B (j,b)) ∈ _
      change n ≤ b.val at hb
      rw [← P_fin,← P_fin,prod]
      split
      · exact mem B _ (by omega)
      · exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨i,a⟩,ha⟩,rfl⟩
      change n+1 ≤ a.val at ha
      exact Submodule.subset_span ⟨P B i 0,P B i (a.val-1),mem B _ (by omega),
        by rw [prod,if_pos rfl,show 0+(a.val-1)+1=a.val by omega,P_fin]⟩

private def shift (e n : ℕ) (v : Fin 2 × Fin (e+1-n)) : High e n :=
  ⟨(v.1,⟨v.2.val+n,by omega⟩),show n ≤ v.2.val+n by omega⟩

theorem rank (n : ℕ) : finrank ℂ (powerFromOne (law B) n) = (e+1-n)*2 := by
  have hb : Function.Bijective (shift e n) := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩
      simp [shift,Fin.ext_iff]
    · rintro ⟨⟨i,a⟩,ha⟩
      change n ≤ a.val at ha
      exact ⟨(i,⟨a.val-n,by omega⟩),by simp [shift,Fin.ext_iff,Nat.sub_add_cancel ha]⟩
  have hs : LinearIndependent ℂ (fun i : High e n ↦ B i.val) :=
    B.linearIndependent.comp _ Subtype.val_injective
  rw [powers,space,finrank_span_eq_card hs,← Fintype.card_congr (Equiv.ofBijective _ hb)]
  simp [Nat.mul_comm]

abbrev H (n t : ℕ) : HF := seq n (block 2 t) 2

theorem shape (n t : ℕ) : H n t = [1,n] ++ block 2 (t+1) := by
  simp only [H,seq,block,List.replicate_succ',List.append_assoc]

theorem mem_X {t : ℕ} (D : Frame (t+1) (radicalDim (H 2 t))) :
    law D ∈ X (H 2 t) := by
  refine ⟨by simp [H,seq,block,wellFormed],comm D,assoc D,?_,?_⟩
  · apply Submodule.finrank_eq_zero.mp
    rw [rank,degree]
    simp [block]
  · intro n _
    rw [rank,shape]
    change _ = ((List.replicate (t+2) 2).drop n).sum
    simp [List.drop_replicate,List.sum_replicate]

end HilbertModality.Axes

/-! The first two powers in chain coordinates. -/
namespace HilbertModality.Axes
open Module TopLayer
variable {e d : ℕ} (B : Frame e d)

theorem vanish {x : Vec d} {n : ℕ} (hx : x ∈ powerFromOne (law B) n)
    (i : Fin 2) (j : Fin (e+1)) (hj : j.val < n) : B.repr x (i,j) = 0 := by
  rw [powers] at hx
  have hs : x ∈ Submodule.span ℂ (B '' {a | n ≤ a.2.val}) := by
    rw [Set.image_eq_range]
    exact hx
  by_contra he
  exact hj.not_ge (B.mem_span_image.mp hs (Finsupp.mem_support_iff.mpr he))

theorem chart : ∃ U : Vec d ≃ₗ[ℂ] Vec 2 × Vec (2*e),
    (∀ x, (U x).1 = 0 ↔ x ∈ powerFromOne (law B) 1) ∧
    (∀ x i, (U x).1 i = B.repr x (i,0)) := by
  let J : Fin (2*e) ≃ Fin 2 × Fin e := Fintype.equivOfCardEq (by simp)
  let f : Vec d →ₗ[ℂ] Vec 2 × Vec (2*e) :=
    (LinearMap.pi (fun i ↦ B.coord (i,0))).prod
      (LinearMap.pi (fun j ↦ B.coord ((J j).1,(J j).2.succ)))
  have hf : Function.Injective f := by
    intro x y h
    apply B.repr.injective
    ext ⟨i,j⟩
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact congrFun (congrArg Prod.fst h) i
    obtain ⟨v,hv⟩ := J.surjective (i,k)
    have hh : B.repr x ((J v).1,(J v).2.succ) = B.repr y ((J v).1,(J v).2.succ) :=
      congrFun (congrArg Prod.snd h) v
    rw [hv] at hh
    exact hh
  have hd : finrank ℂ (Vec d) = finrank ℂ (Vec 2 × Vec (2*e)) := by
    rw [finrank_eq_card_basis B,finrank_prod]
    simp [Vec]
    omega
  let U := LinearEquiv.ofBijective f ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hd).mp hf⟩
  refine ⟨U,?_,fun _ _ ↦ rfl⟩
  intro x
  constructor
  · intro h
    rw [powers]
    change x ∈ Submodule.span ℂ (Set.range (fun p : High e 1 ↦ B p.val))
    have he : x ∈ Submodule.span ℂ (B '' {a | 1 ≤ a.2.val}) := by
      apply B.mem_span_image.mpr
      rintro ⟨i,j⟩ hj
      change 1 ≤ j.val
      by_contra h0
      have hj0 : j = 0 := Fin.ext (by change j.val = 0;omega)
      subst j
      exact (Finsupp.mem_support_iff.mp hj) (congrFun h i)
    rw [Set.image_eq_range] at he
    exact he
  · intro h
    funext i
    exact vanish B h i 0 (by simp)

end HilbertModality.Axes

/-! In each output direction at most one generator has a nonzero linear coefficient. -/
namespace HilbertModality.Axes
open Module TopLayer
variable {e d u : ℕ} (B : Frame e d)

theorem second (he : 1 ≤ e) (i : Fin 2) (x y : Vec d) :
    B.repr (law B x y) (i,⟨1,by omega⟩) = B.repr x (i,0) * B.repr y (i,0) := by
  let L := B.coord (i,⟨1,by omega⟩)
  let R := B.coord (i,0)
  have h (a) : L.comp (law B (B a)) = R (B a) • R := by
    apply B.ext
    rintro ⟨j,b⟩
    obtain ⟨k,a⟩ := a
    change B.repr (law B (B (k,a)) (B (j,b))) (i,⟨1,by omega⟩) =
      B.repr (B (k,a)) (i,0) * B.repr (B (j,b)) (i,0)
    rw [← P_fin,← P_fin,prod,P_fin,P_fin]
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        rw [show (0 : Fin (e+1)).val+(0 : Fin (e+1)).val+1 = 1 by rfl,
          show P B k 1 = _ from P_fin B k ⟨_,by omega⟩]
        by_cases hj : k = j
        · subst j; simp [Finsupp.single_apply]
        simp [hj,Finsupp.single_apply]
        exact fun h1 h2 ↦ hj (h2.trans h1.symm)
      have h1 : b.val ≠ 0 := fun h1 ↦ hb (Fin.ext h1)
      have hz : B.repr (P B k (b.val+1)) (i,⟨1,by omega⟩) = 0 := by
        apply vanish B (n := 2) _ _ _ (by simp)
        rw [powers]
        exact mem B _ (by omega)
      split <;> simp [hz,Finsupp.single_apply,hb,Ne.symm hb]
    have h1 : a.val ≠ 0 := fun h1 ↦ ha (Fin.ext h1)
    have hz : B.repr (P B k (a.val+b.val+1)) (i,⟨1,by omega⟩) = 0 := by
      apply vanish B (n := 2) _ _ _ (by simp)
      rw [powers]
      exact mem B _ (by omega)
    split <;> simp [hz,Finsupp.single_apply,ha,Ne.symm ha]
  have ht : L.comp ((law B).flip y) = R y • R := by
    apply B.ext
    intro j
    change L (law B (B j) y) = R y * R (B j)
    rw [mul_comm]
    exact DFunLike.congr_fun (h j) y
  rw [mul_comm]
  exact DFunLike.congr_fun ht x

variable {B} {U : Vec d ≃ₗ[ℂ] Vec 2 × Vec u}
theorem sparse (he : 1 ≤ e) (hU : ∀ x i, (U x).1 i = B.repr x (i,0))
    {f : Vec d →ₗ[ℂ] Vec d} (hf : OnGraded (law B) (law B) f) (i : Fin 2) :
    tangent U U f (0,i) = 0 ∨ tangent U U f (1,i) = 0 := by
  let a := inc U (basisVector 0)
  let b := inc U (basisVector 1)
  have hcom (y : Vec 2) (j : Fin 2) : B.repr (inc U y) (j,0) = y j := by
    rw [← hU];exact congrFun (low_inc U y) j
  have hmem : law B a b ∈ powerFromOne (law B) 2 := by
    rw [powers,space]
    have hm : law B a b ∈ Submodule.span ℂ (B '' {p | 2 ≤ p.2.val}) := by
      apply B.mem_span_image.mpr
      rintro ⟨j,k⟩ hk
      change 2 ≤ k.val
      by_contra! hh
      apply Finsupp.mem_support_iff.mp hk
      rcases show k.val = 0 ∨ k.val = 1 by omega with h | h
      · exact vanish B (law_mul_mem a (show b ∈ powerFromOne (law B) 0 from Submodule.mem_top))
          j k (by omega)
      rw [show k = ⟨1,by omega⟩ from Fin.ext h,second B he]
      unfold a b
      rw [hcom,hcom]
      fin_cases j <;> simp [basisVector]
    rw [Set.image_eq_range] at hm
    exact hm
  have hh := Submodule.sub_mem _ (hf.1 2 _ hmem) (hf.2 0 a b Submodule.mem_top)
  rw [sub_sub_cancel] at hh
  have ht := vanish B hh i ⟨1,by omega⟩ (by simp)
  rw [second B he,← hU,← hU] at ht
  exact mul_eq_zero.mp ht

end HilbertModality.Axes
