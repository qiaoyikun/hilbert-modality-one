import HilbertModality.CyclicColumns

/-! Filtration, ranks and parameter dependence of cyclic tables. -/
noncomputable section
namespace HilbertModality.Tower
open Module Infinitesimal
variable {H : HF} {ι κ : Type} {ℓ w : ι → ℕ} {d n k : ℕ}
variable {B : Frame ℓ d} {C : ι → ι → Vec d}

def layer (B : Frame ℓ d) (w : ι → ℕ) (t : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ {x | ∃ i a, t ≤ a+w i ∧ x = col B i a}

theorem deep {i : ι} (h : n ≤ k + w i) : col B i k ∈ layer B w n :=
  Submodule.subset_span ⟨i,k,h,rfl⟩

theorem layer_le {V : Submodule ℂ (Vec d)}
    (h : ∀ i a, n ≤ a+w i → col B i a ∈ V) : layer B w n ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,a,ha,rfl⟩
  exact h i a ha

theorem layer_zero (B : Frame ℓ d) (w : ι → ℕ) : layer B w 0 = ⊤ := by
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,a⟩,rfl⟩
  rw [← col_fin]
  exact deep (Nat.zero_le _)

theorem deep_shift {x : Vec d} {r : ℕ} (h : x ∈ layer B w n) (hk : r ≤ k + n) :
    shift B k x ∈ layer B w r := by
  suffices he : layer B w n ≤ (layer B w r).comap (shift B k) from he h
  apply layer_le
  intro i a ha
  rw [Submodule.mem_comap,shift_col]
  exact deep (by omega)

abbrev Den (ℓ w : ι → ℕ) (t : ℕ) := Idx fun i ↦ ℓ i - (t-w i)
def embed (t : ℕ) (u : Den ℓ w t) : Idx ℓ :=
  ⟨u.1,⟨t-w u.1 + u.2.val,by have := u.2.isLt;dsimp at this;omega⟩⟩

theorem embed_inj (t : ℕ) : Function.Injective (embed (ℓ := ℓ) (w := w) t) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  simp [embed] at h
  exact congrArg (Sigma.mk i) (Fin.ext h)

theorem rank_layer [Fintype ι] (t : ℕ) :
    finrank ℂ (layer B w t) = ∑ i, (ℓ i - (t-w i)) := by
  have he : layer B w t =
      Submodule.span ℂ (Set.range (B ∘ embed (ℓ := ℓ) (w := w) t)) := by
    apply le_antisymm
    · apply layer_le
      intro i a ha
      by_cases hl : a < ℓ i
      · apply Submodule.subset_span
        refine ⟨⟨i,⟨a-(t-w i),by dsimp;omega⟩⟩,?_⟩
        simp only [Function.comp_apply,embed,← col_fin]
        rw [Nat.add_sub_of_le (by omega : t - w i ≤ a)]
      rw [col_out B (not_lt.mp hl)]
      exact Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a⟩,rfl⟩
    simp only [Function.comp_apply,embed,← col_fin]
    exact deep (by omega)
  rw [he,finrank_span_eq_card (B.linearIndependent.comp _ (embed_inj t))]
  simp [Den,Idx,Fintype.card_sigma]

structure Valid (B : Frame ℓ d) (C : ι → ι → Vec d) (p : ι) (w : ι → ℕ) : Prop
    extends Pairs B C where
  pure : ∀ i, C p i = col B i 1
  assoc : ∀ i j k, Triple B C i j k
  high : ∀ i j, C i j ∈ layer B w (w j + 1)
  generate : ∀ i t, t+1 ≤ w i → col B i 0 ∈ powerFromOne (law B C) (t+1)

theorem product_mem (m : Law d) (u : Vec d) {v : Vec d} (hv : v ∈ powerFromOne m n) :
    m u v ∈ powerFromOne m (n+1) :=
  Submodule.subset_span ⟨u,v,hv,rfl⟩

theorem Pairs.pair_mem (h : Pairs B C) (i j : ι) :
    C i j ∈ powerFromOne (law B C) 1 := by
  rw [← h.base i j]
  exact product_mem _ _ (Submodule.mem_top (R := ℂ))

theorem Pairs.later_mem (h : Pairs B C) {p : ι} (hp : ∀ i, C p i = col B i 1)
    (i : ι) {a : ℕ} (ha : 0 < a) : col B i a ∈ powerFromOne (law B C) 1 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hh := product_mem (n := 0) (law B C) (col B p 0)
    (v := col B i b) (Submodule.mem_top (R := ℂ))
  rw [h.pure hp,shift_col,Nat.zero_add,Nat.add_comm 1] at hh
  exact hh

section
variable {p : ι}

theorem Valid.powers (h : Valid B C p w) (t : ℕ) :
    powerFromOne (law B C) t = layer B w t := by
  induction t with
  | zero => exact (layer_zero B w).symm
  | succ t ih =>
    apply le_antisymm
    · rw [powerFromOne,ih]
      apply Submodule.span_le.mpr
      rintro _ ⟨u,v,hv,rfl⟩
      suffices hx : ⊤ ≤ (layer B w (t+1)).comap ((law B C).flip v) from
        hx (Submodule.mem_top (x := u))
      rw [← layer_zero B w]
      apply layer_le
      intro i a _
      suffices hy : layer B w t ≤ (layer B w (t+1)).comap (law B C (col B i a)) from hy hv
      apply layer_le
      intro j b hb
      rw [Submodule.mem_comap,h.mul]
      exact deep_shift (h.high i j) (by omega)
    apply layer_le
    intro i a ha
    cases a with
    | zero => exact h.generate i t (by omega)
    | succ a =>
      have hh : col B i a ∈ powerFromOne (law B C) t := by rw [ih];exact deep (by omega)
      have hu := product_mem _ (col B p 0) hh
      rw [h.toPairs.pure h.pure,shift_col,Nat.zero_add,Nat.add_comm 1] at hu
      exact hu

def Shape [Fintype ι] (H : HF) (ℓ w : ι → ℕ) :=
  ∀ t : ℕ, (H.drop (t+1)).sum = ∑ i, (ℓ i - (t-w i))

theorem Valid.mem [Fintype ι] {B : Frame ℓ (radicalDim H)} {C : ι → ι → Vec (radicalDim H)}
    (h : Valid B C p w) (hw : wellFormed H = true) (hs : Shape H ℓ w) : law B C ∈ X H := by
  have hr (t) : finrank ℂ (powerFromOne (law B C) t) = (H.drop (t+1)).sum := by
    rw [h.powers,rank_layer,hs t]
  refine ⟨hw,h.comm,h.toPairs.assoc h.assoc,?_,fun t _ ↦ hr t⟩
  rw [← Submodule.finrank_eq_zero,hr,List.drop_eq_nil_of_le (by unfold lastDegree;omega)]
  rfl

theorem Shape.frame [Fintype ι] (h : Shape H ℓ w) :
    Nonempty (Frame ℓ (radicalDim H)) := by
  have he : Fintype.card (Idx ℓ) = radicalDim H := by
    simpa [Idx,Fintype.card_sigma,radicalDim] using (h 0).symm
  exact ⟨(Pi.basisFun ℂ (Fin _)).reindex (Fintype.equivFinOfCardEq he).symm⟩

end

def PolyVec (u : (κ → ℂ) → Vec d) : Prop := ∀ i, PolyOn id (fun z ↦ u z i)

theorem PolyVec.const (x : Vec d) : PolyVec (κ := κ) (fun _ ↦ x) := fun _ ↦ PolyOn.const _ _

theorem PolyVec.add {u v : (κ → ℂ) → Vec d} (a : PolyVec u) (b : PolyVec v) :
    PolyVec (fun t ↦ u t + v t) := fun i ↦ (a i).add (b i)

theorem PolyVec.smul {u : (κ → ℂ) → Vec d} {c : (κ → ℂ) → ℂ} (a : PolyOn id c)
    (b : PolyVec u) : PolyVec (fun t ↦ c t • u t) := fun i ↦ a.mul (b i)

theorem PolyVec.sum [Fintype ι] {u : (κ → ℂ) → ι → Vec d}
    (h : ∀ i, PolyVec (fun t ↦ u t i)) : PolyVec (fun t ↦ ∑ i, u t i) := by
  intro j
  simp only [Finset.sum_apply]
  exact PolyOn.sum (f := fun t i ↦ u t i j) (fun i ↦ h i j)

theorem polynomial [Fintype ι] (B : Frame ℓ d) {A : (κ → ℂ) → ι → ι → Vec d}
    (h : ∀ i j, PolyVec (fun z ↦ A z i j)) (i : LawIndex d) :
    PolyOn id (fun z ↦ lawCoordinates (law B (A z)) i) := by
  suffices hu : ∀ u v, PolyVec (fun z ↦ law B (A z) u v) from hu _ _ i.2.2
  intro u v
  rw [← B.sum_repr u,← B.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,on_basis]
  apply PolyVec.sum
  intro a
  apply PolyVec.smul (PolyOn.const _ _)
  apply PolyVec.sum
  intro b
  apply PolyVec.smul (PolyOn.const _ _)
  exact fun j ↦ PolyOn.linear_apply (h _ _) _ j

theorem Shape.lower [Fintype ι] (hs : Shape H ℓ w) (hw : wellFormed H = true)
    (p : ι) (f : ∀ {d}, Frame ℓ d → Vec 2 → ι → ι → Vec d)
    (hv : ∀ {d} (B : Frame ℓ d) x, Valid B (f B x) p w)
    (hp : ∀ {d} (B : Frame ℓ d) i j, PolyVec (fun z ↦ f B z i j))
    (ht : ∀ {d} (B : Frame ℓ d) x (D : ℂ →+ ℂ), Leibniz D →
      Velocity (law B (f B x)) D → ∀ i, D (x i) = 0) : ModalityAtLeast H 2 := by
  obtain ⟨F⟩ := hs.frame
  apply fromLaw (f := fun x ↦ law F (f F x)) constructible_univ
    (fun x _ ↦ (hv F x).mem hw hs) (polynomial F (hp F)) _ (fun x _ ↦ ht F x)
  rw [Extra.univ_dim,Fintype.card_fin]

theorem blocksum (t i a : ℕ) : ((block a t).drop i).sum = (t-i)*a := by
  simp [block,List.drop_replicate,List.sum_replicate,smul_eq_mul]

theorem firstsum (i a : ℕ) : ([a].drop i).sum = (1-i)*a := by
  simpa only [block,List.replicate_one] using blocksum 1 i a

theorem wfblock (a n : ℕ) (h : 0 < a) :
    (block a n).all (fun x ↦ 0 < x) = true := by simp [block,List.all_replicate,h]
end HilbertModality.Tower
