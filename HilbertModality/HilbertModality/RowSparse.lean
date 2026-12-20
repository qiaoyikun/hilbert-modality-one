import HilbertModality.RowJoin
import HilbertModality.ExtraOrbit

noncomputable section
namespace HilbertModality.Rows
open TopLayer

def Sparse {n : ℕ} (q : ℕ) (A : Mat n n) : Prop :=
  ∀ i j l : Fin n, l.val < q → A (i,l) ≠ 0 → A (j,l) ≠ 0 → i = j

variable {H : HF} {R S : System} {n m d k q : ℕ}

theorem eval_span {p : Point} {f : Row} (hk : 2 ≤ k) (hf : f ∈
    Submodule.span ℂ (points axis k q)) (he : ∀ a : W, a.card = k → ev p a = f a)
    {i j : ℕ} (hi : p i ≠ 0) (hj : p j ≠ 0) : i = j ∧ i < q := by
  let a := i ::ₘ pure j (k-1)
  have hc : a.card = k := by simp [a];omega
  have hn : f a ≠ 0 := by
    rw [← he _ hc,ev_cons,ev_pure]
    exact mul_ne_zero hi (pow_ne_zero _ hj)
  by_contra hx
  apply hn
  clear hn he
  induction hf using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨l,rfl⟩ := hx'
    change point (axis l.val) k a = 0
    rw [point_axis]
    apply if_neg
    intro ha
    have hs := (Multiset.eq_replicate.mp ha).2
    have hi' := hs i (Multiset.mem_cons_self _ _)
    have hj' := hs j (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
    exact hx ⟨hi'.trans hj'.symm,hi' ▸ l.isLt⟩
  | zero => rfl
  | add _ _ _ _ h g => simp [h,g]
  | smul _ _ _ h => simp [h]

theorem Arrow.marked {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Subst n}
    (hu : u.Has A) (hr : Valid H R) (hk : 2 ≤ k)
    (hb : R k = points axis k q) (hc : S k = points axis k q)
    {l : Fin n} (hl : l.val < q) {i j : ℕ} (hi : A i l ≠ 0) (hj : A j l ≠ 0) :
    i = j ∧ i < q := by
  have hp : point (axis l.val) k ∈ S k := hc.symm ▸ (show _ ∈ points axis k q from
    ⟨⟨l.val,hl⟩,rfl⟩)
  obtain ⟨p,hp',he⟩ := u.transport hu hr (show 0 < k by omega) (read (by omega) hp)
    (fun a ha ↦ point_support _ _ _ ha.ne')
  rw [hb] at hp'
  apply eval_span (p := act A (axis l.val)) hk hp'
  · intro a ha
    rw [← pull_point A _ ha,he _ ha]
  · rwa [act_axis]
  · rwa [act_axis]

def part (hn : m ≤ n) (A : Mat n n) : Mat m m :=
  fun p ↦ A (Fin.castLE hn p.1,Fin.castLE hn p.2)

theorem Arrow.sparse {B : Model H R} {C : Model H S} {u : Arrow B C} {A : Mat n n}
    (hu : u.Has (sub A)) (hr : Valid H R) (hk : 2 ≤ k)
    (hb : R k = points axis k q) (hc : S k = points axis k q)
    (hn : m ≤ n) : Sparse q (part hn A) := by
  intro i j l hl hi hj
  have h₁ : sub A i.val (Fin.castLE hn l) ≠ 0 := by
    simpa [sub,i.isLt.trans_le hn,part] using hi
  have h₂ : sub A j.val (Fin.castLE hn l) ≠ 0 := by
    simpa [sub,j.isLt.trans_le hn,part] using hj
  exact Fin.ext (Arrow.marked hu hr hk hb hc hl h₁ h₂).1

end HilbertModality.Rows

/-! Coordinates for matrices with at most one entry in each marked column. -/
namespace HilbertModality.Rows.Sparse
open TopLayer

section
variable {n q d : ℕ}

abbrev Slots (n q : ℕ) := Fin q ⊕ (Fin n × Fin (n-q))

def unpack (σ : Fin q → Fin n) (z : Slots n q → ℂ) : Mat n n :=
  fun p ↦ if h : p.2.val < q then
      if p.1 = σ ⟨p.2.val,h⟩ then z (.inl ⟨p.2.val,h⟩) else 0
    else z (.inr (p.1,⟨p.2.val-q,by omega⟩))

theorem pack {A : Mat n n} (h : Sparse q A) (hq : q ≤ n) (hn : 0 < n) :
    ∃ (σ : Fin q → Fin n) (z : Slots n q → ℂ), unpack σ z = A := by
  classical
  have hh (l : Fin q) : ∃ i, ∀ j, A (j,Fin.castLE hq l) ≠ 0 → j = i := by
    by_cases hp : ∃ i, A (i,Fin.castLE hq l) ≠ 0
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i,fun j hj ↦ h _ _ _ l.isLt hj hi⟩
    exact ⟨⟨0,hn⟩,fun j hj ↦ (hp ⟨_,hj⟩).elim⟩
  choose σ hσ using hh
  refine ⟨σ,Sum.elim (fun i ↦ A (σ i,Fin.castLE hq i))
    (fun p ↦ A (p.1,⟨p.2.val+q,by omega⟩)),?_⟩
  funext ⟨i,j⟩
  unfold unpack
  dsimp only
  split
  · rename_i hj
    split
    · rename_i hi
      subst i;rfl
    · rename_i hi
      exact (not_ne_iff.mp (fun hh ↦ hi (hσ ⟨j.val,hj⟩ i hh))).symm
  · rename_i hj
    dsimp only [Sum.elim_inr]
    exact congrArg (fun l ↦ A (i,l)) (Fin.ext (Nat.sub_add_cancel (by omega)))

theorem poly {Ω ι : Type} {x : Ω → ι → ℂ} {z : Ω → Slots n q → ℂ}
    (hz : ∀ i, PolyOn x (fun t ↦ z t i)) (σ : Fin q → Fin n) (i : ℕ) (j : Fin n) :
    PolyOn x (fun t ↦ sub (unpack σ (z t)) i j) := by
  by_cases hi : i < n
  · by_cases hj : j.val < q
    · by_cases he : (⟨i,hi⟩ : Fin n) = σ ⟨j.val,hj⟩
      · simpa only [sub,unpack,dif_pos hi,dif_pos hj,if_pos he] using hz (.inl ⟨j.val,hj⟩)
      simp only [sub,unpack,dif_pos hi,dif_pos hj,if_neg he]
      exact PolyOn.const _ _
    simpa only [sub,unpack,dif_pos hi,dif_neg hj] using hz (.inr (⟨i,hi⟩,⟨j.val-q,by omega⟩))
  simp only [sub,dif_neg hi]
  exact PolyOn.const _ _

theorem scale (σ : Fin q → Fin n) (t : ℂ) (z : Slots n q → ℂ) :
    sub (unpack σ (fun i ↦ t * z i)) = fun i ↦ t • sub (unpack σ z) i := by
  funext i j
  by_cases hi : i < n <;> simp [sub,hi]
  unfold unpack
  split <;> simp

theorem size : Fintype.card (Slots n q) = q + n*(n-q) := by
  simp [Slots]

end

variable {n q d : ℕ} {α ι κ : Type} [Fintype ι] [Fintype κ] [Fintype α]

def image (n q : ℕ) (w : ι → W) (f : κ → Row) (v : ι → α) : Set (ι → ℂ) :=
  {x | ∃ (A : Mat n n) (c : α × κ → ℂ), Sparse q A ∧
    ∀ i, x i = ∑ j, c (v i,j) * pull (sub A) (w i) (f j)}

def realize (w : ι → W) (f : κ → Row) (v : ι → α) (σ : Fin q → Fin n)
    (z : Slots n q ⊕ (α × κ) → ℂ) (i : ι) :=
  ∑ j, z (.inr (v i,j)) * pull (sub (unpack σ (z ∘ Sum.inl))) (w i) (f j)

theorem dimension (hn : 0 < n) (hq : q ≤ n) (hd : 0 < d)
    (w : ι → W) (hw : ∀ i, (w i).card = d) (f : κ → Row) (v : ι → α) :
    affineDim (image n q w f v) ≤
      natDim (q + n*(n-q) + Fintype.card α * Fintype.card κ - 1) := by
  let Z := Slots n q ⊕ (α × κ) → ℂ
  let P := {z : Z | ∃ i, z (.inl i) ≠ 0}
  have hh : image n q w f v ⊆
      ⋃ σ : Fin q → Fin n, realize w f v σ '' P := by
    rintro x ⟨A,c,hA,hx⟩
    obtain ⟨σ,z,rfl⟩ := pack hA hq hn
    apply Set.mem_iUnion.mpr
    refine ⟨σ,?_⟩
    by_cases hz : ∃ i, z i ≠ 0
    · exact ⟨Sum.elim z c,hz,funext fun i ↦ (hx i).symm⟩
    push_neg at hz
    have hzero (a : W) (ha : 0 < a.card) (g : Row) :
        pull (sub (unpack σ z)) a g = 0 := by
      obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp ha
      obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
      rw [pull_cons]
      apply Finset.sum_eq_zero
      intro j _
      have : sub (unpack σ z) i j = 0 := by
        by_cases hi : i < n <;> simp [sub,unpack,hz,hi]
      rw [this,zero_smul]
    have hs : 0 < Fintype.card (Slots n q) := by
      rw [size]
      by_cases hh : q = 0
      · subst q;simp [Nat.mul_pos hn hn]
      omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hs
    refine ⟨Sum.elim (fun _ ↦ 1) (fun _ ↦ 0),⟨a,one_ne_zero⟩,?_⟩
    funext i
    rw [hx]
    simp [realize,hzero _ (show 0 < (w i).card by rw [hw];exact hd)]
  refine (affineDim_mono hh).trans (affineDim_iUnion_le ?_)
  intro σ
  have hp (i : ι) : PolyOn id (fun z : Z ↦ realize w f v σ z i) := by
    refine PolyOn.sum (f := fun z j ↦ z (.inr (v i,j)) *
      pull (sub (unpack σ (z ∘ Sum.inl))) (w i) (f j)) ?_
    intro j
    apply (PolyOn.coord id _).mul
    exact pull_poly (poly (z := fun z : Z ↦ z ∘ Sum.inl)
      (fun _ ↦ PolyOn.coord id _) σ) _ _
  have he (z : Z) (t : ℂ) (ht : t ≠ 0) :
      realize w f v σ (Sum.elim (fun i ↦ t * z (.inl i))
        (fun i ↦ (t^d)⁻¹ * z (.inr i))) = realize w f v σ z := by
    funext i
    unfold realize
    apply Finset.sum_congr rfl
    intro j _
    change ((t^d)⁻¹ * z (.inr (v i,j))) *
      pull (sub (unpack σ (fun a ↦ t * (z ∘ Sum.inl) a))) (w i) (f j) = _
    rw [scale,pull_smul,hw,smul_eq_mul,mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero _ ht),
      one_mul]
  simpa only [size,Fintype.card_prod] using affineDim_weighted_scaling d _ hp he
end HilbertModality.Rows.Sparse
