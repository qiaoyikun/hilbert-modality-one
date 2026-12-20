import HilbertModality.MixedPanels

/-! Moments and coefficient comparisons on corrected binary rows. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {r : ℕ} {g : Row} {i j : ℕ} {D : ℂ →+ ℂ}
variable {p : ℕ → Point} {F : ℕ → Row} {b : ℕ} {A : Change} {x : ℕ → ℂ} {q : ℕ}
variable {G : ℕ → Row}

def Visible (r q : ℕ) (w : W) :=
  (r ≤ w.card ∨ 2 ∈ w) ∧ (w = pure 2 w.card → q ≤ w.card)

theorem showBinary (hr : 0 < r) (q : ℕ) (hj : j ≤ r) : Visible r q (binaryWord r j) := by
  refine ⟨.inl (binary_card hj).ge,fun he ↦ False.elim ?_⟩
  have hb := binary_fits r j
  rw [binary_card hj] at he
  rw [he] at hb
  exact lt_irrefl 2 (hb 2 (Multiset.mem_replicate.mpr ⟨hr.ne',rfl⟩))

theorem showX (r q) : Visible r q (mon 1 0 1) := ⟨.inr (by decide),by
  intro h;exact False.elim ((by decide : mon 1 0 1 ≠ pure 2 (mon 1 0 1).card) h)⟩

theorem showY (r q) : Visible r q (mon 0 1 1) := ⟨.inr (by decide),by
  intro h;exact False.elim ((by decide : mon 0 1 1 ≠ pure 2 (mon 0 1 1).card) h)⟩

theorem showZ (r) (hq : 0 < q) : Visible r q (pure 2 q) :=
  ⟨.inr (Multiset.mem_replicate.mpr ⟨hq.ne',rfl⟩),fun _ ↦ (pure_card _ _).ge⟩

theorem observe (h : Profile H r q) (hg : g ∈ through (deck H r q x G) r) :
    ∃ c : Vec (r+1), ∀ w, Visible r q w →
      g w = ∑ i, c i * leaf r x G i w := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk,he,hf⟩ := hf
    rcases he.eq_or_lt with rfl|ht
    · rw [topRow] at hf
      rcases cases_cap hf with ⟨i,hi,rfl⟩|⟨hh,rfl⟩
      · let j : Fin (k+1) := ⟨i,by omega⟩
        exact ⟨fun l ↦ if j = l then 1 else 0,fun w _ ↦ by simp [ite_mul,j]⟩
      refine ⟨0,fun w hw ↦ ?_⟩
      have hn : w ≠ pure 2 k := by
        intro hw'
        have hx := hw.2 (by rw [hw',pure_card])
        rw [hw',pure_card] at hx
        omega
      simp [point_axis,delta,hn]
    rw [lowRow ht] at hf
    refine ⟨0,fun w hw ↦ ?_⟩
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    by_cases hc : w.card = k
    · have hz := hw.1.resolve_left (by omega)
      obtain ⟨a,ha,rfl⟩ := plain_mem hf
      apply if_neg
      rintro rfl
      rcases Mixed.piece.mp ha with ha|⟨hh,he⟩
      · exact lt_irrefl 2 ((mem_box.mp ha).2 2 hz)
      have := hw.2 (by rwa [hc])
      rw [h.dims k hk ht.le,if_neg (by omega)] at hh
      omega
    exact (Mixed.hom hf).1 _ hc
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨c,hc⟩ := hi
    obtain ⟨d,hd⟩ := hj
    exact ⟨c+d,fun w hw ↦ by simp [hc w hw,hd w hw,add_mul,Finset.sum_add_distrib]⟩
  | smul t _ _ hi =>
    obtain ⟨c,hc⟩ := hi
    exact ⟨t • c,fun w hw ↦ by simp [hc w hw,mul_assoc,Finset.mul_sum]⟩

def Moments (A : Change) (D : ℂ →+ ℂ) (x : ℕ → ℂ) (r i : ℕ) (c : Vec (r+1)) :=
  ∀ t, t ≤ r → rate A D (point (dot (x i)) r) (binaryWord r t) =
    ∑ j, c j * x j.val ^ t

theorem watch (h : Fits H r q x G) (hs : Branch H (deck H r q x G) r b p F)
    (hA : Moves (rays H (deck H r q x G) r p F) A D)
    (hi : i ≤ r)
    (ht : ∀ j, j ≤ r → rate A D (G i) (binaryWord r j) = 0) :
    ∃ c : Vec (r+1), Moments A D x r i c ∧
      ∀ w, 0 < Multiset.card w → Visible r q w →
        rate A D (leaf r x G i) w = ∑ j, c j * leaf r x G j w := by
  obtain ⟨u,hu,he⟩ := leaf_test h hs hA hi
  obtain ⟨c,hc⟩ := observe h.shape hu
  refine ⟨c,?_,fun w hw hh ↦ (he _ hw).trans (hc _ hh)⟩
  intro t hh
  have hr := h.shape.deg
  have := (he _ (by rw [binary_card hh];omega)).trans
    (hc _ (showBinary (by omega) _ hh))
  simpa only [leaf,rate_add,ht t hh,Pi.add_apply,atWord _ _ hh,if_true,add_zero,
    fun j : Fin (r+1) ↦ h.binary j (by omega) t hh] using this

theorem pin (hD : Leibniz D) (hx : Function.Injective (fun i : Fin (r+1) ↦ x i.val))
    (hr : 0 < r) (i : Fin (r+1)) {c : Vec (r+1)}
    (he : Moments A D x r i c) (l : Fin (r+1)) (hl : l ≠ i) (hz : c l = 0) :
    normal A D (x i) = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let v := fun j : Fin (r+1+1) ↦
    c j * (x j - x i) - if i = j then normal A D (x i) else 0
  have hv : v i = 0 := by
    apply separate_powers hx (s := Finset.univ.erase l) (k := r)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)];simp)
      v _ i (by simp [Ne.symm hl])
    intro t ht
    have hu := recurrence A hD (x i) hr ht
    rw [lead,he (t+1) (by omega),he t (by omega),Finset.mul_sum,
      ← Finset.sum_sub_distrib] at hu
    have hv := Finset.sum_erase_add _ (fun j ↦ v j*x j.val^t) (Finset.mem_univ l)
    simp only [show v l = 0 by simp [v,hz,Ne.symm hl],zero_mul,add_zero] at hv
    rw [hv]
    simp only [v,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    rw [sub_eq_zero,← hu]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ];ring
  simpa [v] using hv

theorem mass (hD : Leibniz D) (hx : Function.Injective (fun i : Fin (r+1) ↦ x i.val))
    (hr : 0 < r) (i : Fin (r+1)) {c : Vec (r+1)}
    (he : Moments A D x r i c) (hn : normal A D (x i) = 0)
    (f : ℕ → ℂ) :
    ∑ j, c j*f j.val = -(r*(lin A 0 0+x i*lin A 0 1))*f i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let z := -((r+1:ℂ)*(lin A 0 0+x i*lin A 0 1))
  have hu (t) (ht : t ≤ r+1) :
      rate A D (point (dot (x i)) (r+1)) (binaryWord (r+1) t) = z*x i^t := by
    induction t with
    | zero => simp [z,coefficient A hD]
    | succ t ih =>
      have hh := recurrence A hD (x i) hr (by omega : t ≤ r)
      rw [lead,hn,zero_mul,sub_eq_zero,ih (by omega)] at hh
      rw [hh,pow_succ];ring
  let v := fun j : Fin (r+1+1) ↦ c j - if i = j then z else 0
  have hv (j) : c j = if i = j then z else 0 := by
    apply sub_eq_zero.mp
    apply separate_powers hx (s := Finset.univ) (k := r+1) (by simp)
      v _ j (Finset.mem_univ j)
    intro t ht
    simp only [v,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,← he t ht,hu t ht,sub_self]
  simp [hv,z,ite_mul]

theorem vanishes (h : Profile H r q) (_hr : 2 < r)
    (hc : ∀ i, i ≤ r → G i (pure 2 q) = 0)
    (hg : g ∈ through (deck H r q x G) r) : g (pure 2 q) = 0 := by
  have hq := h.pow
  obtain ⟨c,he⟩ := observe h hg
  rw [he _ (by exact showZ r (by omega))]
  apply Finset.sum_eq_zero
  intro i _
  have hx : point (dot (x i)) r (pure 2 q) = 0 := by
    apply (active _).bound
    intro hh
    exact lt_irrefl 2 (hh _ (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  rw [leaf,Pi.add_apply,hx,hc _ (by omega),add_zero,mul_zero]

theorem deck_flat (hr : 2 < r) (hs : Branch H (deck H r q x G) r b p F)
    (hA : Moves (rays H (deck H r q x G) r p F) A D) : Flat A :=
  flat hs.valid hA (by rw [rays,if_pos hr.le,lowRow hr])
end HilbertModality.Rows.Tangent.Strand.Panel
