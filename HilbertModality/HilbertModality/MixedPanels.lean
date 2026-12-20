import HilbertModality.ThreeRays

/-! Replacing binary rows by point evaluations with lower degree terms. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand
open Module Fibers TopLayer Infinitesimal Lex
variable {H : HF} {r k : ℕ} {R : System} {f : Row} {i : ℕ} {D : ℂ →+ ℂ}
variable {p : ℕ → Point} {F : ℕ → Row} {b : ℕ} {A : Change} {x : ℕ → ℂ} {q : ℕ}

theorem interpolate (hx : Function.Injective (fun i : Fin (r+1) ↦ x i.val))
    (hs : Supported r f) (hb : Bounded 2 f) :
    f ∈ Submodule.span ℂ (points (dot ∘ x) r (r+1)) := by
  let E := Box 2 r → ℂ
  let v : Fin (r+1) → E := fun i w ↦ point (dot (x i)) r w.val
  have hv : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    refine Curve.separate_powers hx (s := Finset.univ) (k := r) (by simp) c ?_
      i (Finset.mem_univ _)
    intro t ht
    let w : Box 2 r := ⟨binaryWord r t,mem_box.mpr ⟨binary_card ht,binary_fits _ _⟩⟩
    have hh := congrFun hc w
    unfold E at hh
    simpa [v,w,Finset.sum_apply,atWord _ _ ht] using hh
  have hu : (fun w : Box 2 r ↦ f w.val) ∈ Submodule.span ℂ (Set.range v) := by
    rw [hv.span_eq_top_of_card_eq_finrank' (by
      unfold E;rw [finrank_pi,box_count,binary_monomials,Fintype.card_fin])]
    exact Submodule.mem_top
  let B := points (dot ∘ x) r (r+1)
  have ht : ∀ p ∈ Submodule.span ℂ (Set.range v), ∃ g ∈ Submodule.span ℂ B,
      (∀ w : Box 2 r, g w.val = p w) ∧ Supported r g ∧ Bounded 2 g := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact ⟨_,Submodule.subset_span (show point (dot (x i)) r ∈ B from ⟨i,rfl⟩),
        fun _ ↦ rfl,point_support _ _,(active _).bound _⟩
    | zero => exact ⟨0,Submodule.zero_mem _,fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨u,hu,he,hs,hb⟩ := h₁
      obtain ⟨w,hw,he',hs',hb'⟩ := h₂
      refine ⟨u+w,Submodule.add_mem _ hu hw,fun a ↦ ?_,hs.add hs',?_⟩
      · simp [he,he'];rfl
      intro a ha;simp [hb _ ha,hb' _ ha]
    | smul c _ _ h =>
      obtain ⟨u,hu,he,hs,hb⟩ := h
      exact ⟨c • u,Submodule.smul_mem _ _ hu,fun a ↦ by simp [he];rfl,hs.smul _,
        fun a ha ↦ by simp [hb _ ha]⟩
  obtain ⟨g,hg,he,hg',hg''⟩ := ht _ hu
  have : g = f := by
    funext w
    by_cases hi : w.card = r
    · by_cases hz : fits 2 w
      · exact he ⟨w,mem_box.mpr ⟨hi,hz⟩⟩
      rw [hb _ hz,hg'' _ hz]
    rw [hs _ hi,hg' _ hi]
  exact this ▸ hg

namespace Panel
open Curve
variable {G : ℕ → Row}

def leaf (r : ℕ) (x : ℕ → ℂ) (G : ℕ → Row) (i : ℕ) := point (dot (x i)) r + G i

def cardRow (r : ℕ) (x : ℕ → ℂ) (G : ℕ → Row) : Option (Fin (r+1)) → Row
  | none => point (axis 2) r
  | some i => leaf r x G i

def cap (r q : ℕ) (x : ℕ → ℂ) (G : ℕ → Row) :=
  if r < q then Set.range (cardRow r x G)
  else Set.range (fun i : Fin (r+1) ↦ leaf r x G i)

def deck (H : HF) (r q : ℕ) (x : ℕ → ℂ) (G : ℕ → Row) : System :=
  place (core H) r (cap r q x G)

theorem topRow : deck H r q x G r = cap r q x G := by simp [deck,place]

theorem lowRow (hk : k < r) : deck H r q x G k = core H k :=
  if_neg hk.ne

theorem leaf_mem (hi : i ≤ r) : leaf r x G i ∈ cap r q x G := by
  rw [cap];split
  · exact ⟨some ⟨i,by omega⟩,rfl⟩
  exact ⟨⟨i,by omega⟩,rfl⟩

theorem z_mem (hq : r < q) : point (axis 2) r ∈ cap r q x G := by
  rw [cap,if_pos hq]
  exact ⟨none,rfl⟩

theorem cases_cap (hf : f ∈ cap r q x G) :
    (∃ i ≤ r, f = leaf r x G i) ∨ r < q ∧ f = point (axis 2) r := by
  rw [cap] at hf
  split at hf
  · obtain ⟨_|i,rfl⟩ := hf
    · exact .inr ⟨by assumption,rfl⟩
    exact .inl ⟨i,by omega,rfl⟩
  obtain ⟨i,rfl⟩ := hf
  exact .inl ⟨i,by omega,rfl⟩

structure Fits (H : HF) (r q : ℕ) (x : ℕ → ℂ) (G : ℕ → Row) : Prop where
  shape : Profile H r q
  distinct : Function.Injective (fun i : Fin (r+1) ↦ x i.val)
  limit : ∀ i, i ≤ r → ∀ w : W, r < w.card → G i w = 0
  binary : ∀ i, i ≤ r → ∀ j, j ≤ r → G i (binaryWord r j) = 0
  step : ∀ i, i ≤ r → ∀ l, shift l (G i) ∈ through (core H) (r-1)

theorem inside :
    through (core H) (r-1) ≤ through (deck H r q x G) r := by
  apply Submodule.span_le.mpr
  rintro f ⟨j,hj,hk,hf⟩
  apply incl hj (by omega : j ≤ r)
  apply Submodule.subset_span
  rw [lowRow (by omega)]
  exact hf

section
variable (h : Fits H r q x G)
include h

theorem Fits.card : Sized r (coeff H r) (cap r q x G) := by
  have hr := h.shape.deg
  have hu (c : Vec (r+1))
      (hc : ∀ t, t ≤ r → ∑ i, c i*leaf r x G i (binaryWord r t) = 0) (j) :
      c j = 0 := by
    apply separate_powers h.distinct (s := Finset.univ) (k := r) (by simp)
      c _ j (Finset.mem_univ _)
    intro t ht
    simpa only [leaf,Pi.add_apply,atWord _ _ ht,if_true,fun i : Fin (r+1) ↦
      h.binary i.val (by omega) _ ht,add_zero]
      using hc t ht
  rw [cap,h.shape.dims r (by omega) le_rfl]
  split
  · apply sized _ (by simp)
    refine full_of_coeff ?_
    intro c hc
    simp only [Fintype.sum_option,cardRow] at hc
    have hz := hu (fun i ↦ c (some i)) (fun t ht ↦ by
      simpa only [zpower (by omega : 0 < r),mul_zero,zero_add] using
        hc _ (binary_card ht))
    rintro (_|i)
    · simpa [hz,point_axis,delta] using hc _ (pure_card 2 r)
    exact hz i
  exact ⟨_,rfl,full_of_coeff (fun c hc ↦ hu c (fun t ht ↦ hc _ (binary_card ht)))⟩

end

section
variable (h : Fits H r q x G)
include h

theorem Fits.base : Base H (deck H r q x G) r := by
  have hl := h.shape.layers
  have ls : Base H (core H) (r-1) := lowerLayers
    ⟨fun k hk he ↦ hl.size k hk (by omega),
      fun k hk he ↦ hl.homogeneous k hk (by omega),
      fun k hk he ↦ hl.step k hk (by omega)⟩
  have hr := h.shape.deg
  constructor
  · intro k hk he
    rcases he.eq_or_lt with rfl|ht
    · rw [topRow];exact h.card
    rw [lowRow ht];exact hl.size k hk ht.le
  · intro k hk he f hf w hw
    rcases he.eq_or_lt with rfl|ht
    · rw [topRow] at hf
      rcases cases_cap hf with ⟨i,hi,rfl⟩|⟨_,rfl⟩
      · simp [leaf,point_support _ _ w hw.ne',h.limit _ hi w hw]
      exact point_support _ _ _ hw.ne'
    rw [lowRow ht] at hf;exact ls.support _ hk (by omega) _ hf _ hw
  intro k hk he f hf l
  apply inside
  rcases he.eq_or_lt with rfl|ht
  · rw [topRow] at hf
    rcases cases_cap hf with ⟨i,hi,rfl⟩|⟨hh,rfl⟩
    · rw [leaf,map_add]
      apply Submodule.add_mem _ _ (h.step _ hi l)
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)] at hr ⊢
      rw [point_shift _ (by omega : 0 < k-1)]
      simp only [Nat.add_sub_cancel]
      exact Submodule.smul_mem _ _ (incl (by omega : 0 < k-1) le_rfl
        (in_box (plane _ _) (point_support _ _) ((active _).bound _)))
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ k),point_shift _ (by omega : 0 < k-1)]
    simp only [Nat.add_sub_cancel]
    exact Submodule.smul_mem _ _ (incl (by omega : 0 < k-1) le_rfl
      (Submodule.subset_span (h.shape.extra (by omega) (by omega) (by omega))))
  rw [lowRow ht] at hf
  exact ls.step _ hk (by omega) _ hf _

theorem Fits.branch (ha : Admissible H) (hc : coeff H (r+1) = b)
    (hb : b ≤ r+1) (hg : ∀ i, i < b → G i = 0)
    (hf : Away r b F)
    (ht : ∀ i, i < b → ∀ w : W, r+1 < w.card → F i w = 0)
    (hs : ∀ i, i < b → ∀ j, shift j (F i) ∈ through (deck H r q x G) r) :
    Branch H (deck H r q x G) r b (dot ∘ x) F := by
  have hr := h.shape.deg
  refine ⟨ha,by omega,hc,hb,h.base,?_,hs,ht,?_⟩
  · intro i hi
    apply incl (by omega : 0 < r) le_rfl
    apply Submodule.subset_span
    rw [topRow]
    simpa [leaf,hg i hi] using (leaf_mem (r := r) (q := q) (x := x) (G := G)
      (i := i) (by omega))
  intro k hk _
  have hm := (tail ha (by omega : 0 < r+1) (hc.trans_le hb) hk).trans hc.le
  have hx : Function.Injective (fun i : Fin b ↦ x i.val) :=
    h.distinct.comp (Fin.castLE_injective hb)
  exact Strand.full hx hf hk hm (by omega)

end

theorem listing (h : Profile H r q) {P : Set (Vec 2)}
    {G : Vec 2 → ℕ → Row}
    (hg : ∀ i w, PolyOn id (fun a ↦ G a i w)) (hk : 0 < k) (he : k ≤ r) :
    Listable P (coeff H k) (fun a ↦ deck H r q (nodes a) (G a) k) := by
  rcases he.eq_or_lt with rfl|ht
  · have hv (i w) : PolyOn id (fun a ↦ leaf k (nodes a) (G a) i w) :=
      (point_poly (p := fun a ↦ dot (nodes a i)) (Fork.points_poly i) k w).add (hg i w)
    simp only [topRow,cap,h.dims k hk le_rfl]
    split
    · apply Listable.range (fun a ↦ cardRow k (nodes a) (G a)) (by simp) _ (fun _ _ ↦ rfl)
      rintro (_|i) w
      · exact .const _ _
      exact hv i w
    exact ⟨fun a i ↦ leaf k (nodes a) (G a) i,fun i ↦ hv _,fun _ _ ↦ rfl⟩
  simp only [lowRow ht]
  exact Listable.of_const (h.layers.size _ hk ht.le) (fun _ _ ↦ rfl)

theorem level (hs : Branch H R r b p F) (hA : Moves (rays H R r p F) A D)
    (hk : 0 < k) (he : k ≤ r) (hf : f ∈ R k) :
    ∃ g ∈ through R k, ∀ w : W, 0 < w.card → rate A D f w = g w := by
  have ht : f ∈ rays H R r p F k := by rw [rays,if_pos he];exact hf
  obtain ⟨g,hg,hg'⟩ := hA _ (read hk ht)
  have hu := trim hs.valid hg (k := k) (by
    intro a ha
    rw [← hg' a (by omega),rate,hs.base.support k hk he _ hf a ha,map_zero,
      vanish _ (fun b hb ↦ hs.base.support k hk he _ hf b (by omega)),sub_zero])
  have hh : through (rays H R r p F) k ≤ through R k := by
    apply Submodule.span_le.mpr
    rintro u ⟨j,hj,hk,hf⟩
    rw [rays,if_pos (hk.trans he)] at hf
    exact incl hj hk (Submodule.subset_span hf)
  exact ⟨g,hh hu,hg'⟩

theorem leaf_test (h : Fits H r q x G)
    (hs : Branch H (deck H r q x G) r b p F)
    (hA : Moves (rays H (deck H r q x G) r p F) A D)
    (hi : i ≤ r) :
    ∃ g ∈ through (deck H r q x G) r, ∀ w : W, 0 < w.card →
      rate A D (leaf r x G i) w = g w :=
  level hs hA (by have := h.shape.deg;omega) le_rfl (by rw [topRow];exact leaf_mem hi)
end Panel
end HilbertModality.Rows.Tangent.Strand
