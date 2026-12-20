import HilbertModality.GapBlocks

noncomputable section
namespace HilbertModality.Rows.Gap
open TopLayer Lex
variable {H : HF} {R : System} {d r m z : ℕ}

section
variable {t q : ℕ} {w : Fin t → W} {x y : Vec t}

variable {B : Model H (data R d z w x)} {C : Model H (data R d z w y)}
variable {u : Arrow B C} {A : Subst (embDim H)}
variable (h : Family H R d r m z w)
include h

theorem mark (hr : R (r+1) = points axis (r+1) q) (hu : u.Has A)
    {F : Mat (embDim H) (embDim H)} (he : A = sub F) : Sparse q (part h.upper F) := by
  subst A
  have := h.jump
  have hs (x) : data R d z w x (r+1) = points axis (r+1) q :=
    ((h.bend x).same (by omega) (by omega)).trans hr
  exact Arrow.sparse hu (h.bend x).valid (by omega) (hs _) (hs _) _

def output (w : Fin t → W) (y : Vec t) (σ : Fin q → Fin m) (a : Sparse.Slots m q → ℂ)
    (j : Fin t) :=
  ∑ i, y i * pull (sub (Sparse.unpack σ a)) (w i) (delta (w j))

/-- Parameters over a fixed class lie in a finite union of images of
sparse linear substitutions. The scalar on the output is absorbed by an
$r$-th root. This estimate works for both infinitude and dimension. -/
theorem fibre_bound (hi : Function.Injective w) (hm : 0 < m) (hq : q ≤ m)
    (hr : R (r+1) = points axis (r+1) q) :
    ∀ y ∈ (Set.univ : Set (Vec t)), ∀ C : Model H (data R d z w y),
      ∃ U : Set (Vec t), affineDim U ≤ natDim (q + m*(m-q)) ∧
        ∀ x ∈ (Set.univ : Set (Vec t)), ∀ B : Model H (data R d z w x), Arrow B C → x ∈ U := by
  have ht := h.jump
  intro y _ C
  refine ⟨⋃ σ : Fin q → Fin m, output w y σ '' Set.univ,affineDim_iUnion_le ?_,?_⟩
  · intro σ
    have hp (j : Fin t) : PolyOn id (fun a ↦ output w y σ a j) := by
      refine PolyOn.sum (f := fun a i ↦ y i *
        pull (sub (Sparse.unpack σ a)) (w i) (delta (w j))) ?_
      intro i
      apply (PolyOn.const _ _).mul
      exact pull_poly (Sparse.poly (z := id) (fun _ ↦ PolyOn.coord id _) σ) _ _
    exact (affineDim_polynomial_image _ hp).trans_eq (by rw [Extra.univ_dim,Sparse.size])
  intro x _ B u
  obtain ⟨F,hF⟩ := u.inv.matrix (letters h C) (letters h B)
  obtain ⟨σ,a,ha⟩ := Sparse.pack (mark h hr hF rfl) hq hm
  obtain ⟨c,hc⟩ := project h hF
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < r by omega)
  refine Set.mem_iUnion.mpr ⟨σ,fun i ↦ l * a i,Set.mem_univ _,?_⟩
  funext j
  have hd := delta_mem (h.inside j)
  have hb := (box_mem hd).2
  have hh := hc _ (h.room hd) hb
  have he : (∑ i, x i * delta (w j) (w i)) = x j := by simp [delta,hi.eq_iff]
  rw [he] at hh
  rw [hh,output,Sparse.scale,ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hw,hw'⟩ := mem_box.mp (h.inside i)
  rw [pull_smul,hw,hl,smul_eq_mul,restrict_pull F h.upper (w i) hw' _ hb]
  exact mul_left_comm _ _ _

theorem count (hi : Function.Injective w) (hm : 0 < m) (hq : q ≤ m)
    (hr : R (r+1) = points axis (r+1) q) (hg : q + m*(m-q) < t) :
    ModalityAtLeast H 1 := by
  refine Rows.count Set.univ (data R d z w) (fun x _ ↦ (h.bend x).valid)
    (k := q+m*(m-q)) ?_ ?_
  · rwa [Extra.univ_dim,Fintype.card_fin,natDim_le_natDim]
  exact fibre_bound h hi hm hq hr

end

structure Setup (H : HF) (d r m : ℕ) : Prop where
  adm : Admissible H
  depth : 2 ≤ d
  jump : d < r
  len : r ≤ lastDegree H
  pos : 2 ≤ m
  upper : m ≤ embDim H
  defect : coeff H d < monomialCount (embDim H) d
  prev : monomialCount (embDim H) (d-1) ≤ coeff H (d-1)
  room : monomialCount m r ≤ coeff H r
  cap : coeff H (r+1) ≤ r+1

abbrev last (H : HF) := embDim H-1

section
variable (h : Setup H d r m)
include h

theorem shape {p : ℕ → Point} (ha : ∀ i < coeff H (r+1), Active m (p i))
    (hf : ∀ k q, r < k → q ≤ coeff H (r+1) → Sized k q (points p k q)) :
    Shape H (extend H (lex H) r p) d r m (last H) := by
  have hd := h.depth
  have ht := h.jump
  have hm := h.pos
  have hu := h.upper
  have hl := join_layered h.adm (by omega : 0 < r) h.cap (lex_layered h.adm r) p
    (fun i hi ↦ point_in (ha i hi) (by omega) h.room) hf
  have hr := initial (R := lex H) (p := p) h.len ht.le
  refine ⟨hl.valid h.adm.wellFormed, hl.hom,
    (initial h.len (by omega)).trans (lex_first H),hd,ht,hu,
    by unfold last;omega,?_,?_,?_,?_,?_⟩
  · rw [Lost,hr]
    exact fun _ hp ↦ lex_miss hp (missing (by omega) (by omega) h.defect)
  · intro i
    rw [Lost,hr,point_axis]
    by_cases hi : pure i d ∈ seg d (coeff H d)
    · exact .inr (delta_mem hi)
    exact .inl (fun _ hp ↦ lex_miss hp hi)
  · intro i hi
    rw [hr,point_axis]
    exact delta_mem (pure_seg h.adm (by omega) h.room ht.le hi)
  · rw [initial h.len le_rfl];exact lex_cover (by omega) h.room
  intro i
  rw [hull,initial h.len (by omega : d-1 ≤ r)]
  apply in_box (R := lex H) (lex_cover (by omega : 0 < d-1) h.prev)
  · have hs := point_support (axis (last H)) d
    have hs' : Supported (d-1+1) (point (axis (last H)) d) := by
      rwa [Nat.sub_add_cancel (by omega)]
    exact hs'.shifted _
  exact ((axis_active (by unfold last;omega : last H < embDim H)).bound _).shifted _

theorem after (p : ℕ → Point) :
    extend H (lex H) r p (r+1) = points p (r+1) (coeff H (r+1)) := by
  rcases h.len.eq_or_lt with he|he
  · rw [beyond (by omega)]
    simp [extend,stop,he,points]
  exact later he (by omega)

theorem later_row (p : ℕ → Point) {k} (hk : r < k)
    {f} (hf : f ∈ extend H (lex H) r p k) :
    ∃ i < coeff H (r+1), f = point (p i) k := by
  by_cases he : k ≤ lastDegree H
  · rw [later he hk] at hf
    obtain ⟨i,rfl⟩ := hf
    exact ⟨i.val,i.isLt.trans_le (tail h.adm (by omega) h.cap hk),rfl⟩
  simp [extend,stop,he] at hf

end

variable {t : ℕ} {w : Fin t → W} {p : ℕ → Point} (h : Setup H d r m)
include h

theorem bend (hs : Shape H (extend H (lex H) r p) d r m (last H))
    (hw : ∀ j, w j ∈ box m r) {x : Vec t}
    (hz : ∀ i < coeff H (r+1), ∑ j, x j * ev (p i) (w j) = 0) :
    Bend H (extend H (lex H) r p) d r w (factors d (last H) x) := by
  refine ⟨hs.valid,hs.hom,hs.depth,hs.jump,fun i ↦ (mem_box.mp (hw i)).1,?_,?_,?_⟩
  · intro j a ha
    simp [factors,point_support _ _ _ ha]
  · intro j i
    rw [factors,map_smul]
    exact Submodule.smul_mem _ _ (hs.step _)
  intro k hk f hf a ha
  obtain ⟨i,hi,rfl⟩ := later_row h p hk hf
  suffices he : (∑ j, point (p i) k (a + w j) * x j) = 0 by
    simp only [factors,smul_smul,← Finset.sum_smul,he,zero_smul]
  have hc (j) : (a+w j).card = a.card + r :=
    (Multiset.card_add _ _).trans (congrArg _ (mem_box.mp (hw j)).1)
  by_cases he : a.card + r = k
  · rw [← mul_zero (ev (p i) a),← hz i hi,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [point_at _ ((hc j).trans he),ev_add];ring
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [point_support _ _ _ (by rw [hc];exact he),zero_mul]

theorem axes_family (hq : coeff H (r+1) ≤ m) (hw : ∀ j, w j ∈ box m r)
    (hx : ∀ j, w j ∉ pureSet (coeff H (r+1)) r) :
    Family H (extend H (lex H) r axis) d r m (last H) w := by
  have hs := shape h (p := axis) (fun _ hi ↦ axis_active (hi.trans_le hq))
    (fun _ _ hk _ ↦ axes_size (by omega) _)
  refine ⟨hs,hw,fun x ↦ bend h hs hw ?_⟩
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  rw [ev_axis,(mem_box.mp (hw j)).1,
    if_neg (fun hh : w j = pure i r ↦ hx j (hh.symm ▸ pure_mem hi)),mul_zero]

theorem axes_lower (hq : coeff H (r+1) ≤ m)
    (hg : coeff H (r+1) + m*(m-coeff H (r+1)) + coeff H (r+1) < monomialCount m r) :
    ModalityAtLeast H 1 := by
  let q := coeff H (r+1)
  have hx : (pureSet q r).card + (q + m*(m-q) + 1) ≤ monomialCount m r := by
    have hh := pure_bound (q := q) (d := r)
    unfold q at *
    omega
  obtain ⟨w,hw,he⟩ := outside _ hx
  exact count (axes_family h hq (fun i ↦ (he i).1) (fun i ↦ (he i).2)) hw
    (by have := h.pos;omega) hq (after h _) (by unfold q;omega)
end HilbertModality.Rows.Gap
