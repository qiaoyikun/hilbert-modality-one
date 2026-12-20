import HilbertModality.QuarticSelectors
import HilbertModality.CubicPatchBounds

/-! Lexicographic quartic layers with a tail of nested collinear points. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {ι : Type} {k n d : ℕ} {t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

structure Shape (H : HF) : Prop where
  adm : Admissible H
  n : 3 ≤ embDim H
  quad : 6 ≤ coeff H 2
  low : 4 ≤ coeff H 3
  high : coeff H 3 < 10
  quart : 5 ≤ coeff H 4
  cap : coeff H 4 ≤ 15
  tail : coeff H 5 ≤ 4

def data (H : HF) := extend H (lex H) 4 p

structure Pack (H : HF) (w : Fin t → W) : Prop where
  inj : Function.Injective w
  leading : ∀ i, ∃ a, a ∈ box 2 3 ∧ w i = 2 ::ₘ a
  present : ∀ i, w i ∈ seg 4 (coeff H 4)

section
variable {w : Fin t → W}

theorem Pack.fail (hw : Pack H w) (i) : ¬fits 2 (w i) := by
  obtain ⟨a,_,he⟩ := hw.leading i
  exact fun h ↦ lt_irrefl 2 (h 2 (by simp [he]))

theorem Pack.boxes (hw : Pack H w) (l) : word w l ∈ box 3 4 := by
  cases l with
  | inl v => exact box_mono (by decide : 2 ≤ 3) _ v.property
  | inr i =>
    obtain ⟨a,ha,he⟩ := hw.leading i
    obtain ⟨hh,hf⟩ := mem_box.mp (box_mono (by decide : 2 ≤ 3) _ ha)
    simpa [word,he,mem_box,fits,hh] using hf

theorem pack (ht : t ≤ 4) (hc : 5+t ≤ coeff H 4) :
    ∃ w : Fin t → W, Pack H w := by
  obtain ⟨a,hi,ha⟩ := CubicPatch.enumerate (seg 3 t) (seg_card _ _ (by omega))
  refine ⟨fun i ↦ 2 ::ₘ a i,⟨fun i j he ↦ hi ((Multiset.cons_inj_right _).mp he),
    fun i ↦ ⟨a i,seg_bounded (by rw [Nat.multichoose_eq];exact ht) (ha i),rfl⟩,?_⟩⟩
  intro i
  apply seg_mono _ hc
  have hb : base 3 (5+t) = 2 := base_eq (by rw [Nat.multichoose_eq];exact Nat.le_add_right 5 t)
    (by rw [Nat.multichoose_eq];change 5+t < 15;omega)
  have hr : rem 3 (5+t) = t := by rw [rem,hb,Nat.multichoose_eq];change 5+t-5=t;omega
  rw [seg,hb,hr]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a i,ha i,rfl⟩)

end

section
variable {w : Fin t → W} (h : Shape H)
include h

theorem len : 4 ≤ lastDegree H :=
  next_bound (d := 3) (by change 0 < coeff H 4;have := h.quart;omega)

theorem first : data H 1 = plain (box (embDim H) 1) :=
  (initial (len h) (by decide : 1 ≤ 4)).trans (lex_first H)

theorem layer : Layered H (lastDegree H) (join H (lex H) 4 p) := by
  apply join_layered h.adm (by decide) (h.tail.trans (by decide)) (lex_layered h.adm _)
  · exact fun i _ ↦ point_in (Line.active 0 i) (by decide) h.quart
  intro k l hk hl
  change l ≤ coeff H 5 at hl
  exact ⟨_,rfl,(Line.distinct _ l).full (by rw [Fintype.card_fin];have := h.tail;omega)⟩

theorem valid : Valid H (data H) := (layer h).valid h.adm.wellFormed

theorem after {k} (hk : 4 < k) : data H k = points p k (coeff H k) := by
  by_cases hh : k ≤ lastDegree H
  · exact later hh hk
  rw [(valid h).cut k (by omega) (not_le.mp hh),beyond (not_le.mp hh)]
  simp [points]

theorem bin (j : ℕ) : BinRow j ∈ hull (data H) 4 := by
  rw [hull,data,initial (len h) le_rfl]
  exact point_in (Line.active 0 j) (by decide) h.quart

theorem mixed (hw : Pack H w) (i) : delta (w i) ∈ data H 4 := by
  rw [data,initial (len h) le_rfl]
  exact delta_mem (hw.present i)

theorem in_four {y} (hy : y ∈ data H 4) : Bounded 3 y := by
  rw [data,initial (len h) le_rfl] at hy
  obtain ⟨a,ha,rfl⟩ := plain_mem hy
  exact (box_mem (n := 3) (delta_mem (seg_bounded
    (by rw [Nat.multichoose_eq];exact h.cap) ha))).2

end

section
variable {w : Fin t → W} (h : Shape H)
include h

structure Slots (H : HF) (f : Fin 5 → Row) (g : Fin t → Row) : Prop where
  left : ∀ i, InBox 3 3 (f i)
  right : ∀ i, InBox 3 3 (g i)
  vanish : ∀ i : Fin 5, i.val < coeff H 5 → f i = 0

theorem bend (hw : Pack H w) (hs : Slots H f g) :
    Bend H (data H) 3 4 (word w) (edit f g) := by
  refine ⟨valid h,(layer h).hom,by decide,by decide,fun i ↦ (mem_box.mp (hw.boxes i)).1,
    fun i ↦ (in_cell hs.left hs.right i).supp,?_,?_⟩
  · intro i j
    change shift j _ ∈ hull _ 2
    rw [hull,data,initial (len h) (by decide : 2 ≤ 4)]
    have hi := in_cell hs.left hs.right i
    exact in_box (R := lex H) (n := 3) (lex_cover (by decide : 0 < 2) h.quad)
      (hi.supp.shifted j) (hi.bound.shifted j)
  intro k hk v hv a ha
  rw [after h hk] at hv
  obtain ⟨j,rfl⟩ := hv
  have hj : j.val < coeff H 5 := j.isLt.trans_le
    (tail h.adm (by decide : 0 < 5) (h.tail.trans (by decide)) hk)
  let i : Fin 5 := ⟨j.val,hj.trans_le (h.tail.trans (by decide))⟩
  have hz (l : Out t) : point (p j.val) k (a + word w l) =
      (if a.card+4 = k then ev (p j.val) a else 0) * BinRow i (word w l) := by
    have hc := (mem_box.mp (hw.boxes l)).1
    rw [BinRow,point_at _ hc,point,atDeg,Multiset.card_add,hc,ev_add]
    split <;> simp [i]
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,hz,smul_eq_mul,Pi.zero_apply,mul_assoc]
  rw [← Finset.mul_sum]
  have hh := read_binary hw.fail f g y i
  rw [hs.vanish _ hj,Pi.zero_apply] at hh
  simp_rw [mul_comm (BinRow _ _) (edit _ _ _ _)]
  rw [hh,mul_zero]

end

variable {w : Fin t → W} (h : Shape H)
include h

def sys (H : HF) (w : Fin t → W) (f : Fin 5 → Row) (g : Fin t → Row) :=
  changed (data H) (word w) (edit f g)

theorem family {P : Set (ι → ℂ)}
    {f : (ι → ℂ) → Fin 5 → Row} {g : (ι → ℂ) → Fin t → Row}
    (hw : Pack H w) (hp : ConstructibleSet P) (hs : ∀ x ∈ P, Slots H (f x) (g x))
    (hf : ∀ i a, PolyOn id (fun x ↦ f x i a)) (hg : ∀ i a, PolyOn id (fun x ↦ g x i a)) :
    Motion.Family H P (fun x ↦ sys H w (f x) (g x)) (embDim H) := by
  refine Bend.family (valid h) hp (first h) (fun x hx ↦ bend h hw (hs x hx)) ?_
  rintro (z|i) a
  · simp only [edit,Sum.elim_inl,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact PolyOn.sum (f := fun x i ↦ dual i z * f x i a)
      (fun _ ↦ (PolyOn.const _ _).mul (hf _ _))
  exact hg i a

theorem five (hw : Pack H w) (hs : Slots H f g) :
    sys H w f g 5 = points p 5 (coeff H 5) :=
  ((bend h hw hs).same (by decide) (by decide)).trans (after h (by decide))

theorem zero {i} (hi : 2 ≤ i) (v) (hv : v ∈ data H 3) : v (pure i 3) = 0 := by
  rw [data,initial (len h) (by decide : 3 ≤ 4)] at hv
  apply lex_miss hv
  intro hh
  have hu := h.high
  have hb := seg_bounded (n := 3) (by rw [Nat.multichoose_eq];exact hu.le) hh
  have he := (mem_box.mp hb).2 i (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩)
  obtain rfl : i = 2 := by omega
  exact missing (by decide : 0 < 3) (by decide : 0 < 3) hu hh

theorem axis_in {j} (hj : j < 2) : point (axis j) 3 ∈ data H 3 := by
  rw [data,initial (len h) (by decide : 3 ≤ 4),point_axis]
  exact lex_cover (H := H) (n := 2) (by decide : 0 < 3) h.low (delta_mem (axis_box _ hj))
end HilbertModality.Rows.QuarticTail
