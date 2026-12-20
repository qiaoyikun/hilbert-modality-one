import HilbertModality.QuarticComparison

/-! Counting the independent corrections as the fourth layer grows. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {n d : ℕ} {t : ℕ}

section
variable {s : ℕ} {a : Fin s → W} {w : Fin t → W}

structure Choices (H : HF) (a : Fin s → W) : Prop where
  inj : Function.Injective a
  key : ∃ i, a i = pure 2 3
  present : ∀ i, a i ∈ box 3 3
  missing : ∀ l, ∃ i j, i < 3 ∧ j < 3 ∧ a l = 2 ::ₘ i ::ₘ {j} ∧
    (∀ v ∈ data H 3, v (2 ::ₘ i ::ₘ {j}) = 0) ∧
    (i = 2 ∨ (coeff H 3 ≤ 6 ∧ coeff H 5 = 4))

abbrev Index (H : HF) (s t : ℕ) := (Fin s × Fin (5-coeff H 5)) ⊕ Fin t

def lhs (H : HF) (a : Fin s → W) (x : Index H s t → ℂ) (j : Fin 5) : Row :=
  if hj : coeff H 5 ≤ j.val then
    mix a (fun i ↦ x (.inl (i,⟨j.val-coeff H 5,by omega⟩))) else 0

def rhs (H : HF) (x : Index H s t → ℂ) (i : Fin t) : Row :=
  x (.inr i) • point (axis 2) 3

theorem slots (ha : Choices H a) (x : Index H s t → ℂ) :
    Slots H (lhs H a x) (rhs H x) where
  left j := by
    rw [lhs];split
    · exact ⟨(mix_box _ ha.present).1,(mix_box _ ha.present).2⟩
    exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  right _ := (InBox.point (axis_active (by decide : 2 < 3))).smul _
  vanish i hi := by rw [lhs,dif_neg (not_le.mpr hi)]

theorem lhs_poly (H : HF) (a : Fin s → W) (i : Fin 5) (v) :
    PolyOn id (fun x : Index H s t → ℂ ↦ lhs H a x i v) := by
  by_cases hi : coeff H 5 ≤ i.val
  · simp only [lhs,dif_pos hi,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact PolyOn.sum (f := fun (x : Index H s t → ℂ) j ↦
      x (.inl (j,⟨i.val-coeff H 5,by omega⟩)) * delta (a j) v)
      (fun _ ↦ (PolyOn.coord _ _).mul (PolyOn.const _ _))
  simp only [lhs,dif_neg hi];exact .const _ _

theorem rhs_poly (H : HF) (i : Fin t) (v) :
    PolyOn id (fun x : Index H s t → ℂ ↦ rhs H x i v) :=
  (PolyOn.coord _ _).mul (PolyOn.const _ _)

def atLevel (H : HF) (j : Fin (5-coeff H 5)) : Fin 5 := ⟨j.val+coeff H 5,by omega⟩

theorem value (ha : Choices H a) (x : Index H s t → ℂ) (i j) :
    lhs H a x (atLevel H j) (a i) = x (.inl (i,j)) := by
  have hh : coeff H 5 ≤ (atLevel H j).val := Nat.le_add_left _ _
  rw [lhs,dif_pos hh,mix_at ha.inj]
  simp [atLevel]

theorem lower (h : Shape H) (ha : Choices H a) (hw : Pack H w)
    (hd : 2+cost (coeff H 5) ≤ s*(5-coeff H 5)+t) : ModalityAtLeast H 2 := by
  obtain ⟨i,hi⟩ := ha.key
  let j : Fin (5-coeff H 5) := ⟨0,by have := h.tail;omega⟩
  let P := {x : Index H s t → ℂ | x (.inl (i,j)) ≠ 0}
  have hp : AlgebraicSet Pᶜ := by
    simp only [P,Set.compl_setOf,ne_eq,not_not]
    exact algebraic_equation (PolyOn.coord id _) (PolyOn.const id _)
  have hc : ConstructibleSet P := by simpa using hp.constructible.compl
  have hh := family h hw hc (fun x _ ↦ slots ha x) (lhs_poly H a) (rhs_poly H)
  refine LineFlag.lower hh h.n h.tail (fun _ ↦ five h hw (slots ha _)) ?_ ?_ ?_ ?_
  · rw [Quad.dim_of_algebraic_compl hp (show P.Nonempty from ⟨fun _ ↦ 1,one_ne_zero⟩),
      natDim_le_natDim]
    simpa only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hd
  · exact fun _ _ _ _ _ _ hu ↦ closed h hw (slots ha _) (slots ha _) hu
  · intro x y B C u A hu
    apply full_closed h hw (slots ha _) (slots ha _) hu
    exact ⟨atLevel H j,by rw [← hi,value ha];exact y.property⟩
  intro x y B C u A hu hf
  obtain ⟨D,hD⟩ := Motion.expand hu 3
  funext z
  rcases z with ⟨l,v⟩|l
  · obtain ⟨m,n,hm,hn,he,hx,hr⟩ := ha.missing l
    rw [← value ha x.val l v,← value ha y.val l v,he]
    exact recover h hw (slots ha _) (slots ha _) hu hf hD hm hn hx hr _
  have hz := mixed_read h hw (slots ha _) (slots ha _) hu hf hD l
  simpa [rhs,point_axis,delta] using hz

end

theorem three (h : Shape H) (hb : coeff H 3 ≤ 7) :
    Choices H (fun i : Fin 3 ↦ 2 ::ₘ 2 ::ₘ {i.val}) := by
  refine ⟨fun i j he ↦ Fin.ext (by simpa using he),⟨2,rfl⟩,?_,?_⟩
  · intro i
    simp [mem_box,fits]
  exact fun i ↦ ⟨2,i,by decide,i.isLt,rfl,double h hb _,.inl rfl⟩

theorem one (h : Shape H) : Choices H (fun _ : Fin 1 ↦ pure 2 3) :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _,⟨0,rfl⟩,fun _ ↦ axis_box _ (by decide),
    fun _ ↦ ⟨2,2,by decide,by decide,rfl,zero h le_rfl,.inl rfl⟩⟩

theorem all (h : Shape H) (hb : coeff H 3 ≤ 6) (hq : coeff H 5 = 4) :
    ∃ a : Fin (10-coeff H 3) → W, Choices H a := by
  let S := box 3 3 \ seg 3 (coeff H 3)
  have hc : S.card = 10-coeff H 3 := by
    unfold S
    rw [Finset.card_sdiff
      (seg_bounded (d := 3) (n := 3) (by rw [Nat.multichoose_eq];exact h.high.le)),
      seg_card 3 _ (by omega),← Fintype.card_coe,box_count]
    rfl
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = 10-coeff H 3 by
    rw [Fintype.card_coe,hc])).symm
  refine ⟨fun i ↦ (e i).val,⟨fun _ _ he ↦ e.injective (Subtype.ext he),?_,
    fun i ↦ (Finset.mem_sdiff.mp (e i).property).1,?_⟩⟩
  · have hh : pure 2 3 ∈ S := Finset.mem_sdiff.mpr ⟨axis_box _ (by decide),
      missing (by decide : 0 < 3) (by decide : 0 < 3) h.high⟩
    exact ⟨e.symm ⟨_,hh⟩,by simp⟩
  intro l
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp (e l).property
  have hx : 2 ∈ (e l).val := by
    by_contra hz
    apply hn
    apply seg_mono 3 (show monomialCount 2 3 ≤ coeff H 3 from h.low)
    rw [seg_full (by decide),mem_box]
    exact ⟨(mem_box.mp ha).1,fun i hi ↦ by
      have := (mem_box.mp ha).2 _ hi
      have : i ≠ 2 := by rintro rfl;exact hz hi
      omega⟩
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hx
  rw [hv] at ha hn ⊢
  have hh := mem_box.mp ha
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp
    (show v.card = 2 by simpa using hh.1)
  refine ⟨i,j,hh.2 _ (by simp),hh.2 _ (by simp),rfl,?_,.inr ⟨hb,hq⟩⟩
  intro y hy
  rw [data,initial (len h) (by decide : 3 ≤ 4)] at hy
  exact lex_miss hy hn

theorem growth (h : Shape H) (hg : coeff H 3 < coeff H 4)
    (hh : 9 ≤ coeff H 4 → coeff H 5 = 4 → ModalityAtLeast H 2) :
    ModalityAtLeast H 2 := by
  have hq := h.tail
  have hb := h.low
  by_cases hr : coeff H 5 ≤ 3
  · by_cases hu : coeff H 3 ≤ 7
    · obtain ⟨w,hw⟩ := pack (t := 0) (by decide) h.quart
      apply lower h (three h hu) hw
      unfold cost;omega
    obtain ⟨w,hw⟩ := pack (t := 4) le_rfl (H := H) (by omega)
    apply lower h (one h) hw
    unfold cost;omega
  have he : coeff H 5 = 4 := by omega
  by_cases hc : 9 ≤ coeff H 4
  · exact hh hc he
  by_cases hu : coeff H 3 = 7
  · obtain ⟨w,hw⟩ := pack (t := 3) (by decide) (H := H) (by omega)
    apply lower h (three h hu.le) hw
    rw [he];decide
  obtain ⟨a,ha⟩ := all h (by omega) he
  obtain ⟨w,hw⟩ := pack (t := coeff H 3 - 4) (by omega) (H := H) (by omega)
  apply lower h ha hw
  rw [he]
  simp only [cost,Nat.reduceSub,mul_one]
  omega
end HilbertModality.Rows.QuarticTail
