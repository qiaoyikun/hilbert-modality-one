import HilbertModality.QuarticBlocks

/-! The four point constraints eliminate the quadratic change in the missing mixed relations. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

def quad (D : ℕ → Motion.Quadratic 3) (i : ℕ) :=
  ∑ z : Box 3 2, D 2 z * ev (p i) z.val

theorem four_values (D : ℕ → Motion.Quadratic 3) :
    quad D 4 = 2 * quad D 3 - quad D 2 + 2 * quad D 0 := by
  have hv (z : Box 3 2) : ev (p 4) z.val =
      2 * ev (p 3) z.val - ev (p 2) z.val + 2 * ev (p 0) z.val := by
    obtain ⟨i,j,h⟩ := Multiset.card_eq_two.mp (mem_box.mp z.property).1
    rw [h]
    norm_num [ev,p,Line.pt,Line.t]
    ring
  unfold quad
  simp_rw [hv]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section
variable {w : Fin t → W} {f' : Fin 5 → Row} {g' : Fin t → Row} {A : Subst (embDim H)}
variable {B : Model H (sys H w f g)} {C : Model H (sys H w f' g')} {u : Arrow B C}
variable (h : Shape H) (hw : Pack H w) (hs : Slots H f g) (ht : Slots H f' g')
variable (hu : u.Has A)
include h hw hs ht hu

variable {D : ℕ → Motion.Quadratic 3} (hf : Motion.Fix A 3) (hD : Motion.expansion u A D)
include hf hD

theorem binary_read {i j} (hi : i < 3) (hj : j < 3)
    (hx : ∀ v ∈ data H 3, v (2 ::ₘ i ::ₘ {j}) = 0) (l : Fin 5) :
    f l (2 ::ₘ i ::ₘ {j}) = f' l (2 ::ₘ i ::ₘ {j}) + p l i * p l j * quad D l := by
  have he := (bend h hw hs).triple_span (bend h hw ht) hu hf h.n hD
    (bin h l) (fun _ hv ↦ in_four h hv)
    (fun z ↦ (mem_box.mp (hw.boxes z)).2) (fun z ↦ (in_cell ht.left ht.right z).bound)
    (by decide : 2 < 3) hi hj hx
  have hz (i) (z : Box 3 2) : BinRow l (2 ::ₘ i ::ₘ z.val) = 0 :=
    (Line.active 0 l).bound 4 _ (fun hh ↦ lt_irrefl 2 (hh _ (Multiset.mem_cons_self _ _)))
  rw [read_binary hw.fail,read_binary hw.fail] at he
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero] at he
  rw [he,quad,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have ht := (mem_box.mp z.property).1
  rw [BinRow,point_at _ (by simp [ht]),ev_cons,ev_cons]
  ring

theorem mixed_read (l : Fin t) : g l (pure 2 3) = g' l (pure 2 3) := by
  have he := (bend h hw hs).triple_change (bend h hw ht) hu hf h.n hD
    (mixed h hw l) (in_four h (mixed h hw l))
    (fun z ↦ (mem_box.mp (hw.boxes z)).2) (fun z ↦ (in_cell ht.left ht.right z).bound)
    (by decide : 2 < 3) (by decide : 2 < 3) (by decide : 2 < 3) (zero h le_rfl)
  have hz (z : Box 3 2) : delta (w l) (2 ::ₘ 2 ::ₘ z.val) = 0 := by
    obtain ⟨a,ha,he⟩ := hw.leading l
    rw [he,delta,if_neg]
    intro hz
    have hm : 2 ∈ a := (Multiset.cons_inj_right _).mp hz ▸ Multiset.mem_cons_self _ _
    exact lt_irrefl 2 ((mem_box.mp ha).2 2 hm)
  rw [read_mixed hw.fail hw.inj,read_mixed hw.fail hw.inj] at he
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero] at he
  exact he

end

theorem split (u : ℕ) (hu : u ≤ 3) :
    seg 3 (4+u) = box 2 3 ∪ (seg 2 u).image (fun a ↦ 2 ::ₘ a) := by
  have hb : base 2 (4+u) = 2 := base_eq
    (by rw [Nat.multichoose_eq];exact Nat.le_add_right 4 u)
    (by rw [Nat.multichoose_eq];change 4+u < 10;omega)
  have hr : rem 2 (4+u) = u := by rw [rem,hb,Nat.multichoose_eq];change 4+u-4=u;omega
  rw [seg,hb,hr]

theorem double (h : Shape H) (hb : coeff H 3 ≤ 7) (i)
    (v) (hv : v ∈ data H 3) : v (2 ::ₘ 2 ::ₘ {i}) = 0 := by
  rw [data,initial (len h) (by decide : 3 ≤ 4)] at hv
  apply lex_miss hv
  intro hz
  have hh := seg_mono 3 hb hz
  rw [show 7 = 4+3 from rfl,split 3 le_rfl,
    show 3 = monomialCount 2 2 from rfl,seg_full (by decide)] at hh
  rcases Finset.mem_union.mp hh with h'|h'
  · exact lt_irrefl 2 ((mem_box.mp h').2 2 (by simp))
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h'
  rw [(Multiset.cons_inj_right _).mp he] at ha
  exact lt_irrefl 2 ((mem_box.mp ha).2 2 (by simp))

theorem last_mixed (h : Shape H) (hb : coeff H 3 ≤ 6)
    (v) (hv : v ∈ data H 3) : v (2 ::ₘ 1 ::ₘ {1}) = 0 := by
  rw [data,initial (len h) (by decide : 3 ≤ 4)] at hv
  apply lex_miss hv
  intro hz
  have hh := seg_mono 3 hb hz
  rw [show 6 = 4+2 from rfl,split 2 (by decide)] at hh
  rcases Finset.mem_union.mp hh with h'|h'
  · exact lt_irrefl 2 ((mem_box.mp h').2 2 (by simp))
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h'
  rw [(Multiset.cons_inj_right _).mp he] at ha
  exact missing (H := [1,2,2]) (by decide : 0 < 2) (by decide : 0 < 2) (by decide) ha

variable {w : Fin t → W} {f' : Fin 5 → Row} {g' : Fin t → Row} {A : Subst (embDim H)}
variable {B : Model H (sys H w f g)} {C : Model H (sys H w f' g')} {u : Arrow B C}
variable (h : Shape H) (hw : Pack H w) (hs : Slots H f g) (ht : Slots H f' g')
variable (hu : u.Has A)
include h hw hs ht hu

variable {D : ℕ → Motion.Quadratic 3} (hf : Motion.Fix A 3) (hD : Motion.expansion u A D)
include hf hD

theorem no_quad (hb : coeff H 3 ≤ 6) (hq : coeff H 5 = 4) : quad D 4 = 0 := by
  have hz (l : Fin 5) (hl : l.val < 4) : p l 1 * p l 1 * quad D l = 0 := by
    have he := binary_read h hw hs ht hu hf hD (by decide) (by decide) (last_mixed h hb) l
    rw [hs.vanish _ (by rw [hq];exact hl),ht.vanish _ (by rw [hq];exact hl),
      Pi.zero_apply,zero_add] at he
    exact he.symm
  have h0 : quad D 0 = 0 := by simpa [p,Line.pt,axis] using hz 0 (by decide)
  have h2 : quad D 2 = 0 := by simpa [p,Line.pt,Line.t,axis] using hz 2 (by decide)
  have h3 : quad D 3 = 0 := by
    exact (mul_eq_zero.mp (hz 3 (by decide))).resolve_left (by norm_num [p,Line.pt,Line.t,axis])
  rw [four_values,h3,h2,h0];ring

theorem recover {i j} (hi : i < 3) (hj : j < 3)
    (hx : ∀ v ∈ data H 3, v (2 ::ₘ i ::ₘ {j}) = 0)
    (he : i = 2 ∨ (coeff H 3 ≤ 6 ∧ coeff H 5 = 4)) (l : Fin 5) :
    f l (2 ::ₘ i ::ₘ {j}) = f' l (2 ::ₘ i ::ₘ {j}) := by
  rcases he with rfl|⟨hb,hq⟩
  · rw [binary_read h hw hs ht hu hf hD hi hj hx,
      show p l 2 = 0 from Line.active 0 l 2 le_rfl,
      zero_mul,zero_mul,add_zero]
  by_cases hl : l.val < 4
  · rw [hs.vanish _ (by rw [hq];exact hl),ht.vanish _ (by rw [hq];exact hl)]
  have h4 : l.val = 4 := by omega
  rw [binary_read h hw hs ht hu hf hD hi hj hx,h4,no_quad h hw hs ht hu hf hD hb hq,
    mul_zero,add_zero]
end HilbertModality.Rows.QuarticTail
