import HilbertModality.QuarticCube
import HilbertModality.PlaneMarkBounds

/-! The mixed cubic invariant at four marked points and the quartic lower bound. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

theorem mixed_pull {A : Subst (embDim H)} {w : Fin t → W} (h : Shape H)
    (hw : Pack H w) (hc : Motion.Closed A 2) {c : ℂ}
    (hs : ∀ j, j < 2 → act A (axis j) = c • axis j) (i j : Fin t) :
    pull A (w i) (delta (w j)) = A 2 ⟨2,h.n⟩ * c^3 * (if i = j then 1 else 0) := by
  obtain ⟨a,ha,h1⟩ := hw.leading i
  obtain ⟨b,hb,h2⟩ := hw.leading j
  have hh : (fun z ↦ delta (w j) (2 ::ₘ z)) = delta b := by
    funext z
    simp [h2,delta]
  have he : a = b ↔ i = j := by
    rw [← hw.inj.eq_iff,h1,h2]
    simp
  rw [h1,only_z h.n hc le_rfl (in_four h (mixed h hw j)),hh,
    scalar_pull ((by decide : 2 ≤ 3).trans h.n) hs (mem_box.mp ha).2 (box_mem (delta_mem hb)).2,
    (mem_box.mp ha).1]
  simp [delta,he,mul_assoc]

def record (x : Vec t) (i : Fin t) := x i • point (axis 2) 3

theorem record_slots (H : HF) (x : Vec t) : Slots H 0 (record x) :=
  ⟨fun _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,
   fun _ ↦ (InBox.point (axis_active (by decide : 2 < 3))).smul _,fun _ _ ↦ rfl⟩

theorem record_apply (x : Vec t) (i) :
    record x i (pure 2 3) = x i := by simp [record,point_axis,delta]

section
variable {w : Fin t → W} {f' : Fin 5 → Row} {g' : Fin t → Row} {A : Subst (embDim H)}
variable {B : Model H (sys H w f g)} {C : Model H (sys H w f' g')} {u : Arrow B C}
variable (h : Shape H) (hw : Pack H w) (hs : Slots H f g) (ht : Slots H f' g')
variable (hu : u.Has A)
include h hw hs ht hu

theorem nonzero_column :
    ∃ i, 2 ≤ i ∧ A i ⟨2,h.n⟩ ≠ 0 := by
  obtain ⟨F,hF⟩ := u.inv.matrix ((bend h hw ht).letters (first h) C)
    ((bend h hw hs).letters (first h) B)
  have hl := ((bend h hw ht).same (by decide : 0 < 1) (by decide)).trans (first h)
  have he := congrFun (Arrow.reverse_act hu hF hl
    (axis_active (show 2 < embDim H from h.n))) 2
  have hg := closed h hw ht hs hF
  by_contra! hz
  have hh (j : Fin (embDim H)) : sub F 2 j * act A (axis 2) j.val = 0 := by
    by_cases hj : j.val < 2
    · rw [hg _ le_rfl _ hj,zero_mul]
    exact mul_eq_zero_of_right _ ((act_axis A ⟨2,h.n⟩ _).trans (hz _ (by omega)))
  rw [act,Finset.sum_eq_zero (fun j _ ↦ hh j),axis,if_pos rfl] at he
  exact zero_ne_one he

end

def vector (x : Vec 2) : Vec 4 := ![1,x 0,x 1,0]

theorem distinct {w : Fin 4 → W} {A : Subst (embDim H)} {x y : Vec 2}
    {B : Model H (sys H w 0 (record (vector x)))}
    {C : Model H (sys H w 0 (record (vector y)))} {u : Arrow B C}
    (h : Shape H) (hw : Pack H w) (hu : u.Has A)
    (hl : ∀ i : Fin 4, ∃ c : ℂ, c ≠ 0 ∧ act A (p i) = c • p i) : x = y := by
  have hs := record_slots H (vector x)
  have ht := record_slots H (vector y)
  obtain ⟨i,hi,hn⟩ := nonzero_column h hw hs ht hu
  obtain ⟨c,_,hc⟩ := Gap.rigid (A := A) (fun l ↦ hl l.castSucc)
  have hh := closed h hw hs ht hu
  let d := point (axis 2) 3 (pure i 3)
  have he (k : Fin 4) : (A 2 ⟨2,h.n⟩ * c^3 * d) * vector x k =
      A i ⟨2,h.n⟩ ^ 3 * vector y k := by
    have hz := cube_relation h hw hs ht hu hi k
    rw [record_apply,Fintype.sum_sum_type] at hz
    have h0 (a : Bin) : edit 0 (record (vector x)) (.inl a) = 0 := by simp [edit]
    simp only [h0,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] at hz
    simp only [edit,word,Sum.elim_inr,mixed_pull h hw hh hc,record,Pi.smul_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hz
    rw [← hz]
    unfold d
    ring
  have h0 : A 2 ⟨2,h.n⟩ * c^3 * d = A i ⟨2,h.n⟩ ^ 3 := by simpa [vector] using he 0
  have hy (k : Fin 4) : vector x k = vector y k := by
    have hx := he k
    rw [h0] at hx
    exact mul_left_cancel₀ (pow_ne_zero _ hn) hx
  funext j
  fin_cases j
  · exact hy 1
  exact hy 2

theorem record_poly (i : Fin 4) (a : W) :
    PolyOn id (fun x ↦ record (vector x) i a) := by
  have hp : PolyOn id (fun x ↦ vector x i) := by
    fin_cases i
    · exact .const _ _
    · exact PolyOn.coord id 0
    · exact PolyOn.coord id 1
    exact .const _ _
  exact hp.mul (PolyOn.const _ _)

theorem last (h : Shape H) (hm : 9 ≤ coeff H 4) (hq : coeff H 5 = 4) :
    ModalityAtLeast H 2 := by
  obtain ⟨w,hw⟩ := pack (t := 4) le_rfl hm
  let P : Set (Vec 2) := Set.univ
  have f := family h hw (P := P) constructible_univ
    (fun x _ ↦ record_slots H (vector x)) (fun _ _ ↦ .const _ _) record_poly
  let E := fun (_ : P) (i : Fin 4) ↦ p i.val
  have ha (j) := (Line.active 0 j).mono ((by decide : 2 ≤ 3).trans h.n)
  have he (x) : sys H w 0 (record (vector x)) 5 = points p 5 4 := by
    rw [five h hw (record_slots _ _),hq]
  refine labeled_rank f.locus f.valid f.poly ?_ f.low f.letters E (fun _ i ↦ ha i) E ?_
    (fun _ _ _ _ _ _ hA hz ↦ Subtype.ext (distinct h hw hA hz))
  · rw [show P = Set.univ from rfl,Extra.univ_dim,Fintype.card_fin]
  intro s t B C u A hA i
  have hd := Line.distinct 0 4
  apply Arrow.match_point hA (f.valid _ s.property) (f.low t) (f.letters s B)
    (f.letters t C) (he s) (hd.full (by decide)) hd.nonzero (ha _) (Line.nonzero _ _)
  rw [he]
  exact ⟨i,rfl⟩

theorem lower_bound (h : Shape H) : ModalityAtLeast H 2 := by
  rcases le_or_gt (coeff H 4) (coeff H 3) with hl|hl
  · exact PlaneMarks.lower ⟨h.adm,h.n,h.quad,h.quart,hl,Nat.le_of_lt_succ h.high,h.tail⟩
  exact growth h hl (last h)
end HilbertModality.Rows.QuarticTail
