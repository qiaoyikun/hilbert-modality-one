import HilbertModality.RowBendBounds

/-! A moving point and a correction for long binary tails with three or four points. -/
noncomputable section
namespace HilbertModality.Rows.Gap.Pencil
open Module Fibers TopLayer Lex
variable {H : HF} {r n d : ℕ} {q : ℕ}

def domain := {x : Vec 2 | x 0 ≠ 0 ∧ x 0 ≠ 1}

theorem dim : ConstructibleSet domain ∧ natDim 2 ≤ affineDim domain := by
  have h : AlgebraicSet domainᶜ := by
    convert ((algebraic_equation (PolyOn.coord (id : Vec 2 → Vec 2) 0)
      (PolyOn.const id 0)).union (algebraic_equation (PolyOn.coord id 0)
        (PolyOn.const id 1))) using 1
    ext x
    simp [domain];tauto
  refine ⟨by simpa using h.constructible.compl,?_⟩
  have hn : domain.Nonempty := ⟨fun _ ↦ 2,by norm_num [domain]⟩
  rw [Quad.dim_of_algebraic_compl h hn,Fintype.card_fin]

def slope (q : ℕ) (x : Vec 2) : ℂ := if q = 4 then x 0 else 2
def pts (q : ℕ) (x : Vec 2) := LineVar.pt ![slope q x]
def vector (q : ℕ) (x : Vec 2) : Vec 4 :=
  if q = 4 then ![x 0,x 0*x 1-x 0-1,1-x 1-x 0*x 1,x 1]
  else ![1,x 0,x 1,-(1+x 0+x 1)]

theorem good {x : Vec 2} (hx : x ∈ domain) (hq : q ≤ 4) :
    Distinct (fun i : Fin q ↦ pts q x i.val) := by
  have h0 : slope q x ≠ 0 := by unfold slope;split;exact hx.1;norm_num
  have h1 : slope q x ≠ 1 := by unfold slope;split;exact hx.2;norm_num
  refine ⟨fun _ ↦ LineVar.nz _ _,?_⟩
  intro i j hij
  refine ⟨0,1,?_⟩
  have hne : i.val ≠ j.val := fun e ↦ hij (Fin.ext e)
  have hi := i.isLt.trans_le hq
  have hj := j.isLt.trans_le hq
  generalize i.val = a, j.val = b at hne hi hj ⊢
  interval_cases a <;> interval_cases b <;>
    norm_num [pts,LineVar.pt,LineVar.posn,axis,h0,h1,Ne.symm h0,Ne.symm h1] at *

def mon (r : ℕ) (i : Fin 4) := binaryWord r (i.val+1)

theorem inside (hr : 5 ≤ r) (i : Fin 4) : mon r i ∈ box 2 r :=
  mem_box.mpr ⟨binary_card (by omega),binary_fits _ _⟩

theorem inj (r) : Function.Injective (mon r) := by
  intro i j he
  have hh := congrArg (Multiset.count 1) he
  rw [mon,mon,binary_count,binary_count] at hh
  exact Fin.ext (by omega)

theorem vanish (x : Vec 2) (hr : 5 ≤ r) (hq : q = 3 ∨ q = 4) (i) (hi : i < q) :
    ∑ j, vector q x j * ev (pts q x i) (mon r j) = 0 := by
  have h₁ : r-1 ≠ 0 := by omega
  have h₂ : r-2 ≠ 0 := by omega
  have h₃ : r-3 ≠ 0 := by omega
  have h₄ : r-4 ≠ 0 := by omega
  rcases hq with rfl|rfl <;> interval_cases i <;>
    norm_num [vector,mon,Fin.sum_univ_succ,binary_ev,pts,LineVar.pt,LineVar.posn,
      slope,axis,h₁,h₂,h₃,h₄] <;> ring

theorem vec_poly (q) (j : Fin 4) : PolyOn id (fun x ↦ vector q x j) := by
  by_cases h : q = 4 <;> fin_cases j <;>
    simp [vector,h] <;> (try simp only [neg_eq_zero_sub]) <;>
    repeat' first
      | exact PolyOn.const id _
      | exact PolyOn.coord id _
      | apply PolyOn.sub
      | apply PolyOn.add
      | apply PolyOn.mul

theorem pt_poly (q i j) : PolyOn id (fun x ↦ pts q x i j) := by
  obtain ⟨p,hp⟩ := LineVar.poly 1 i j
  have hh (k : Fin 1) : PolyOn id (fun x ↦ ![slope q x] k) := by
    fin_cases k
    change PolyOn id (fun x ↦ slope q x)
    by_cases h : q = 4
    · simp only [slope,if_pos h]
      exact PolyOn.coord id _
    simp only [slope,if_neg h]
    exact .const _ _
  exact (PolyOn.eval (y := fun x ↦ ![slope q x]) hh p).congr fun x ↦ (hp _).symm

theorem rigid_label {s t : Vec 2} {A : Subst n} (hq : q = 3 ∨ q = 4)
    (he : ∀ i : Fin q, ∃ c : ℂ, c ≠ 0 ∧ act A (pts q t i.val) = c • pts q s i.val) :
    slope q s = slope q t ∧ ∃ b : ℂ, ∀ i < 2, act A (axis i) = b • axis i := by
  constructor
  · rcases hq with rfl|rfl
    · rfl
    have hh := LineVar.rigid (s := ![slope 4 s]) (t := ![slope 4 t]) (by decide) he
    exact congrFun hh 0
  obtain ⟨b,_,hb⟩ := Gap.rigid (A := A) (by
    intro i
    have hh := he (Fin.castLE (show 3 ≤ q by omega) i)
    change ∃ c : ℂ, c ≠ 0 ∧ act A (pts q t i.val) = c • pts q s i.val at hh
    fin_cases i <;> norm_num [Line.pt,Line.t,pts,LineVar.pt,LineVar.posn] at hh ⊢ <;> exact hh)
  exact ⟨_,hb⟩

theorem read {s t : Vec 2} {a : ℂ} (hq : q = 3 ∨ q = 4)
    (hs : s ∈ domain) (he : slope q s = slope q t)
    (h : ∀ j, vector q t j = a*vector q s j) : s = t := by
  have ha : a = 1 := by
    have h0 := h 0
    rcases hq with rfl|rfl
    · simpa [vector] using h0.symm
    simp only [slope,if_true] at he
    simp [vector,← he] at h0
    exact (mul_right_cancel₀ hs.1 (h0.symm.trans (one_mul _).symm))
  funext i
  rcases hq with rfl|rfl
  · fin_cases i
    · simpa [vector,ha] using (h 1).symm
    simpa [vector,ha] using (h 2).symm
  fin_cases i
  · exact he
  simpa [vector,ha] using (h 3).symm

theorem compare {R T : System} {s t : Vec 2} (hq : q = 3 ∨ q = 4) (hr : 5 ≤ r)
    (h : s ∈ domain) (sh : Shape H R d r 2 (last H))
    (hs : Bend H R d r (mon r) (factors d (last H) (vector q s)))
    (ht : Bend H T d r (mon r) (factors d (last H) (vector q t)))
    {B : Model H (data R d (last H) (mon r) (vector q s))}
    {C : Model H (data T d (last H) (mon r) (vector q t))}
    {u : Arrow B C} {A : Subst (embDim H)} (hu : u.Has A)
    (hh : slope q s = slope q t → R = T)
    (he : ∀ i : Fin q, ∃ c : ℂ, c ≠ 0 ∧ act A (pts q t i.val) = c • pts q s i.val) :
    s = t := by
  obtain ⟨hf,b,hb⟩ := rigid_label hq he
  obtain rfl := hh hf
  obtain ⟨c,hc⟩ := project_pair sh hs ht hu
  refine read (a := c * b^r) hq h hf ?_
  intro j
  have hd := delta_mem (inside hr j)
  have hp := (box_mem hd).2
  have hv (i) : pull A (mon r i) (delta (mon r j)) = b^r * delta (mon r j) (mon r i) :=
    (scalar_pull sh.upper hb (mem_box.mp (inside hr i)).2 hp).trans
      (by rw [(mem_box.mp (inside hr i)).1])
  simpa [hv,delta,(inj r).eq_iff,mul_assoc,mul_comm,mul_left_comm] using hc _ (sh.room hd) hp

set_option maxHeartbeats 600000 in
theorem two (h : Setup H d r 2) (hr : 5 ≤ r)
    (hq : coeff H (r+1) = 3 ∨ coeff H (r+1) = 4) : ModalityAtLeast H 2 := by
  let q := coeff H (r+1)
  let R := fun s : Vec 2 ↦ extend H (lex H) r (pts q s)
  have distinct (s) (hs : s ∈ domain) : ![slope q s] ∈ LineVar.good 1 q :=
    good hs (by unfold q;omega : q ≤ 4)
  have sh (s) (hs : s ∈ domain) : Shape H (R s) d r 2 (last H) :=
    shape h (fun _ _ ↦ LineVar.active _ _) (fun k j hk hj ↦
      ⟨_,rfl,(LineVar.apart (distinct s hs) hj).full
        (by rw [Fintype.card_fin];omega)⟩)
  have hb (s) (hs : s ∈ domain) : Bend H (R s) d r (mon r) (factors d (last H) (vector q s)) :=
    bend h (sh s hs) (inside hr) (vanish s hr hq)
  let S := fun s ↦ data (R s) d (last H) (mon r) (vector q s)
  have hv (s) (hs : s ∈ domain) : Valid H (S s) := (hb s hs).valid
  have hv' : Vary H domain S := vary_data
    (vary_join h.len (fun s hs ↦ (sh s hs).valid) (pt_poly q)) _ _ _ (vec_poly q)
  have hl (s : domain) : S s 1 = plain (box (embDim H) 1) :=
    ((hb s s.property).same (by decide) (by omega)).trans (sh s s.property).low
  have hu (s : domain) (B : Model H (S s)) :=
    (hb s s.property).letters (sh s s.property).low B
  have hf (s : domain) : S s (r+1) = points (pts q s) (r+1) q :=
    ((hb s s.property).same (by omega) (by omega)).trans (after h _)
  let f := fun (s : domain) (i : Fin q) ↦ pts q s i.val
  have ha (s i) : Active (embDim H) (f s i) := (LineVar.active _ _).mono h.upper
  refine labeled_rank dim.1 hv hv' dim.2 hl hu f ha f ?_ ?_
  · intro s t B C u A hA i
    have hp := good s.property (by unfold q;omega : q ≤ 4)
    apply Arrow.match_point hA (hv s s.property) (hl t) (hu _ B) (hu _ C) (hf s)
      (hp.full (by rw [Fintype.card_fin];exact h.cap)) hp.nonzero (ha t i) (LineVar.nz _ _)
    rw [hf]
    exact ⟨i,rfl⟩
  intro s t B C u A hA hpt
  refine Subtype.ext (compare hq hr s.property (sh s s.property)
    (hb s s.property) (hb t t.property) hA ?_ hpt)
  intro e
  simp only [R,pts,q,e]
end HilbertModality.Rows.Gap.Pencil
