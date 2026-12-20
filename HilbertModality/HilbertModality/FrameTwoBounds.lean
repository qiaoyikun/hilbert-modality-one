import HilbertModality.TerminalRays
import HilbertModality.ConicParameters
import HilbertModality.BinaryQuarticBounds

/-! A drop after a plateau of fours via endpoint changes at the fixed projective frame. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.FourPoints
open Module Fibers TopLayer Infinitesimal
variable {H : HF} {r k n d : ℕ} {R : System} {f : Row} {i j : ℕ} {D : ℂ →+ ℂ}
variable {p : ℕ → Point} {b : ℕ} {A : Change} {a : Vec 2}

def Scalar (A : Change) :=
  ∀ i, i < 3 → ∀ j, j < 3 → lin A i j = if i = j then lin A 0 0 else 0

theorem mixed (hv : Valid H R) (h : Moves R A D)
    (hr : R 2 = points (Frame.pt 3) 2 4)
    {p : Point} (hp : point p 2 ∈ R 2) :
    rate A D (point p 2) (mon 1 1 0) = rate A D (point p 2) (mon 0 1 1) ∧
    rate A D (point p 2) (mon 1 0 1) = rate A D (point p 2) (mon 0 1 1) := by
  obtain ⟨u,hu,he⟩ := h.atLevel hv (by decide : 0 < 2) hp
  rw [hull,hr] at hu
  have m (i j k : ℕ) (hi : i+j+k = 2) (hf : i ≤ 1) (hg : j ≤ 1) (hh : k ≤ 1) :
      Frame.Mixed 3 (mon i j k) := by
    refine ⟨Curve.fit _ _ _,fun l ↦ ?_⟩
    rcases l with _|_|_|l <;> simp [mon,ev_add,axis] <;> omega
  rw [he _ (by simp),he _ (by simp),he _ (by simp)]
  exact ⟨Frame.common (m 1 1 0 rfl le_rfl le_rfl (by decide)) (m 0 1 1 rfl (by decide)
    le_rfl le_rfl) (by simp) (by simp) hu,Frame.common (m 1 0 1 rfl le_rfl (by decide)
    le_rfl) (m 0 1 1 rfl (by decide) le_rfl le_rfl) (by simp) (by simp) hu⟩

theorem scalar (hv : Valid H R) (h : Moves R A D)
    (hr : R 2 = points (Frame.pt 3) 2 4) : Scalar A := by
  have he (t : Fin 4) := mixed hv h hr
    (show point (Frame.pt 3 t) 2 ∈ R 2 by rw [hr];exact ⟨t,rfl⟩)
  have hi (t : Fin 4) := Frame.active 3 t.val
  have ht (t : Fin 4) {i j k : ℕ} (hd : i+j+k = 2) :=
    top A D (point_support (Frame.pt 3 t.val) 2) ((hi t).bound 2) hd
  have hh (t : Fin 4) := he t
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  simp (disch := decide) only [ht,orbit] at h0 h1 h2 h3
  norm_num [point,atDeg,mon,ev,Frame.pt,axis,Frame.one]
    at h0 h1 h2 h3
  simp [h0,h1,h2] at h3
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp [h0,h1,h2]
  · exact h3.2.symm
  linear_combination -h3.1

theorem Scalar.acts (hs : Scalar A) {w : W} (hw : w.card = d) (hf : fits 3 w)
    (hp : Supported d f) (hb : Bounded 3 f) :
    insertions A w f = d * lin A 0 0 * f w := by
  induction w using Multiset.induction_on generalizing d f with
  | empty => subst d;simp [empty]
  | cons i w ih =>
    rw [Multiset.card_cons] at hw
    subst d
    have hi := hf i (by simp)
    have hw' : fits 3 w := fun j hj ↦ hf j (by simp [hj])
    have he : insertions A w (shift i f) = w.card * lin A 0 0 * f (i ::ₘ w) := by
      rw [ih rfl hw' (hp.shifted i) (hb.shifted i)]
      by_cases hz : w = 0 <;> simp [shift_eval,hz]
    rw [cons,he,simple A hp hb i w rfl,hs i hi _ (by decide),hs i hi 1 (by decide),
      hs i hi 2 (by decide)]
    interval_cases i <;> norm_num [add_comm w,Multiset.singleton_add] <;> ring

theorem Scalar.diagonal (hs : Scalar A) (D : ℂ →+ ℂ) {w : W}
    (hw : w.card = d) (hf : fits 3 w) (hp : Supported d f) (hb : Bounded 3 f) :
    rate A D f w = D (f w) - d * lin A 0 0 * f w := by
  rw [rate,hs.acts hw hf hp hb]

theorem fit_pure (hi : i < 3) (k) : fits 3 (pure i k) := by
  intro l hl;exact (Multiset.mem_replicate.mp hl).2.symm ▸ hi

theorem on_others (A : Change) (D : ℂ →+ ℂ) (hi : i ≠ j) (hk : 2 ≤ k) (d : ℕ) :
    rate A D (point (axis i) d) (pure j k) = 0 := by
  have hx : ev (axis i) (pure j (k-1)) = 0 := by simp [axis,hi.symm,show k-1 ≠ 0 by omega]
  have he : part (pure j (k-1)) (point (axis i) d) = 0 := by
    funext a;simp [part,point,atDeg,ev_add,hx]
  have ht := along A j k 0 (point (axis i) d)
  simp only [add_zero,empty,he,map_zero,mul_zero] at ht
  rw [rate,ht]
  simp [point,atDeg,axis,hi.symm,show k ≠ 0 by omega]

def entryM (a : Vec 2) (i : ℕ) : ℂ :=
  if i = 0 then 1 else if i = 1 then a 0 else a 1

def coefficient (b : ℕ) (a : Vec 2) (i : ℕ) (j : Fin 2) : ℂ :=
  if i = 0 ∧ b ≤ j.val+1 then a j else 0

def blend (k : ℕ) :=
  point (Frame.one 3) k - point (axis 0) k - point (axis 1) k - point (axis 2) k

def change (r b : ℕ) (a : Vec 2) (i : ℕ) :=
  entryM a i • blend (r+1) + coefficient b a i 0 • point (axis 1) (r+1) +
    coefficient b a i 1 • point (axis 2) (r+1)

theorem supported (r b : ℕ) (a : Vec 2) (i : ℕ) : Supported (r+1) (change r b a i) := by
  intro w hw
  simp [change,blend,fun p : Point ↦ point_support p (r+1) w hw]

theorem bounded (r b : ℕ) (a : Vec 2) (i : ℕ) : Bounded 3 (change r b a i) := by
  intro w hw
  have he : point (Frame.one 3) (r+1) w = 0 := (Frame.oneActive 3).bound _ w hw
  have hx (j) (hj : j < 3) : point (axis j) (r+1) w = 0 := (axis_active hj).bound _ w hw
  simp [change,blend,he,hx _ (by decide : 0 < 3),hx 1 (by decide),hx 2 (by decide)]

def triple (r : ℕ) := mon (r-1) 1 1

theorem triple_blind (A : Change) (D : ℂ →+ ℂ) (hr : 2 ≤ r) (j k : ℕ) :
    rate A D (point (axis j) k) (triple r) = 0 := by
  apply blind _ _ (by omega)
  all_goals
    intro h
    rcases j with _|_|_|j <;> simp only [mon,ev_add,ev_pure] <;> simp [axis] <;> omega

theorem ev_triple (r j : ℕ) : ev (axis j) (triple r) = 0 := by
  rcases j with _|_|_|j <;> simp only [triple,mon,ev_add,ev_pure] <;> simp [axis]

theorem mixed_change (hr : 2 ≤ r) (b : ℕ) (a : Vec 2) (i : ℕ) :
    change r b a i (triple r) = entryM a i := by
  have hk : (triple r).card = r+1 := by simp [triple];omega
  have he := Frame.ev_one (show fits 3 (triple r) from Curve.fit _ _ _)
  simp only [change,blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,point_at _ hk,
    ev_triple,he,smul_eq_mul,mul_one,mul_zero,add_zero,sub_zero]

theorem pure_change (a : Vec 2) (r b i : ℕ) (hj : j < 3) :
    change r b a i (pure j (r+1)) =
      if i = 0 ∧ b ≤ j ∧ 0 < j then entryM a j else 0 := by
  simp only [change,blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,point_at _ (pure_card _ _),
    ev_pure,smul_eq_mul]
  interval_cases j <;> simp [Frame.one,axis,coefficient,entryM]

section
variable (h : Frame.Setup H R 3 r b)

theorem avoid (_hr : 2 ≤ r) (hb : b ≤ 3) (a : Vec 2) (i : ℕ)
    (hj : j < b) (hk : r < k) : change r b a i (pure j k) = 0 := by
  by_cases he : k = r+1
  · subst k
    rw [pure_change _ _ _ _ (by omega),if_neg (by omega)]
  exact supported _ _ _ _ _ (by rw [pure_card];exact he)

include h
theorem branch (a : Vec 2) : Branch H R r b axis (change r b a) := by
  have hr := h.deg
  have hb := h.size
  have hw (i) (hi : i < 3) := incl (by omega : 0 < r) le_rfl (Frame.index h hi)
  refine ⟨h.adm,by omega,h.count,h.small,lowerLayers h.base,
    fun i hi ↦ hw i (by omega),?_,?_,?_⟩
  · intro i _ j
    simp only [change,blend,map_add,map_sub,map_smul,point_shift _ (by omega : 0 < r)]
    repeat' first
      | apply Submodule.add_mem
      | apply Submodule.smul_mem
      | apply Submodule.sub_mem
      | exact incl (by omega : 0 < r) le_rfl (Frame.finalPoint h)
      | exact hw _ (by decide)
  · exact fun i _ w he ↦ supported _ _ _ i w he.ne'
  intro k hk _
  have hu := (tail h.adm (Nat.succ_pos r) (h.count.trans_le h.small) hk).trans h.count.le
  apply full_pivots (fun i ↦ pure i.val k) (fun _ ↦ pure_card _ _)
  intro i j
  have hv := avoid hr hb a j.val (i.isLt.trans_le hu) hk
  dsimp only [tip]
  rw [Pi.add_apply,point_at _ (pure_card _ _),ev_pure]
  split <;> simp [hv,axis,hk.ne',show k ≠ 0 by omega,Fin.ext_iff]

theorem varying (P : Set (Vec 2)) :
    Vary H P (fun a ↦ rays H R r axis (change r b a)) := by
  apply Tangent.vary
  · intro k hk he
    obtain ⟨u,hu,-⟩ := h.base.size k hk he
    exact ⟨fun _ ↦ u,fun i w ↦ .const _ _,fun _ _ ↦ hu⟩
  · exact fun _ _ ↦ .const _ _
  intro i w
  simp only [change,entryM,coefficient,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs
  all_goals
    repeat' first
      | apply PolyOn.const
      | apply PolyOn.coord
      | apply PolyOn.add
      | apply PolyOn.mul

end

section
variable (h : Frame.Setup H R 3 r b)

variable (v : Branch H R r b axis (change r b a)) (hD : Leibniz D) (hs : Scalar A)
include v hD hs

theorem read_pure (hr : 2 ≤ r) (hb : b ≤ 3) (hi : i < b) (hj : j < b) :
    rate A D (point (axis i) (height H i) + change r b a i) (pure j (height H j)) =
      if i = j then -((height H i:ℂ)*lin A 0 0) else 0 := by
  have hd := v.level hj
  have he : rate A D (change r b a i) (pure j (height H j)) = 0 := by
    by_cases hv : height H j = r+1
    · rw [hv,hs.diagonal _ (pure_card _ _) (fit_pure (by omega) _) (supported _ _ _ _)
        (bounded _ _ _ _),avoid hr hb a i hj (by omega),map_zero,mul_zero,sub_zero]
    rw [rate,avoid hr hb a i hj hd,map_zero,vanish _ (by
      intro u hu;rw [pure_card] at hu;exact supported _ _ _ _ _ (by omega)),sub_zero]
  rw [rate_add,he,add_zero]
  by_cases hij : i = j
  · subst j
    rw [hs.diagonal _ (pure_card _ _) (fit_pure (by omega) _) (point_support _ _)
      ((axis_active (by omega)).bound _),point_at _ (pure_card _ _),ev_pure]
    simp [axis,hD.one]
  rw [if_neg hij,on_others _ _ hij (by omega)]

variable (hA : Moves (rays H R r axis (change r b a)) A D)
include hA
theorem weight (hr : 2 ≤ r) (hb : b ≤ 3) (hi : i < b) {w : W}
    (hw : w.card = r+1) (hf : fits 3 w) (hv : ∀ j, j < b → ev (axis j) w = 0)
    (hz : rate A D (point (axis i) (height H i)) w = 0) :
    D (change r b a i w) =
      ((r+1:ℂ)-(height H i:ℂ))*lin A 0 0*change r b a i w := by
  obtain ⟨g,hg,he⟩ := hA _ (v.terminal hi)
  have hh := v.detect hg (fun l _ j hj k hk ↦ avoid hr hb a l hj hk) (by omega) hv
  let t : Fin b := ⟨i,hi⟩
  have hu (j : Fin b) : g (pure j.val (height H j.val)) =
      if i = j.val then -((height H i:ℂ)*lin A 0 0) else 0 := by
    have := v.level j.isLt
    rw [← he _ (by rw [pure_card];omega),read_pure v hD hs hr hb hi j.isLt]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)] at hh
  · rw [← he _ (by omega),rate_add,hz,zero_add,hu t,if_pos rfl,
      hs.diagonal _ hw hf (supported _ _ _ _) (bounded _ _ _ _)] at hh
    change _ = _ * change r b a i w at hh
    push_cast at hh
    linear_combination hh
  intro j _ hj
  rw [hu,if_neg (fun e ↦ hj (Fin.ext e.symm)),zero_mul]

end

section
variable (h : Frame.Setup H R 3 r b)

include h

theorem lower (h2 : R 2 = points (Frame.pt 3) 2 4) : ModalityAtLeast H 2 := by
  apply Tangent.lower (Curve.domain_set 0) (fun a _ ↦ (branch h a).valid) (varying h _)
  intro a _ D hD A hA
  have hr := h.deg
  have hb := h.size
  have hp := h.pos
  have v := branch h a
  have hs := scalar v.valid hA (by rw [rays,if_pos hr,h2])
  have w (i) (hi : i < b) :
      D (entryM a i) = ((r+1:ℂ)-(height H i:ℂ))*lin A 0 0*entryM a i := by
    rw [← mixed_change hr]
    exact weight v hD hs hA hr hb hi (by simp [triple];omega) (Curve.fit _ _ _)
      (fun j _ ↦ ev_triple _ j) (triple_blind _ _ hr _ _)
  have hz : ((r+1:ℂ)-(height H 0:ℂ))*lin A 0 0 = 0 := by
    simpa [entryM,hD.one] using (w 0 hp).symm
  have hy (i) (hi : i < b) : ((r+1:ℂ)-(height H i:ℂ))*lin A 0 0 = 0 := by
    rcases mul_eq_zero.mp hz with he|he
    · have ht : r+1 = height H 0 := by exact_mod_cast sub_eq_zero.mp he
      have hu := v.level hi
      have hv := le_height (Nat.zero_lt_of_lt (v.index hi))
      rw [show height H i = r+1 by omega,Nat.cast_add,Nat.cast_one,sub_self,zero_mul]
    exact mul_eq_zero_of_right _ he
  have hx (j) (hj : j < 3) (hj' : 0 < j) : D (entryM a j) = 0 := by
    by_cases hq : j < b
    · rw [w _ hq,hy _ hq,zero_mul]
    have hw := weight v hD hs hA hr hb hp (pure_card j (r+1)) (fit_pure hj _)
      (fun i hi ↦ by rw [ev_pure];simp [axis,show j ≠ i by omega])
      (on_others _ _ (by omega) (by omega) _)
    rw [pure_change _ _ _ _ hj] at hw
    simpa [show b ≤ j by omega,hj',hz] using hw
  intro i
  fin_cases i
  · exact hx 1 (by decide) (by decide)
  exact hx 2 (by decide) (by decide)

end

variable (h : Frame.Setup H R 3 r b)

def base : System := fun k ↦ if k = 1 then plain (Lex.box 3 1) else points (Frame.pt 3) k 4

theorem drop (ha : Admissible H) (hn : embDim H = 3) (hr : 2 ≤ r)
    (hp : ∀ k, 2 ≤ k → k ≤ r → coeff H k = 4)
    (hb : 0 < coeff H (r+1)) (hu : coeff H (r+1) ≤ 3) : ModalityAtLeast H 2 := by
  apply lower (R := base) (r := r) (b := coeff H (r+1)) _ rfl
  refine ⟨ha,by decide,hr,.inr le_rfl,rfl,by simp [base,show r ≠ 1 by omega],?_,
    hb,hu,by omega,rfl⟩
  constructor
  · intro k hk he
    by_cases ht : k = 1
    · subst k
      change Sized 1 (embDim H) _
      rw [hn]
      exact box_size 3 1
    rw [hp k (by omega) he,base,if_neg ht]
    exact ⟨_,rfl,Frame.full (by decide) (by omega)⟩
  · intro k _ _ f hf
    rw [base] at hf
    split at hf
    · subst k;exact (box_mem hf).1
    obtain ⟨i,rfl⟩ := hf;exact point_support _ _
  intro k hk he f hf j
  rw [base,if_neg (by omega)] at hf
  obtain ⟨i,rfl⟩ := hf
  change shift j (point (Frame.pt 3 i) (k+1)) ∈ _
  rw [point_shift _ hk]
  apply Submodule.smul_mem
  by_cases ht : k = 1
  · subst k
    exact in_box (n := 3) (by exact Set.Subset.refl _) (point_support _ _)
      ((Frame.active _ _).bound _)
  rw [hull,base,if_neg ht]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem after_four (ha : Admissible H) (hn : embDim H = 3) (hm : coeff H 2 = 4)
    (hl : 3 ≤ lastDegree H) (ht : coeff H 3 ≤ 4) (hc : coeff H 4 ≤ 4)
    (hu : ∃ k, 3 ≤ k ∧ k ≤ lastDegree H ∧ coeff H k < 4) : ModalityAtLeast H 2 := by
  by_cases hs : coeff H 3 = 4
  · by_cases hv : coeff H 4 = 4
    · obtain ⟨r,hr,he,hp,hx⟩ := terminal_segment ha (by decide) hv le_rfl (by decide)
      obtain ⟨k,hk,hk',hw⟩ := hu
      have hu : r < k := by
        by_contra! hh
        by_cases h3 : k = 3
        · subst k;omega
        have := hp k (by omega) hh;omega
      apply drop ha hn (by omega : 2 ≤ r) _ (pos ha.wellFormed (by omega) (by omega)) (by omega)
      intro j hj he
      by_cases h4 : 4 ≤ j
      · exact hp j h4 he
      interval_cases j <;> assumption
    have he : 4 ≤ lastDegree H := by
      obtain ⟨k,_,_,_⟩ := hu
      by_cases he : k = 3
      · subst k;omega
      omega
    apply drop ha hn (by decide : 2 ≤ 3) _ (pos ha.wellFormed (by decide) he)
      (show coeff H 4 ≤ 3 by omega)
    intro j hj hu;interval_cases j <;> assumption
  apply drop ha hn (le_refl 2) _ (pos ha.wellFormed (by decide) hl) (show coeff H 3 ≤ 3 by omega)
  intro k hk hu;rw [show k = 2 by omega];exact hm
end HilbertModality.Rows.Tangent.FourPoints
