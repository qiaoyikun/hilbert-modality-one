import HilbertModality.RadialMarkers

/-! Mixed evaluation rows on a double line with a single corrected binary quartic. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Ribbon
open Module Fibers TopLayer Infinitesimal Lex Panel
variable {H : HF} {k : ℕ} {f : Row} {i j : ℕ} {D : ℂ →+ ℂ} {b : ℕ}
variable {A : Change} {x : ℕ → ℂ} {s : ℂ} {a : Vec 2} {m : ℕ}

def mixed (s : ℂ) (k : ℕ) : Row := fun w ↦
  if 2 ∈ w then point (dot s) k (w.erase 2) else 0

theorem mix_cons (s k w) :
    mixed s k (2 ::ₘ w) = point (dot s) k w := by simp [mixed]

theorem mix_box (s k) : InBox 3 (k+1) (mixed s k) := by
  constructor
  · intro w hw
    rw [mixed]
    split
    · rename_i h
      apply point_support
      have := Multiset.card_pos_iff_exists_mem.mpr (show ∃ i, i ∈ w from ⟨2,h⟩)
      rw [Multiset.card_erase_of_mem h,Nat.pred_eq_sub_one];omega
    rfl
  intro w hw
  rw [mixed]
  split
  · rename_i h
    apply (active _).bound
    intro hh
    apply hw
    rw [← Multiset.cons_erase h]
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|he
    · decide
    exact (hh _ he).trans (by decide)
  rfl

theorem zDown (hk : 0 < k) (s) : shift 2 (mixed s k) = point (dot s) k := by
  funext w
  by_cases hw : w = 0
  · subst w;simp [shift_eval,point,atDeg,hk.ne]
  simp [shift_eval,hw,mix_cons]

theorem side (hi : i ≠ 2) (k s) :
    shift i (mixed s (k+1)) = dot s i • mixed s k := by
  funext w
  by_cases hw : w = 0
  · simp [hw,shift_eval,mixed]
  by_cases hu : 2 ∈ w
  · simp only [shift_eval,if_neg hw,mixed,Multiset.mem_cons,hu,or_true,if_true,
      Multiset.erase_cons_tail _ hi,point,atDeg,Multiset.card_cons,ev_cons,
      Pi.smul_apply,smul_eq_mul]
    simp
  simp [shift_eval,mixed,hu,Ne.symm hi]

theorem miss (s k r j) : mixed s k (binaryWord r j) = 0 :=
  if_neg (fun h ↦ lt_irrefl 2 (binary_fits _ _ _ h))

theorem noZ (s k w) : point (dot s) k (2 ::ₘ w) = 0 :=
  (active _).bound _ _ (fun h ↦ lt_irrefl 2 (h _ (by simp)))

theorem noSquare (s k) : mixed s k (pure 2 2) = 0 := by
  change mixed s k (2 ::ₘ {2}) = 0
  rw [mix_cons]
  exact noZ _ _ 0

theorem poly {x : Vec 2 → ℂ} (hx : PolyOn id x) (k w) :
    PolyOn id (fun a ↦ mixed (x a) k w) := by
  unfold mixed
  split
  · apply point_poly (p := fun a ↦ dot (x a))
    intro j
    unfold dot;split
    · exact hx.pow _
    exact .const _ _
  exact .const _ _

def loc (a : Vec 2) (i : ℕ) : ℂ := if i = 0 then a 1 else 0

def twist (a : Vec 2) := mixed (a 1) 2 + point (axis 2) 2

def step (a : Vec 2) (k i : ℕ) := if k = 3 ∧ i = 4 then twist a else 0

def slot (a : Vec 2) (k m : ℕ) : Fin (k+1+1) ⊕ Fin m → Row :=
  Sum.elim (fun i ↦ leaf (k+1) (Curve.nodes a) (step a k) i)
    (fun i ↦ mixed (loc a i) k)

def layer (a : Vec 2) (k m : ℕ) := Set.range (slot a k m)

theorem nz (hd : a ∈ Curve.domain 2) : a 1 ≠ 0 := by
  have he := (Curve.unique hd (by decide : 5 ≤ 2+3)).ne (by decide : (4:Fin 5) ≠ 0)
  simpa [(Curve.mark a).1,(Curve.mark a).2.2.2.2] using he

theorem inj (hd : a ∈ Curve.domain 2) (hm : m ≤ 2) :
    Function.Injective (fun i : Fin m ↦ loc a i) := by
  intro i j he
  simp only [loc] at he
  split_ifs at he <;> first | omega | exact False.elim (nz hd he) | exact False.elim (nz hd he.symm)

theorem item (hi : i ≤ k+1) :
    leaf (k+1) (Curve.nodes a) (step a k) i ∈ layer a k m :=
  ⟨.inl ⟨i,by omega⟩,rfl⟩

theorem elem (hi : i < m) : mixed (loc a i) k ∈ layer a k m :=
  ⟨.inr ⟨i,hi⟩,rfl⟩

theorem binary_leaf (a k i) (hj : j ≤ k+1) :
    leaf (k+1) (Curve.nodes a) (step a k) i (binaryWord (k+1) j) =
    Curve.nodes a i ^ j := by
  simp only [leaf,Pi.add_apply,atWord _ _ hj,if_true,step]
  split <;> simp [twist,miss,zpower (by decide : 0 < 2)]

theorem size (hd : a ∈ Curve.domain 2) (hk : 0 < k) (hr : k ≤ 3) (hm : m ≤ 2) :
    Sized (k+1) (k+1+1+m) (layer a k m) := by
  apply sized _ (by simp)
  apply full_of_coeff
  intro c he
  simp only [Fintype.sum_sum_type,slot,Sum.elim_inl,Sum.elim_inr] at he
  have h0 (i) : c (Sum.inl i) = 0 := by
    apply Curve.separate_powers (Curve.unique hd (by omega : k+1+1 ≤ 2+3))
      (s := Finset.univ) (k := k+1) (by simp) (fun i ↦ c (Sum.inl i)) _ i (Finset.mem_univ _)
    intro j hj
    simpa only [binary_leaf _ _ _ hj,miss,mul_zero,Finset.sum_const_zero,add_zero]
      using he _ (binary_card hj)
  rintro (i|i)
  · exact h0 _
  apply Curve.separate_powers (inj hd hm) (s := Finset.univ) (k := k) (by simp;omega)
    (fun i ↦ c (Sum.inr i)) _ i (Finset.mem_univ _)
  intro j hj
  simpa [h0,mix_cons,atWord _ _ hj] using
    he (2 ::ₘ binaryWord k j) (by rw [Multiset.card_cons,binary_card hj])

theorem listing (k m) :
    Listable (Curve.domain 2) (k+1+1+m) (fun a ↦ layer a k m) := by
  apply Listable.range (fun a ↦ slot a k m) (by simp) _ (fun _ _ ↦ rfl)
  rintro (i|i) w
  · simp only [slot,Sum.elim_inl,leaf,Pi.add_apply,step]
    apply (point_poly (p := fun a ↦ dot (Curve.nodes a i)) (Fork.points_poly i) _ _).add
    split
    · exact (poly (PolyOn.coord id 1) 2 w).add (.const _ _)
    exact .const _ _
  apply poly (x := fun a ↦ loc a i)
  simp only [loc]
  split
  · exact PolyOn.coord id _
  exact .const _ _

def width (m k : ℕ) := if k = 1 then 2 else m
def raw (a : Vec 2) (m : ℕ) : System := fun j ↦
  if j = 1 then plain (box 3 1) else layer a (j-1) (width m (j-1))

theorem first (a m) : raw a m 1 = plain (box 3 1) := rfl

theorem next (a m) (hk : 0 < k) : raw a m (k+1) = layer a k (width m k) := by
  simp [raw,hk.ne']

theorem contains (hd : a ∈ Curve.domain 2) (hk : 0 < k) (hr : k < 3) (s) :
    point (dot s) (k+1) ∈ through (raw a m) 4 := by
  apply incl (by omega : 0 < k+1) (by omega)
  refine Submodule.span_mono ?_ (interpolate
    (Curve.unique hd (by omega : k+1+1 ≤ 2+3)) (point_support _ _) ((active _).bound _))
  rw [next _ _ hk]
  rintro _ ⟨i,rfl⟩
  simpa [leaf,step,hr.ne] using
    (item (a := a) (k := k) (m := width m k) (i := i) (by omega))

theorem zrow (hk : 0 < k) (hr : k ≤ 3) (hi : i < width m k) :
    mixed (loc a i) k ∈ through (raw a m) 4 := by
  apply incl (by omega : 0 < k+1) (by omega)
  apply Submodule.subset_span
  rw [next _ _ hk]
  exact elem hi

theorem line (s : ℂ) {s' : Point} (hs : Active 3 s') :
    s • point s' 1 ∈ through (raw a m) 4 :=
  incl (by decide : 0 < 1) (by decide)
    (Submodule.smul_mem _ _ (in_box (by rw [first]) (point_support _ _) (hs.bound _)))

theorem cross_step (hd : a ∈ Curve.domain 2) (j) :
    shift j (twist a) ∈ through (raw a m) 4 := by
  rw [twist,map_add,point_shift _ (by decide : 0 < 1)]
  apply Submodule.add_mem _ _ (line _ (axis_active (by decide)))
  by_cases hj : j = 2
  · rw [hj,zDown (by decide)]
    exact contains hd (by decide : 0 < 1) (by decide) _
  rw [side hj]
  exact Submodule.smul_mem _ _ (zrow (a := a) (by decide : 0 < 1)
    (by decide) (i := 0) (by simp [width]))

theorem prev (hm : m ≤ 2) (hd : a ∈ Curve.domain 2)
    (hk : 0 < k) (hr : k < 3) (hf : f ∈ layer a (k+1) (width m (k+1))) (j) :
    shift j f ∈ through (raw a m) 4 := by
  obtain ⟨i|i,rfl⟩ := hf
  · simp only [slot,Sum.elim_inl,leaf,map_add,point_shift _ (by omega : 0 < k+1)]
    apply Submodule.add_mem _ (Submodule.smul_mem _ _ (contains hd hk hr _))
    rw [step]
    split
    · exact cross_step hd _
    rw [map_zero];exact Submodule.zero_mem _
  change shift j (mixed (loc a i) (k+1)) ∈ _
  by_cases hj : j = 2
  · rw [hj,zDown (by omega)]
    exact contains hd hk hr _
  have hi := i.isLt
  simp only [width,if_neg (show k+1 ≠ 1 by omega)] at hi
  rw [side hj]
  exact Submodule.smul_mem _ _ (zrow hk hr.le (by unfold width;split <;> omega))

structure Shape (H : HF) (m : ℕ) : Prop where
  adm : Admissible H
  limit : m ≤ 2
  first : embDim H = 3
  second : coeff H 2 = 5
  third : coeff H 3 = 4+m
  fourth : coeff H 4 = 5+m
  fifth : coeff H 5 ≤ 4

theorem layerSupp (_hk : 0 < k) (hf : f ∈ layer a k m) (w : W) (hw : k+1 < w.card) :
    f w = 0 := by
  obtain ⟨i|i,rfl⟩ := hf
  · simp only [slot,Sum.elim_inl,leaf,Pi.add_apply,point_support _ _ _ hw.ne',zero_add,step]
    split
    · rename_i h
      simp [twist,(mix_box _ 2).supp w (by omega),point_support _ 2 w (by omega)]
    rfl
  exact (mix_box _ _).supp _ hw.ne'

theorem shape_two (hf : f ∈ layer a 1 2) : InBox 3 2 f := by
  obtain ⟨i|i,rfl⟩ := hf
  · simp only [slot,Sum.elim_inl,leaf,step,show 1 ≠ 3 by decide,false_and,if_false,add_zero]
    exact .point ((active _).mono (by decide))
  exact mix_box _ _

section
variable (h : Shape H m)
include h

theorem dim (hk : 0 < k) (hr : k ≤ 3) :
    coeff H (k+1) = k+1+1+width m k := by
  interval_cases k
  · exact h.second
  · exact h.third
  exact h.fourth

theorem build (hd : a ∈ Curve.domain 2) : Base H (raw a m) 4 := by
  constructor
  · intro k hk he
    by_cases ht : k = 1
    · subst k;rw [first,show coeff H 1 = 3 from h.first]
      exact box_size 3 1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [next _ _ (by omega),dim h (by omega) (by omega)]
    exact size hd (by omega) (by omega) (by unfold width;split <;> have := h.limit <;> omega)
  · intro k hk he f hf w hw
    by_cases ht : k = 1
    · subst k;exact (box_mem hf).1 w hw.ne'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [next _ _ (by omega)] at hf
    exact layerSupp (by omega) hf _ hw
  intro k hk he f hf i
  rcases k with _|_|_|k
  · omega
  · rw [(box_mem hf).1.first];exact Submodule.zero_mem _
  · have hv := shape_two hf
    exact incl (by decide : 0 < 1) (by decide)
      (in_box (by rw [first]) (hv.supp.shifted _) (hv.bound.shifted _))
  rw [next _ _ (by omega)] at hf
  exact prev (k := k+1) h.limit hd (by omega) (by omega) hf _

theorem branch (hd : a ∈ Curve.domain 2) :
    Branch H (raw a m) 4 (coeff H 5) (dot ∘ Curve.nodes a) 0 := by
  have hu := h.fifth
  refine ⟨h.adm,by decide,rfl,by omega,build h hd,?_,by simp,by simp,?_⟩
  · intro i hi
    apply incl (by decide : 0 < 4) le_rfl
    apply Submodule.subset_span
    rw [next _ _ (by decide : 0 < 3)]
    simpa [leaf,step,show i ≠ 4 by omega] using
      (item (a := a) (k := 3) (m := width m 3) (i := i) (by omega))
  intro k hk _
  have hm := tail h.adm (by decide : 0 < 5) (by omega) hk
  exact Strand.full (Curve.unique hd (by omega)) (by simp [Away]) hk hm (by omega)

end

def model (H : HF) (m : ℕ) (a : Vec 2) :=
  rays H (raw a m) 4 (dot ∘ Curve.nodes a) 0

theorem vary (h : Shape H m) : Vary H (Curve.domain 2) (model H m) := by
  apply Tangent.vary _ Fork.points_poly (fun _ _ ↦ .const _ _)
  intro k hk he
  by_cases ht : k = 1
  · subst k
    simp only [first,show coeff H 1 = 3 from h.first]
    exact Listable.of_const (box_size 3 1) (fun _ _ ↦ rfl)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [next _ _ (by omega : 0 < k),dim h (by omega : 0 < k) (by omega)]
  exact listing _ _

theorem basic (hk : 0 < k) (hr : k < 4) (hf : f ∈ raw a m k) :
    (∀ t, t ≤ 4 → f (binaryWord 4 t) = 0) ∧ f (pure 2 2) = 0 := by
  have hb : ∀ w : W, k < w.card → f w = 0 := by
    by_cases ht : k = 1
    · subst k;exact fun _ hw ↦ (box_mem hf).1 _ hw.ne'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [next _ _ (by omega)] at hf
    exact layerSupp (by omega) hf
  refine ⟨fun t ht ↦ hb _ (by rw [binary_card ht];omega),?_⟩
  by_cases ht : k = 1
  · exact hb _ (by rw [pure_card];omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [next _ _ (by omega)] at hf
  obtain ⟨i|i,rfl⟩ := hf
  · simp only [slot,Sum.elim_inl,leaf,step,if_neg (show ¬(k = 3 ∧ i.val = 4) by omega),add_zero]
    exact noZ _ _ {2}
  exact noSquare _ _

theorem flat (h : Shape H m) (hd : a ∈ Curve.domain 2)
    (hA : Moves (model H m a) A D) : Flat A := by
  have hs (i) (hi : i < 2) : rate A D (mixed (loc a i) 1) (pure 2 2) = 0 := by
    obtain ⟨g,hg,he⟩ := Panel.level (branch h hd) hA (by decide : 0 < 2) (by decide)
      (show mixed (loc a i) 1 ∈ raw a m 2 from elem hi)
    rw [he _ (by decide)]
    clear he
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k,hk,hu,hg⟩ := hg
      exact (basic hk (by omega) hg).2
    | zero => rfl
    | add _ _ _ _ h1 h2 => rw [Pi.add_apply,h1,h2,add_zero]
    | smul _ _ _ h1 => rw [Pi.smul_apply,h1,smul_zero]
  have test (s : ℂ) : rate A D (mixed s 1) (pure 2 2) =
      -2*(lin A 2 0+s*lin A 2 1) := by
    have h := mix_box s 1
    rw [show pure 2 2 = mon 0 0 2 by rfl,
      top A D h.supp h.bound (show 0+0+2 = 1+1 by rfl)]
    norm_num [orbit,mixed,mon,point,atDeg,ev,dot]
    ring
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  rw [test] at h0 h1
  norm_num [loc] at h0 h1
  refine ⟨h1,?_⟩
  rw [h1,zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left (nz hd)
end HilbertModality.Rows.Tangent.Strand.Ribbon
