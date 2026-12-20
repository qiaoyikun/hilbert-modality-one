import HilbertModality.FanEdge

/-! Simultaneous ordinary and weighted degree estimates for binary words. -/
noncomputable section
namespace HilbertModality.Rows.Jets
open TopLayer Lex
variable {H : HF} {R S : System} {B : Model H R} {C : Model H S}
variable {r s l m k j i d a b : ℕ} {u : Arrow B C}

def xy (i j : ℕ) : W := pure 0 i + pure 1 j
def xd (w : W) := w.count 0
def yd (w : W) := w.card - xd w
def wt (r s : ℕ) (w : W) := r * xd w + s * yd w

@[simp] theorem xy_card (i j) : (xy i j).card = i+j := by simp [xy]
@[simp] theorem xy_x (i j) : xd (xy i j) = i := by simp [xd,xy,pure,Multiset.mem_replicate]
@[simp] theorem xy_y (i j) : yd (xy i j) = j := by simp [yd]
@[simp] theorem xy_wt (r s i j) : wt r s (xy i j) = r*i+s*j := by simp [wt]
@[simp] theorem deg (w) : xd w + yd w = w.card :=
  Nat.add_sub_of_le (Multiset.count_le_card _ _)
@[simp] theorem xd_add (v w) : xd (v+w) = xd v + xd w := by simp [xd]
@[simp] theorem yd_add (v w) : yd (v+w) = yd v + yd w := by
  have := deg v;have := deg w;have := deg (v+w)
  rw [xd_add,Multiset.card_add] at this
  omega
@[simp] theorem wt_add (r s v w) : wt r s (v+w) = wt r s v + wt r s w := by
  simp only [wt,xd_add,yd_add,mul_add]
  omega

theorem xy_add (i j a b) : xy i j + xy a b = xy (i+a) (j+b) := by
  simp only [xy,pure,Multiset.replicate_add]
  exact add_add_add_comm _ _ _ _

@[simp] theorem xy_eq : xy i j = xy a b ↔ i = a ∧ j = b := by
  constructor
  · intro hh
    exact ⟨by simpa using congrArg xd hh,by simpa using congrArg yd hh⟩
  rintro ⟨rfl,rfl⟩;rfl

theorem x_word : xy 1 0 = {0} := by simp [xy,pure]
theorem y_word : xy 0 1 = {1} := by simp [xy,pure]

theorem only_x {w} (hy : yd w = 0) : w = xy w.card 0 := by
  have hx := deg w
  have ht := Multiset.count_eq_card.mp (show w.count 0 = w.card from by
    change xd w = _;omega)
  rw [xy,show pure 1 0 = 0 from rfl,add_zero]
  exact Multiset.eq_replicate.mpr ⟨rfl,fun i hi ↦ (ht i hi).symm⟩

theorem fits_xy (i j) : fits 2 (xy i j) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with h|h
  · exact (mem_box.mp (axis_box i (by decide : 0 < 2))).2 _ h
  exact (mem_box.mp (axis_box j (by decide : 1 < 2))).2 _ h

theorem of_fits {w} (hw : fits 2 w) : w = xy (xd w) (yd w) := by
  induction w using Multiset.induction_on with
  | empty => rfl
  | cons a w ih =>
    have h := hw _ (Multiset.mem_cons_self _ _)
    have he := ih (fun _ hh ↦ hw _ (Multiset.mem_cons_of_mem hh))
    rw [← Multiset.singleton_add]
    nth_rw 1 [he]
    interval_cases a <;> simp only [← x_word,← y_word,xd_add,yd_add,xy_x,xy_y,xy_add]

def high (B : Model H R) (r s l k : ℕ) :=
  Submodule.span ℂ (B.val '' {w : W | 0 < w.card ∧ l ≤ w.card ∧ k ≤ wt r s w})

theorem mem (B : Model H R) {w : W} (hp : 0 < w.card) (hl : l ≤ w.card)
    (hk : k ≤ wt r s w) : B.val w ∈ high B r s l k :=
  Submodule.subset_span ⟨w,⟨hp,hl,hk⟩,rfl⟩

theorem weaken (B : Model H R) (hl : l ≤ m) (hk : k ≤ j) :
    high B r s m j ≤ high B r s l k :=
  Submodule.span_mono (Set.image_mono fun _ h ↦
    ⟨h.1,hl.trans h.2.1,hk.trans h.2.2⟩)

theorem mul_high {x y : Space H} (hx : x ∈ high B r s l k) (hy : y ∈ high B r s m j) :
    B.law x y ∈ high B r s (l+m) (k+j) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨a,⟨ha,h1,h2⟩,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x z _ _ hx hz => rw [map_add];exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
    | mem y hy =>
      obtain ⟨b,⟨hb,h3,h4⟩,rfl⟩ := hy
      rw [B.tab _ _ ha hb]
      exact mem _ (by simp;omega) (by rw [Multiset.card_add];omega) (by rw [wt_add];omega)

structure Lead (B : Model H R) (r s l k : ℕ) (x y : Space H) : Prop where
  init : y ∈ high B r s l k
  rest : x - y ∈ high B r s l (k+1)

namespace Lead
variable {x y z v : Space H}

theorem whole (hx : Lead B r s l k x y) : x ∈ high B r s l k :=
  (Submodule.sub_mem_iff_left _ hx.init).mp ((weaken B le_rfl (Nat.le_succ _)) hx.rest)

theorem mul (hx : Lead B r s l k x y) (hz : Lead B r s m j z v) :
    Lead B r s (l+m) (k+j) (B.law x z) (B.law y v) := by
  refine ⟨mul_high hx.init hz.init,?_⟩
  have ht : B.law x z - B.law y v = B.law (x-y) z + B.law y (z-v) := by
    rw [map_sub,LinearMap.sub_apply,map_sub];abel
  rw [ht]
  exact Submodule.add_mem _ (weaken B le_rfl (by omega) (mul_high hx.rest hz.whole))
    (by simpa only [Nat.add_assoc] using mul_high hx.init hz.rest)

end Lead

def Cap (r s l k : ℕ) (f : Row) : Prop :=
  ∀ w : W, l ≤ w.card → k < wt r s w → f w = 0

namespace Cap
variable {f g : Row}

theorem add (hf : Cap r s l k f) (hg : Cap r s l k g) : Cap r s l k (f+g) :=
  fun _ hl hw ↦ by rw [Pi.add_apply,hf _ hl hw,hg _ hl hw,add_zero]

theorem smul (hf : Cap r s l k f) (c : ℂ) : Cap r s l k (c • f) :=
  fun _ hl hw ↦ by rw [Pi.smul_apply,hf _ hl hw,smul_zero]

theorem single (hp : l ≤ i+j → r*i+s*j ≤ k) : Cap r s l k (delta (xy i j)) := by
  intro w hl hw
  rw [delta]
  apply if_neg
  rintro rfl
  exact hw.not_ge (by simpa using hp (by simpa using hl))

theorem widen (hf : Cap r s l k f) (hl : l ≤ m) (hd : k ≤ d) : Cap r s m d f :=
  fun _ hm hx ↦ hf _ (hl.trans hm) (hd.trans_lt hx)

end Cap

variable {f : Row} {L : Space H →ₗ[ℂ] ℂ} {x y : Space H}

theorem kills (hL : B.Records L f) (hf : Cap r s l k f) (hx : x ∈ high B r s l (k+1)) :
    L x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul c x _ hx => simp [hx]
  | mem x hx =>
    obtain ⟨a,⟨ha,hl,hw⟩,rfl⟩ := hx
    rw [hL a ha,hf a hl hw]

theorem Lead.read (hx : Lead B r s l k x y) (hL : B.Records L f) (hf : Cap r s l k f) :
    L x = L y := by
  have hh := kills hL hf hx.rest
  rwa [map_sub,sub_eq_zero] at hh

theorem Lead.zero (hx : Lead B r s l (k+1) x y) (hL : B.Records L f) (hf : Cap r s l k f) :
    L x = 0 := kills hL hf hx.whole

theorem xy_mul (B : Model H R) (ha : 0 < i+j) (hb : 0 < a+b) :
    B.law (B.val (xy i j)) (B.val (xy a b)) = B.val (xy (i+a) (j+b)) := by
  rw [B.tab _ _ (by simpa using ha) (by simpa using hb),xy_add]

theorem Lead.product (h : Lead C r s (i+j) k (u.g (B.val (xy i j))) x)
    (h' : Lead C r s (a+b) d (u.g (B.val (xy a b))) y)
    (hp : 0 < i+j) (hp' : 0 < a+b) :
    Lead C r s (i+a+(j+b)) (k+d) (u.g (B.val (xy (i+a) (j+b)))) (C.law x y) := by
  have hh := h.mul h'
  rw [← u.mult,xy_mul _ hp hp',add_add_add_comm i j a b] at hh
  exact hh
end HilbertModality.Rows.Jets
