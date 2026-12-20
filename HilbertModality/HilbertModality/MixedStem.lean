import HilbertModality.BinaryStrands
import HilbertModality.MixedRows
import HilbertModality.FanParameters

/-! Tangent equations for a binary plane and a separate power of a third generator. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand
open Module Fibers TopLayer Infinitesimal Lex
variable {H : HF} {r k : ℕ} {R : System} {g : Row} {j : ℕ} {D : ℂ →+ ℂ}
variable {A : Change} {s : ℂ} {a : Vec 2} {q : ℕ}

def core (H : HF) : System := fun k ↦ plain (Mixed.pieces H k)

structure Profile (H : HF) (r q : ℕ) : Prop where
  deg : 2 ≤ r
  pow : 2 ≤ q
  dims : ∀ k, 0 < k → k ≤ r → coeff H k = k+1+if k < q then 1 else 0

theorem plane (H : HF) (k : ℕ) : plain (box 2 k) ⊆ core H k := Mixed.full H k

theorem Profile.extra (h : Profile H r q) (hk : 0 < k) (hr : k ≤ r) (hq : k < q) :
    point (axis 2) k ∈ core H k := by
  rw [point_axis]
  apply delta_mem
  exact Mixed.piece.mpr (.inr ⟨by rw [h.dims k hk hr,if_pos hq];omega,rfl⟩)

theorem Profile.first (h : Profile H r q) : plain (box 3 1) ⊆ core H 1 := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := plain_mem hf
  obtain ⟨hc,hb⟩ := mem_box.mp ha
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
  have := hb i (by simp)
  by_cases hi : i = 2
  · subst i
    simpa [point_axis,pure] using h.extra (by decide : 0 < 1) (by have := h.deg;omega)
      (by have := h.pow;omega)
  exact plane _ _ (delta_box rfl (by simp [fits];omega))

theorem Profile.layers (h : Profile H r q) : Layered H r (core H) := by
  refine ⟨?_,fun _ _ _ _ he ↦ (Mixed.hom he).1,?_⟩
  · intro k hk hr
    have := h.dims k hk hr
    apply Mixed.size hk <;> split at this <;> omega
  intro k hk hr f hf i
  obtain ⟨a,ha,rfl⟩ := plain_mem hf
  rcases Mixed.piece.mp ha with hd|⟨hh,rfl⟩
  · obtain ⟨hs,hb⟩ := box_mem (delta_mem hd)
    exact in_box (plane _ _) (hs.shifted _) (hb.shifted _)
  rw [← point_axis,point_shift _ hk]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  apply h.extra hk (by omega)
  rw [h.dims _ (by omega) hr] at hh
  split at hh <;> omega

theorem core_zero {w : W} (hz : 2 ∈ w) (hm : w ≠ pure 2 w.card)
    (hu : g ∈ through (core H) r) : g w = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,_,_,hu⟩ := hu
    obtain ⟨a,ha,rfl⟩ := plain_mem hu
    apply if_neg
    rintro rfl
    rcases Mixed.piece.mp ha with ha|⟨_,he⟩
    · exact lt_irrefl 2 ((mem_box.mp ha).2 2 hz)
    exact hm (by rw [he,pure_card])
  | zero => rfl
  | add _ _ _ _ hi hj => simp [hi,hj]
  | smul _ _ _ hi => simp [hi]

structure Flat (A : Change) : Prop where
  x : lin A 2 0 = 0
  y : lin A 2 1 = 0

structure Round (A : Change) : Prop extends Flat A where
  xy : lin A 0 1 = 0
  yx : lin A 1 0 = 0
  yy : lin A 1 1 = lin A 0 0

theorem flat (hv : Valid H R) (hA : Moves R A D) (hr : R 2 = core H 2) : Flat A := by
  have h (i : ℕ) (hi : i < 2) (w : W) (hw : w.card = 2) (hz : 2 ∈ w)
      (hm : w ≠ pure 2 w.card) : rate A D (point (axis i) 2) w = 0 := by
    have he : point (axis i) 2 ∈ R 2 := by
      rw [hr,point_axis]
      exact plane _ _ (delta_mem (axis_box _ hi))
    obtain ⟨u,hu,hg⟩ := hA.atLevel hv (by decide : 0 < 2) he
    rw [hg w hw]
    rw [hull,hr] at hu
    exact core_zero (H := H) hz hm (incl (by decide : 0 < 2) (le_refl _) hu)
  have hx := h 0 (by decide) (mon 1 0 1) rfl (by decide) (by decide)
  have hy := h 1 (by decide) (mon 0 1 1) rfl (by decide) (by decide)
  rw [top A D (point_support _ _) ((axis_active (by decide : 0 < 3)).bound _)
    (show 1+0+1 = 2 by rfl)] at hx
  rw [top A D (point_support _ _) ((axis_active (by decide : 1 < 3)).bound _)
    (show 0+1+1 = 2 by rfl)] at hy
  norm_num [orbit,point,atDeg,mon,ev,axis] at hx hy
  exact ⟨hx,hy⟩

theorem close (hD : Leibniz D) (hf : Flat A)
    (h : ∀ i, i < 3 → normal A D (Curve.nodes a i) = 0) : Round A := by
  obtain ⟨e0,e1,e2,-⟩ := Curve.mark a
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  have he : D 4 = 0 := by
    rw [show (4:ℂ) = 1+1+1+1 by norm_num]
    simp [hD.one]
  simp only [normal,map_zero,hD.one,he] at h0 h1 h2
  refine ⟨hf,?_,?_,?_⟩
  · linear_combination 1/12*h2 - 1/3*h1 + 1/4*h0
  · linear_combination -h0
  linear_combination 1/12*h2 - 4/3*h1 + 5/4*h0

theorem Round.fixed (h : Round A) (hn : normal A D s = 0) : D s = 0 := by
  simpa [normal,h.xy,h.yx,h.yy] using hn

theorem Round.weight (h : Round A) (H : HF) (x : ℕ → ℂ) (i : ℕ) :
    Strand.weight H A x i = -((height H i:ℂ)*lin A 0 0) := by
  simp [Strand.weight,h.xy]

def cross (u v : ℂ) := u • delta (mon 1 0 1) + v • delta (mon 0 1 1)
def jet (q : ℕ) (u v w : ℂ) := cross u v + w • point (axis 2) q

theorem boxMon (i j k : ℕ) : InBox 3 (i+j+k) (delta (mon i j k)) :=
  let h := box_mem (delta_box (mon_card i j k) (Curve.fit _ _ _))
  ⟨h.1,h.2⟩

theorem crossBox (u v) : InBox 3 2 (cross u v) :=
  ((boxMon 1 0 1).smul u).add ((boxMon 0 1 1).smul v)

theorem cross_step (h : Profile H r q) (u v) (i : ℕ) :
    shift i (cross u v) ∈ through (core H) (r-1) :=
  incl (by decide : 0 < 1) (by have := h.deg;omega)
    (in_box h.first ((crossBox u v).supp.shifted _) ((crossBox u v).bound.shifted _))

theorem jet_step (h : Profile H r q) (hq : q ≤ r+1) (u v w) (i : ℕ) :
    shift i (jet q u v w) ∈ through (core H) r := by
  have := h.pow
  rw [jet,map_add,map_smul]
  apply Submodule.add_mem
  · exact incl (by decide : 0 < 1) (by have := h.deg;omega)
      (in_box h.first ((crossBox u v).supp.shifted _) ((crossBox u v).bound.shifted _))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [point_shift _ (by omega : 0 < q)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (incl (by omega : 0 < q) (by omega) (Submodule.subset_span (h.extra (by omega)
      (by omega) (by omega)))))

theorem zpower (hq : 0 < q) (k j : ℕ) :
    point (axis 2) q (binaryWord k j) = 0 := by
  rw [point_axis,delta,if_neg]
  intro he
  have h := binary_fits k j
  rw [he] at h
  exact lt_irrefl 2 (h 2 (Multiset.mem_replicate.mpr ⟨hq.ne',rfl⟩))

theorem zrate (A : Change) (D : ℂ →+ ℂ) (q : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) :
    rate A D (point (axis 2) q) (binaryWord k j) = 0 := by
  rw [show binaryWord k j = mon (k-j) j 0 by simp [binaryWord,mon,pure]]
  apply blind _ _ (by omega)
  all_goals
    intro h
    simp only [mon,ev_add,ev_pure]
    simp [axis]
    omega

theorem scale (A : Change) (hD : Leibniz D) (c : ℂ) (f : Row) (a : W) :
    rate A D (c • f) a = D c*f a + c*rate A D f a := by
  simp only [rate,smul,Pi.smul_apply,smul_eq_mul,hD c (f a)]
  ring

theorem jzero (hq : 2 ≤ q) (u v w : ℂ) (hk : 2 < k) (hj : j ≤ k) :
    jet q u v w (binaryWord k j) = 0 := by
  simp [jet,zpower (by omega : 0 < q),
    (crossBox u v).supp _ (by rw [binary_card hj];omega : (binaryWord k j).card ≠ 2)]

theorem jrate (A : Change) (hD : Leibniz D) (hq : 2 ≤ q) (u v w : ℂ)
    (hk : 2 < k) (hj : j ≤ k) : rate A D (jet q u v w) (binaryWord k j) = 0 := by
  rw [jet,rate_add,scale _ hD,zrate _ _ _ hk.le hj,zpower (by omega)]
  simp [short A D (fun a ha ↦ (crossBox u v).supp a ha.ne') hk hj]

theorem blindZ (A : Change) (D : ℂ →+ ℂ) (s : ℂ) (k : ℕ) (hq : 2 ≤ q) :
    rate A D (point (dot s) k) (pure 2 q) = 0 := by
  rw [show pure 2 q = mon 0 0 q by simp [mon,pure]]
  apply blind _ _ (by omega) (by simp) (by simp)
  intro _
  simp only [mon,ev_add,ev_pure]
  simp [dot]
  omega

theorem rateZ (A : Change) (hD : Leibniz D) (hq : 2 ≤ q) (w : ℂ) :
    rate A D (w • point (axis 2) q) (pure 2 q) = D w - q*lin A 2 2*w := by
  rw [scale _ hD,show pure 2 q = mon 0 0 q by simp [mon,pure],
    top A D (point_support _ _) ((axis_active (by decide : 2 < 3)).bound _)
      (show 0+0+q = q by simp)]
  simp only [orbit,zero_add,Nat.cast_zero,zero_mul,point,atDeg,mon_card,Nat.sub_add_cancel
    (show 1 ≤ q by omega)]
  simp only [mon,ev_add,ev_pure]
  simp [axis,hD.one]
  ring

theorem ratePair (A : Change) (D : ℂ →+ ℂ) (u v : ℂ) :
    rate A D (cross u v) (mon 1 0 1) = D u -
      ((lin A 0 0 + lin A 2 2)*u + lin A 0 1*v) ∧
    rate A D (cross u v) (mon 0 1 1) = D v -
      ((lin A 1 1 + lin A 2 2)*v + lin A 1 0*u) ∧
    rate A D (cross u v) (pure 2 2) = -2*(lin A 2 0*u+lin A 2 1*v) := by
  have he {i j k : ℕ} (hh : i+j+k = 2) :=
    top A D (crossBox u v).supp (crossBox u v).bound hh
  rw [show pure 2 2 = mon 0 0 2 by rfl,he rfl,he rfl,he rfl]
  simp (config := { decide := true }) [cross,orbit,mon,pure,delta]
  constructor <;> ring

theorem pointPair (A : Change) (D : ℂ →+ ℂ) (s : ℂ) (hk : 0 < k) :
    rate A D (point (dot s) (k+1)) (mon 1 0 1) = -A 2 (point (dot s) k) ∧
    rate A D (point (dot s) (k+1)) (mon 0 1 1) = -s*A 2 (point (dot s) k) := by
  have he (i) : part (pure i 1) (point (dot s) (k+1)) = dot s i • point (dot s) k := by
    rw [← point_shift _ hk]
    funext b
    simp [part,shift_eval,pure]
  simp only [rate,formula,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add,add_zero,
    Nat.sub_self,Nat.zero_sub]
  have hp (w : W) (hw : 2 ∈ w) : point (dot s) (k+1) w = 0 :=
    (active _).bound _ _ fun hf ↦ lt_irrefl 2 (hf _ hw)
  rw [hp _ (by decide),hp _ (by decide)]
  change D 0 - (A 0 (part (pure 2 1) _) + A 2 (part (pure 0 1) _)) = _ ∧
    D 0 - (A 1 (part (pure 2 1) _) + A 2 (part (pure 1 1) _)) = _
  simp only [he]
  simp [dot]

theorem squarePair (A : Change) (hD : Leibniz D) (w : ℂ) :
    rate A D (w • point (axis 2) 2) (mon 1 0 1) = -lin A 0 2*w ∧
    rate A D (w • point (axis 2) 2) (mon 0 1 1) = -lin A 1 2*w := by
  have he {i j k : ℕ} (hh : i+j+k = 2) :=
    top A D (point_support _ _) ((axis_active (by decide : 2 < 3)).bound _) hh
  rw [scale _ hD,scale _ hD,he rfl,he rfl]
  norm_num [orbit,point,atDeg,mon,ev,axis,mul_comm]

theorem jetEntries (v w : ℂ) :
    jet 2 0 v w (mon 1 0 1) = 0 ∧ jet 2 0 v w (mon 0 1 1) = v ∧
    jet 2 0 v w (pure 2 2) = w := by
  simp (config := { decide := true }) [jet,cross,point_axis,mon,pure,delta]

theorem absent (h : Profile H r q) (hu : g ∈ through (core H) r) : g (pure 2 q) = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,hk,hr,hu⟩ := hu
    obtain ⟨a,ha,rfl⟩ := plain_mem hu
    apply if_neg
    intro he
    subst a
    rcases Mixed.piece.mp ha with ha|⟨hh,he⟩
    · exact lt_irrefl 2 ((mem_box.mp ha).2 2
        (Multiset.mem_replicate.mpr ⟨by have := h.pow;omega,rfl⟩))
    have : q = k := by simpa using congrArg Multiset.card he
    simp [h.dims k hk hr,this] at hh
  | zero => rfl
  | add _ _ _ _ hi hj => simp [hi,hj]
  | smul _ _ _ hi => simp [hi]
end HilbertModality.Rows.Tangent.Strand
