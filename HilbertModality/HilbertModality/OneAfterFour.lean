import HilbertModality.SingleRay
import HilbertModality.LastCubics
import HilbertModality.StemRows

/-! One quartic output after four binary cubics and three quadratic outputs. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel.Solo
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {R : System} {i j : ℕ} {D : ℂ →+ ℂ} {A : Change} {a : Vec 2}

def tailV (a : Vec 2) (i : ℕ) : ℂ := if i = 0 then 0 else if i = 1 then 1 else a 0

def branchX (H : HF) (a : Vec 2) := deck H 3 2 (nodes a) (Cubic.ink 2 (tailV a))

def upper (a : Vec 2) := (a 0*a 1) • point (dot 1) 4 + (-a 1) • point (dot 4) 4 +
  (a 1-a 0*a 1) • point (dot 0) 4

def lower (a : Vec 2) := (-3*a 0*a 1) • delta (mon 0 2 1)

def onX (a : Vec 2) := upper a + lower a

theorem upperBox (a : Vec 2) : InBox 2 4 (upper a) :=
  (((InBox.point (active 1)).smul _).add ((InBox.point (active 4)).smul _)).add
    ((InBox.point (active 0)).smul _)

theorem lowerSup (a : Vec 2) : Supported 3 (lower a) :=
  (boxMon 0 2 1).supp.smul _

theorem closedX (a : Vec 2) : Close 0 (onX a) := by
  constructor
  · intro w hw
    simp [onX,(upperBox a).supp w hw.ne',(lowerSup a) w (by omega)]
  rw [onX,Pi.add_apply,lowerSup _ _ (by decide)]
  norm_num [upper,point,atDeg,ev,dot]
  ring

theorem hitX (a : Vec 2) (H : HF) :
    point (dot 0) 3 ∈ through (branchX H a) 3 ∧
    point (dot 1) 3 + delta (mon 0 1 1) ∈ through (branchX H a) 3 ∧
    point (dot 4) 3 + a 0 • delta (mon 0 1 1) ∈ through (branchX H a) 3 := by
  have hu (i) (hi : i < 3) :
      point (dot (nodes a i)) 3 + cross 0 (tailV a i) ∈ through (branchX H a) 3 := by
    rw [← Cubic.before hi (tailV a) (nodes a) 2]
    apply incl (by decide : 0 < 3) le_rfl
    apply Submodule.subset_span
    rw [branchX,topRow]
    exact leaf_mem hi.le
  obtain ⟨e0,e1,e2,-⟩ := mark a
  refine ⟨?_,?_,?_⟩
  · simpa [e0,cross,tailV] using hu 0 (by decide)
  · simpa [e1,cross,tailV] using hu 1 (by decide)
  simpa [e2,cross,tailV] using hu 2 (by decide)

theorem lowerCuts :
    shift 1 (delta (mon 0 2 1)) = delta (mon 0 1 1) ∧
    shift 2 (delta (mon 0 2 1)) = delta (pure 1 2) := by
  rw [show mon 0 2 1 = 1 ::ₘ mon 0 1 1 by decide,Stem.shift_delta (by decide)]
  rw [show 1 ::ₘ mon 0 1 1 = 2 ::ₘ pure 1 2 by decide,Stem.shift_delta (by decide)]
  exact ⟨rfl,rfl⟩

theorem cuts (H : HF) (a : Vec 2) (i : ℕ) :
    shift i (onX a) ∈ through (branchX H a) 3 := by
  let S := through (branchX H a) 3
  obtain ⟨h0,h1,h4⟩ := hitX a H
  simp only [onX,upper,lower,map_add,map_smul,point_shift _ (by decide : 0 < 3)]
  rcases i with _|_|_|i
  · rw [Stem.shift_zero (by decide)]
    have := S.add_mem (S.add_mem (S.smul_mem (a 0*a 1) h1) (S.smul_mem (-a 1) h4))
      (S.smul_mem (a 1-a 0*a 1) h0)
    convert this using 1
    norm_num [dot]
    module
  · rw [lowerCuts.1]
    have := S.add_mem (S.smul_mem (a 0*a 1) h1) (S.smul_mem (-4*a 1) h4)
    convert this using 1
    norm_num [dot]
    module
  · rw [lowerCuts.2]
    simp only [dot,lt_self_iff_false,if_false,zero_smul,add_zero,zero_add,smul_zero]
    apply Submodule.smul_mem
    apply incl (by decide : 0 < 2) (by decide)
    apply Submodule.subset_span
    rw [branchX,lowRow (by decide)]
    exact plane _ _ (delta_mem (axis_box _ (by decide)))
  have hn : i+3 ∉ mon 0 2 1 := by simp [mon,pure]
  rw [Stem.shift_zero hn]
  simp [dot,show ¬ i+1+1+1 < 2 by omega]

theorem runX (ha : Admissible H) (h : Profile H 3 2) (hc : coeff H 4 = 1)
    (hd : a ∈ domain 2) :
    Path H (branchX H a) 0 (onX a) := by
  have he : dot 0 = axis 0 := by
    funext i
    rcases i with _|_|i <;> simp [dot,axis]
  refine make ha hc (Cubic.fits h (by decide) hd (tailV a)).base ?_ (closedX a)
    (cuts _ _)
  rw [← he];exact (hitX a H).1

theorem compareX (hs : Path H R 0 (onX a)) (hr : Round A)
    (hD : Leibniz D) (hA : Moves (one H R 0 (onX a)) A D)
    (hx : lin A 0 0 = 0) (he : i+j = 4) (hj : 2 ≤ j) :
    D (onX a (mon i j 0)) = 0 := by
  have hv := upperBox a
  have hz := addZ hr hv.supp hv.bound (lowerSup a) D (show 4+0 = 4 by rfl)
  have ht := addZ hr hv.supp hv.bound (lowerSup a) D he
  have hh : mon 4 0 0 = pure 0 4 := by rfl
  rw [← onX,hh,(closedX a).missing,map_zero,mul_zero,sub_zero] at hz
  rw [← onX,hx,mul_zero,zero_mul,sub_zero] at ht
  have hu : mon i j 0 ≠ pure 0 4 := by
    intro h
    have hb : 1 ∈ mon i j 0 := by
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr
        (.inl (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))))
    rw [h] at hb
    simp [pure] at hb
  have hb := blind_axis A D (height H 0) (by omega : 2 ≤ j+0) (i := i)
  have hm := test hs (closedX a) hD hA hz (by rw [mon_card];omega) hu hb
  simpa only [ht,hx,mul_zero,neg_zero,zero_mul] using hm

theorem four (ha : Admissible H) (h : Profile H 3 2) (hc : coeff H 4 = 1) :
    ModalityAtLeast H 2 := by
  apply Tangent.lower (S := fun a ↦ one H (branchX H a) 0 (onX a))
    (domain_set 2) (fun a hd ↦ (runX ha h hc hd).valid)
  · have hv (i) : PolyOn id (fun a ↦ tailV a i) := by
      simp only [tailV]
      split_ifs
      · exact .const _ _
      · exact .const _ _
      exact PolyOn.coord id _
    unfold one branchX
    apply Tangent.vary (fun _ hk he ↦ listing h (Cubic.poly hv 2) hk he)
    · exact fun _ _ ↦ .const _ _
    intro _ w
    simp only [onX,upper,lower,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    repeat' first
      | apply PolyOn.const
      | apply PolyOn.coord
      | apply PolyOn.add
      | apply PolyOn.sub
      | apply PolyOn.mul
    simpa using (PolyOn.const (id : Vec 2 → Vec 2) 0).sub (PolyOn.coord id 1)
  intro a hd D hD A hA
  have hs := runX ha h hc hd
  obtain ⟨hr,he,hw⟩ := Cubic.rig (Cubic.fits h (by decide) hd _) hs hD hA
  have hz : lin A 2 2 - 2*lin A 0 0 = 0 := by
    simpa [tailV,hD.one] using (he 1 (by decide)).symm
  have ha0 : D (a 0) = 0 := by simpa [tailV,hz] using he 2 (by decide)
  have hx : lin A 0 0 = 0 := by
    have hy := hw ha0
    push_cast at hy
    linear_combination hy-2*hz
  intro i
  fin_cases i
  · exact ha0
  have h2 := compareX hs hr hD hA hx (show 2+2 = 4 by rfl) (by decide)
  have h3 := compareX hs hr hD hA hx (show 1+3 = 4 by rfl) (by decide)
  have hh := congrArg D (show onX a (mon 2 2 0) - onX a (mon 1 3 0) =
      48*a 1 by
    rw [onX,Pi.add_apply,Pi.add_apply,lowerSup _ _ (by decide),lowerSup _ _ (by decide)]
    norm_num [upper,point,atDeg,mon,ev,dot]
    ring)
  have hn : D 48 = 0 := by simpa [hD.one] using map_nsmul D 48 (1:ℂ)
  rw [map_sub,h2,h3,hD 48 _,hn] at hh
  change D (a 1) = 0
  linear_combination -hh/48
end HilbertModality.Rows.Tangent.Strand.Panel.Solo
