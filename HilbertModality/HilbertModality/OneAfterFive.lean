import HilbertModality.SingleRay

/-! A pure z branch above five cubic outputs. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel.Solo
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {R : System} {i j : ℕ} {D : ℂ →+ ℂ} {A : Change} {a : Vec 2}

def onZ (a : Vec 2) := point (dot 0) 4 + a 1 • point (dot 1) 4

theorem boxed (a : Vec 2) : InBox 2 4 (onZ a) :=
  (InBox.point (active 0)).add ((InBox.point (active 1)).smul _)

theorem closed (a : Vec 2) : Close 2 (onZ a) :=
  ⟨fun _ hw ↦ (boxed a).supp _ hw.ne',
    (boxed a).bound _ (fun h ↦ lt_irrefl 2 (h 2 (by decide)))⟩

def branchZ (H : HF) (a : Vec 2) := deck H 3 4 (nodes a) (radial 3 (nodes a))

theorem fitZ (h : Profile H 3 4) (hd : a ∈ domain 2) :
    Fits H 3 4 (nodes a) (radial 3 (nodes a)) :=
  pencil_fits h (by decide) (unique hd (by decide)) _ _

theorem runZ (ha : Admissible H) (h : Profile H 3 4) (hc : coeff H 4 = 1)
    (hd : a ∈ domain 2) :
    Path H (branchZ H a) 2 (onZ a) := by
  have hl (i) (hi : i < 3) :
      point (dot (nodes a i)) 3 ∈ through (branchZ H a) 3 := by
    apply incl (by decide : 0 < 3) le_rfl
    apply Submodule.subset_span
    rw [branchZ,topRow]
    simpa [leaf,radial_zero hi] using
      (leaf_mem (i := i) (by omega : i ≤ 3) (x := nodes a) (q := 4)
        (G := radial 3 (nodes a)))
  obtain ⟨e0,e1,-⟩ := mark a
  have hu := hl 0 (by decide)
  have hv := hl 1 (by decide)
  rw [e0] at hu
  rw [e1] at hv
  refine make ha hc (fitZ h hd).base ?_ (closed a) ?_
  · apply incl (by decide : 0 < 3) le_rfl
    apply Submodule.subset_span
    rw [branchZ,topRow];exact z_mem (by decide)
  intro i
  rw [onZ,map_add,map_smul,point_shift _ (by decide : 0 < 3),point_shift _ (by decide : 0 < 3)]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu)
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv))

theorem compareZ (hs : Path H R 2 (onZ a)) (hr : Round A)
    (hD : Leibniz D) (hA : Moves (one H R 2 (onZ a)) A D)
    (he : i+j = 4) :
    D (onZ a (mon i j 0)) = (4*lin A 0 0-height H 0*lin A 2 2)*onZ a (mon i j 0) := by
  have hh : Supported 3 (0 : Row) := fun _ _ ↦ rfl
  have hv := boxed a
  have hz := killZ A D hv.supp hv.bound hh
  have ht := addZ hr hv.supp hv.bound hh D he
  simp only [add_zero] at hz ht
  have hu : mon i j 0 ≠ pure 2 4 := by
    intro h
    have hf := binary_fits 4 j
    rw [show binaryWord 4 j = mon i j 0 by
      simp [mon,binaryWord,pure,show 4-j = i by omega],h] at hf
    exact lt_irrefl 2 (hf 2 (by decide))
  have hb : rate A D (point (axis 2) (height H 0)) (mon i j 0) = 0 := by
    rw [show mon i j 0 = binaryWord 4 j by
      simp [mon,binaryWord,pure,show 4-j = i by omega]]
    exact zrate _ _ _ (by decide) (by omega)
  have hx := test hs (closed a) hD hA hz (by rw [mon_card];omega) hu hb
  rw [ht] at hx
  linear_combination hx

theorem five (ha : Admissible H) (h : Profile H 3 4) (hc : coeff H 4 = 1) :
    ModalityAtLeast H 2 := by
  apply Tangent.lower (S := fun a ↦ one H (branchZ H a) 2 (onZ a))
    (domain_set 2) (fun a hd ↦ (runZ ha h hc hd).valid)
  · unfold one branchZ
    apply Tangent.vary (fun _ hk he ↦ listing h (radial_poly 3) hk he)
    · exact fun _ _ ↦ .const _ _
    intro _ w
    simp only [onZ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (PolyOn.const _ _).add ((PolyOn.coord id _).mul (.const _ _))
  intro a hd D hD A hA
  have hs := runZ ha h hc hd
  obtain ⟨hn,-⟩ := locks (fitZ h hd) (by decide) hs hD hA
  have hr := close hD (deck_flat (by decide) hs hA) (fun i hi ↦ hn _ (by omega))
  intro i
  fin_cases i
  · simpa only [(mark a).2.2.2.1] using hr.fixed (hn _ le_rfl)
  have h0 := compareZ hs hr hD hA (show 4+0 = 4 by rfl)
  have h4 := compareZ hs hr hD hA (show 0+4 = 4 by rfl)
  norm_num [onZ,point,atDeg,mon,ev,dot,map_add,hD.one] at h0 h4
  change D (a 1) = 0
  linear_combination h4 - a 1*(h0-h4)
end HilbertModality.Rows.Tangent.Strand.Panel.Solo
