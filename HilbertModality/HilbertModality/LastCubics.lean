import HilbertModality.RadialMarkers
import HilbertModality.FrameTwoBounds

/-! The two short Hilbert functions ending in four cubic outputs. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel.Cubic
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {n : ℕ} {i : ℕ} {D : ℂ →+ ℂ} {p : ℕ → Point} {F : ℕ → Row} {b : ℕ}
variable {A : Change} {a : Vec 2} {q : ℕ} {v : ℕ → ℂ}

def ink (q : ℕ) (v : ℕ → ℂ) (i : ℕ) := jet q 0 (v i) (spot 3 1 i)

theorem fits (h : Profile H 3 q) (hq : q ≤ 3) (hd : a ∈ domain 2) (v : ℕ → ℂ) :
    Fits H 3 q (nodes a) (ink q v) := by
  have hl := h.pow
  refine ⟨h,unique hd (by decide),?_,fun _ _ _ hj ↦ jzero hl _ _ _ (by decide) hj,?_⟩
  · intro i _ w hw
    simp [ink,jet,(crossBox _ _).supp w (by omega),point_support _ q w (by omega)]
  intro i _ l
  rw [ink,jet,map_add,map_smul]
  apply Submodule.add_mem _ (cross_step h _ _ l)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [point_shift _ (by omega : 0 < q)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (incl (by omega : 0 < q) (by omega)
      (Submodule.subset_span (h.extra (by omega) (by omega) (by omega)))))

theorem value (hq : 2 ≤ q) (v x i) :
    leaf 3 x (ink q v) i (pure 2 q) = spot 3 1 i := by
  have hx : point (dot (x i)) 3 (pure 2 q) = 0 :=
    (active _).bound _ _ fun h ↦ lt_irrefl 2
      (h _ (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  have hc : cross 0 (v i) (pure 2 q) = 0 := by
    rcases hq.eq_or_lt with rfl|hh
    · simp (config := { decide := true }) [cross,mon,pure,delta]
    exact (crossBox _ _).supp _ (by rw [pure_card];omega)
  simp [leaf,ink,jet,hx,hc,point_axis,delta]

theorem before (hi : i < 3) (v x q) :
    leaf 3 x (ink q v) i = point (dot (x i)) 3 + cross 0 (v i) := by
  simp [leaf,ink,jet,spot,hi.ne]

theorem rateInk (hD : Leibniz D) (hf : Flat A) (hq : 2 ≤ q) (x v i) :
    rate A D (leaf 3 x (ink q v) i) (pure 2 q) = -(q*lin A 2 2*spot 3 1 i) := by
  have hz : rate A D (cross 0 (v i)) (pure 2 q) = 0 := by
    rcases hq.eq_or_lt with rfl|hh
    · rw [(ratePair _ _ _ _).2.2];simp [hf.y]
    rw [rate,(crossBox _ _).supp _ (by rw [pure_card];omega),map_zero,vanish]
    · simp
    intro u hu
    rw [pure_card] at hu
    exact (crossBox _ _).supp _ (by omega)
  rw [leaf,rate_add,blindZ _ _ _ _ hq,ink,jet,rate_add,hz,rateZ _ hD hq]
  by_cases hi : i = 3 <;> simp [spot,hi,hD.one]

theorem rig (h : Fits H 3 q (nodes a) (ink q v))
    (hs : Branch H (deck H 3 q (nodes a) (ink q v)) 3 b p F)
    (hD : Leibniz D)
    (hA : Moves (rays H (deck H 3 q (nodes a) (ink q v)) 3 p F) A D) :
    Round A ∧ (∀ i, i < 3 → D (v i) = (lin A 2 2-2*lin A 0 0)*v i) ∧
      (D (a 0) = 0 → q*lin A 2 2 = 3*lin A 0 0) := by
  have hf := deck_flat (by decide) hs hA
  have hq := h.shape.pow
  have ht (i) (hi : i ≤ 3) := watch h hs hA hi
    (fun j hj ↦ jrate _ hD hq _ _ _ (by decide) hj)
  have hn (i) (hi : i < 3) : normal A D (nodes a i) = 0 := by
    obtain ⟨c,hc,he⟩ := ht i hi.le
    have hu := he _ (by rw [pure_card];omega) (showZ 3 (show 0 < q by omega))
    simp only [rateInk hD hf hq,value hq,last_sum] at hu
    simp [spot,hi.ne] at hu
    exact pin hD h.distinct (by decide) (⟨i,by omega⟩ : Fin 4) hc (Fin.last 3)
      (by simp [Fin.ext_iff,hi.ne']) hu.symm
  have hr := close hD hf hn
  refine ⟨hr,?_,?_⟩
  · intro i hi
    obtain ⟨c,hc,he⟩ := ht i hi.le
    have hm (w) (hw : 0 < Multiset.card w) (hv : Visible 3 q w) :=
      (he w hw hv).trans (mass hD h.distinct (by decide)
        (⟨i,by omega⟩ : Fin 4) hc (hn _ hi) (fun j ↦ leaf 3 (nodes a) (ink q v) j w))
    have ex := hm _ (by decide) (showX _ _)
    have ey := hm _ (by decide) (showY _ _)
    obtain ⟨hx,hy⟩ := pointPair A D (nodes a i) (by decide : 0 < 2)
    obtain ⟨cx,cy,-⟩ := ratePair A D 0 (v i)
    obtain ⟨px,py⟩ := pair (by decide : 2 < 3) (nodes a i) 0 (v i)
    simp only [before hi,rate_add,hx,hy,cx,cy,px,py,hr.xy,hr.yy,map_zero] at ex ey
    push_cast at ex ey
    linear_combination ey - nodes a i*ex
  intro hd
  have hu : normal A D (nodes a 3) = 0 := by
    simp [normal,(mark a).2.2.2.1,hd,hr.yy,hr.xy,hr.yx]
  obtain ⟨c,hc,he⟩ := ht 3 le_rfl
  have hz := he _ (by rw [pure_card];omega) (showZ 3 (show 0 < q by omega))
  simp only [rateInk hD hf hq,value hq] at hz
  rw [mass hD h.distinct (by decide) (Fin.last 3) hc hu (spot 3 1)] at hz
  simpa [spot,hr.xy] using hz

theorem poly {v : Vec 2 → ℕ → ℂ} (hv : ∀ i, PolyOn id (fun a ↦ v a i))
    (q i t) : PolyOn id (fun a ↦ ink q (v a) i t) := by
  simp only [ink,jet,cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((PolyOn.const _ _).add ((hv _).mul (.const _ _))).add (.const _ _)

theorem last (ha : Admissible H) (h : Profile H 3 q) (hq : q ≤ 3)
    (hc : coeff H 4 = 0) : ModalityAtLeast H 2 := by
  let v := FourPoints.entryM
  have hp (a) (hd : a ∈ domain 2) := fits h hq hd (v a)
  have hs (a) (hd : a ∈ domain 2) :=
    labels (hp a hd) ha (by omega) hc (by decide) (fun _ hi ↦ by omega) 0
  apply Tangent.lower (domain_set 2) (fun a hd ↦ (hs a hd).valid)
  · have hv (i) : PolyOn id (fun a ↦ v a i) := by
      simp only [v,FourPoints.entryM]
      split_ifs
      · exact .const _ _
      · exact PolyOn.coord id _
      exact PolyOn.coord id _
    exact Tangent.vary (fun _ hk he ↦ listing h (poly hv q) hk he) Fork.points_poly
      (fun _ _ ↦ .const _ _)
  intro a hd D hD A hA
  obtain ⟨_,he,-⟩ := rig (hp a hd) (hs a hd) hD hA
  have hz : lin A 2 2-2*lin A 0 0 = 0 := by
    simpa [v,FourPoints.entryM,hD.one] using (he 0 (by decide)).symm
  intro i
  fin_cases i
  · simpa [v,FourPoints.entryM,hz] using he 1 (by decide)
  simpa [v,FourPoints.entryM,hz] using he 2 (by decide)
end HilbertModality.Rows.Tangent.Strand.Panel.Cubic
