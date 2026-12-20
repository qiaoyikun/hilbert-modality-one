import HilbertModality.MixedStem

/-! Three quadratic and three cubic outputs with an arbitrary admissible tail. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Fork
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {D : ℂ →+ ℂ} {A : Change} {a : Vec 2} {v w : ℕ → ℂ}

def tips (v w : ℕ → ℂ) (i : ℕ) := jet 2 0 (v i) (w i)

theorem away (v w : ℕ → ℂ) : Away 2 3 (tips v w) :=
  fun _ _ _ hk _ hj ↦ jzero (by decide) _ _ _ hk hj

theorem setup (ha : Admissible H) (h : Profile H 2 2) (hc : coeff H 3 = 3)
    (hd : a ∈ domain 2) (v w : ℕ → ℂ) :
    Branch H (core H) 2 3 (dot ∘ nodes a) (tips v w) := by
  refine ⟨ha,by decide,hc,le_rfl,lowerLayers h.layers,?_,?_,?_,?_⟩
  · intro i _
    exact incl (by decide : 0 < 2) le_rfl
      (in_box (plane _ _) (point_support _ _) ((active _).bound _))
  · exact fun i _ j ↦ jet_step h (by decide) _ _ _ _
  · intro i _ t ht
    simp [tips,jet,(crossBox _ _).supp t (by omega),point_support _ 2 t (by omega)]
  intro k hk _
  have hm := (tail ha (by decide : 0 < 3) hc.le hk).trans hc.le
  exact full (unique hd (by decide)) (away _ _) hk hm (by omega)

theorem test (h : Profile H 2 2) (hd : a ∈ domain 2)
    (hs : Branch H (core H) 2 3 (dot ∘ nodes a) (tips v w))
    (hD : Leibniz D) (hA : Moves (rays H (core H) 2 (dot ∘ nodes a) (tips v w)) A D) :
    ∀ i, i < 3 →
      D (w i) = (2*lin A 2 2-height H i*lin A 0 0)*w i ∧
      D (v i) = (lin A 0 0+lin A 2 2-height H i*lin A 0 0)*v i +
        (lin A 1 2 - nodes a i*lin A 0 2)*w i := by
  have ht (i) (hi : i < 3) :=
    end_test hs (away _ _) (unique hd (by decide)) hD hA hi
      (fun _ hk _ hj ↦ jrate A hD (by decide) _ _ _ hk hj)
  have hr := close hD (flat hs.valid hA (by simp [rays])) (fun i hi ↦ (ht _ hi).1)
  intro i hi
  obtain ⟨u,hu,he⟩ := (ht _ hi).2
  have h0 := he (mon 1 0 1) (by decide) (.inl le_rfl)
  have h1 := he (mon 0 1 1) (by decide) (.inl le_rfl)
  have h2 := he (pure 2 2) (by decide) (.inl le_rfl)
  obtain ⟨ex,ey,ez⟩ := jetEntries (v i) (w i)
  obtain ⟨cx,cy,cz⟩ := ratePair A D 0 (v i)
  obtain ⟨sx,sy⟩ := squarePair A hD (w i)
  have hl := hs.level hi
  have hp : 0 < height H i - 1 := by omega
  have t := pointPair A D (nodes a i) hp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ height H i)] at t
  simp only [tips,rate_add,hr.weight,ex,ey,ez,absent h hu,
    core_zero (w := mon 1 0 1) (by decide) (by decide) hu,
    core_zero (w := mon 0 1 1) (by decide) (by decide) hu,t.1,t.2,blindZ _ _ _ _ le_rfl]
    at h0 h1 h2
  simp only [jet,rate_add,cx,cy,cz,sx,sy,rateZ _ hD le_rfl,map_zero,hr.xy,hr.x,hr.y,
    hr.yy] at h0 h1 h2
  constructor
  · push_cast at h2
    linear_combination h2
  linear_combination h1 - nodes a i*h0

def mixed (H : HF) (a : Vec 2) (i : ℕ) :=
  if i = 1 ∧ height H 0 ≠ height H 2 then a 1 else 0
def square (H : HF) (a : Vec 2) (i : ℕ) :=
  if i = 1 then a 0 else if i = 2 ∧ height H 0 = height H 2 then a 1 else 1

theorem points_poly (i j : ℕ) : PolyOn id (fun a : Vec 2 ↦ (dot ∘ nodes a) i j) := by
  simp only [Function.comp_apply,dot]
  split
  · exact (polynomial _).pow _
  exact .const _ _

theorem lower (ha : Admissible H) (hn : embDim H = 3)
    (h2 : coeff H 2 = 3) (h3 : coeff H 3 = 3) : ModalityAtLeast H 2 := by
  have hh : Profile H 2 2 := by
    refine ⟨le_rfl,le_rfl,?_⟩
    intro k hk hr
    interval_cases k
    · exact hn
    exact h2
  have hs (a) (hd : a ∈ domain 2) := setup ha hh h3 hd (mixed H a) (square H a)
  apply Tangent.lower (domain_set 2) (fun a hd ↦ (hs a hd).valid)
  · apply Tangent.vary _ points_poly
    · intro i w
      simp only [tips,jet,cross,mixed,square,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      split_ifs
      all_goals
        repeat' first
          | apply PolyOn.const
          | apply PolyOn.coord
          | apply PolyOn.add
          | apply PolyOn.mul
    intro k hk he
    exact Listable.of_const (hh.layers.size _ hk he) (fun _ _ ↦ rfl)
  intro a hd D hD A hA
  have hl := hs a hd
  have he := test hh hd hl hD hA
  have e0 := he 0 (by decide)
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  obtain ⟨t0,t1,t2,-⟩ := mark a
  by_cases h : height H 0 = height H 2
  · have hu := le_height (show 0 < coeff H (height H 1) from
      Nat.zero_lt_of_lt (hl.index (by decide : 1 < 3)))
    have hv := le_height (show 1 < coeff H (height H 2) from
      lt_trans (by decide : 1 < 2) (hl.index (by decide : 2 < 3)))
    have hw : height H 1 = height H 2 := by omega
    norm_num [mixed,square,h,hw,t0,hD.one] at e0 e1 e2
    intro i
    fin_cases i
    · simpa [e0.1.symm] using e1.1
    simpa [e0.1.symm] using e2.1
  norm_num [mixed,square,h,hD.one,t0,t1,t2] at e0 e1 e2
  have hx : lin A 0 0 = 0 := by
    have ht : ((height H 0:ℂ)-height H 2)*lin A 0 0 = 0 := by
      linear_combination e0.1 - e2.1
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))
  have hz : lin A 2 2 = 0 := by
    rw [hx] at e0
    linear_combination -e0.1/2
  have hy : lin A 0 2 = 0 := by linear_combination (e2.2-e0.2)/4
  intro i
  fin_cases i
  · simpa [hx,hz] using e1.1
  simpa [hx,hz,hy,e0.2.symm] using e1.2
end HilbertModality.Rows.Tangent.Strand.Fork
