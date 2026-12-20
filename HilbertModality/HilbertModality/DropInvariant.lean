import HilbertModality.DropChange
import HilbertModality.Finiteness

noncomputable section
namespace HilbertModality.Drop
variable {d e k : ℕ} {B : Frame e k d} {D W : Vec d}

theorem dkill (c : ℂ) (hD : D ∈ grid B (e-2) (k-2)) (hw : W ∈ grid B 1 1)
    (h : Fits e k) : law B c D W = 0 := by
  have := h.lt
  have hv := grid_mul B c hD hw (.inr le_rfl)
  rwa [last B (by omega) (by omega),Submodule.mem_bot] at hv

theorem readZ (h : Fits e k) :
    ∃ L : Vec d →ₗ[ℂ] ℂ, L (zzVec B) = 1 ∧ L (Xtop B) = 0 ∧ L (R B) = 1 := by
  have := h.lo
  obtain ⟨L,hl,hl'⟩ := mread B (by omega : k-1 < k)
  have hx := hl' (Xtop B) (pmem B (by omega))
  change L (R B) = 1 at hl
  exact ⟨L,by unfold zzVec;split <;> simp [hl,hx],hx,hl⟩

variable {c c' : ℂ} (h : Fits e k)
    {g : Vec d ≃ₗ[ℂ] Vec d}
    (hg : ∀ u v, g (law B c u v) = law B c' (g u) (g v))
include h hg

theorem zsquare {f : ℂ} (hD : D ∈ grid B (e-2) (k-2)) (hz : g (Z B) = f • Z B + D) :
    g (zzVec B) = f^2 • zzVec B ∧ f ≠ 0 := by
  have := h.lt
  have := h.lo
  have h₁ := zkill B c' hD (by omega)
  have h₂ := (comm _ _ _ _).trans h₁
  have h₃ := dkill c' hD (anti B (by omega) (by omega) hD) h
  have he := hg (Z B) (Z B)
  rw [zz,hz] at he
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    h₁,h₂,h₃,zz,smul_smul,smul_zero,add_zero] at he
  refine ⟨by simpa [sq] using he,fun hf ↦ ?_⟩
  rw [hf,zero_mul,zero_smul,map_eq_zero_iff _ g.injective] at he
  obtain ⟨L,hl,_⟩ := readZ (B := B) h
  rw [he,map_zero] at hl
  exact zero_ne_one hl

theorem cross {a f t b : ℂ} (hx : g (Xtop B) = a • Xtop B)
    (hD : D ∈ grid B (e-2) (k-2)) (hz : g (Z B) = f • Z B + D)
    (hw : W ∈ grid B (e-k) 1) (hy : g (Y B) = t • Z B + (b • Y B + W)) :
    t = 0 ∧ c*a = f*b*c' := by
  have := h.lt
  have := h.lo
  have hd := (comm _ _ _ _).trans (zkill B c' hD (by omega))
  have hd' := (comm _ _ _ _).trans (ykill B c' hD (by omega) (by omega))
  have hd'' := dkill c' hD (anti B (by omega) le_rfl hw) h
  have he := hg (Z B) (Y B)
  have hyz (l : ℂ) : law B l (Z B) (Y B) = l • Xtop B := by rw [Y,zm B l h,if_pos rfl]
  rw [hyz,map_smul,hx,hz,hy] at he
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    hd,hd',hd'',zz,hyz,zkill B c' hw le_rfl,smul_smul,smul_zero,add_zero,smul_add] at he
  obtain ⟨L,hl,hl',_⟩ := readZ (B := B) h
  have ht := congrArg L he
  have hf := (zsquare h hg hD hz).2
  have ht' : t = 0 := by simpa [hl,hl',hf] using ht.symm
  refine ⟨ht',?_⟩
  obtain ⟨J,hj,_⟩ := xread B (by omega)
  rw [mul_comm f b,mul_assoc]
  simpa [ht',hj,mul_assoc] using congrArg J he

end HilbertModality.Drop

/-! When the tail is short, the square of y detects each premature pure term. -/
namespace HilbertModality.Drop
section
variable {e k d i : ℕ} {B : Frame e k d} {c : ℂ} {b a : ℂ} {W : Vec d}

theorem raise (h : Fits e k) (hb : b ≠ 0) (hi : 1 ≤ i) (hk : i+1 < k)
    (ht : ¬2*k ≤ e+1) (hw : W ∈ grid B i 1)
    (he : law B c (b • Y B + W) (b • Y B + W) = a • Xtop B) :
    W ∈ grid B (i+1) 1 := by
  obtain ⟨L,hl,hl'⟩ := mread B hk
  have hx := hl' (Xtop B) (pmem B (by omega))
  have hww := grid_mul B c hw hw (.inl le_rfl)
  have hw' := hl' _ (anti B (by omega) (by omega) hww)
  have hy : law B c (Y B) (Y B) = Xtop B := by rw [Y,mm B c h,if_pos rfl,yyVec,if_neg ht]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,hy,comm B c W (Y B)] at he
  have he' := congrArg L he
  simp only [map_add,map_smul,hx,hw',smul_eq_mul] at he'
  have hz : L (law B c (Y B) W) = 0 := by
    apply (mul_eq_zero.mp (show b * L (law B c (Y B) W) = 0 by
      linear_combination he' / 2)).resolve_left hb
  obtain ⟨p,V,hv,rfl⟩ := peelP B hw
  have hyV := grid_mul B c (show Y B ∈ grid B k 0 from mmem B le_rfl) hv (.inr le_rfl)
  have hlv := hl' _ (anti B (by omega) (by omega) hyV)
  have hyp : law B c (Y B) (P B i) = M B (i+1) := by rw [Y,mp B c h,zero_add]
  rw [map_add,map_smul,hyp,map_add,map_smul,hl,hlv,smul_eq_mul,mul_one,add_zero] at hz
  rwa [hz,zero_smul,zero_add]

theorem improve (h : Fits e k) (hb : b ≠ 0) (ht : ¬2*k ≤ e+1)
    (hw : W ∈ grid B (e-k) 1)
    (he : law B c (b • Y B + W) (b • Y B + W) = a • Xtop B) :
    W ∈ grid B (k-1) 1 := by
  have := h.lt
  suffices ∀ n : ℕ, n < k → W ∈ grid B n 1 from this (k-1) (by have := h.lo;omega)
  intro n
  induction n with
  | zero => exact fun _ ↦ anti B (by omega) le_rfl hw
  | succ n ih =>
    intro hn
    by_cases hi : n = 0
    · exact anti B (by omega) le_rfl hw
    exact raise h hb (by omega) hn ht (ih (by omega)) he

end

section
variable {e k d i j : ℕ} {B : Frame e k d} {c c' : ℂ} (h : Fits e k)
    {g : Vec d ≃ₗ[ℂ] Vec d}
    (hg : ∀ u v, g (law B c u v) = law B c' (g u) (g v))
include h hg

variable {b a : ℂ} {W : Vec d}

theorem bne (hw : W ∈ grid B (e-k) 1) (hy : g (Y B) = b • Y B + W) : b ≠ 0 := by
  intro hz
  rw [hz,zero_smul,zero_add] at hy
  have := h.lt
  have := h.lo
  have hy' : g (Y B) ∈ grid B 1 1 := hy.symm ▸ anti B (by omega) le_rfl hw
  rw [← image h hg le_rfl] at hy'
  obtain ⟨v,hv,hv'⟩ := hy'
  have he : v = Y B := g.injective hv'
  subst v
  obtain ⟨L,hl,hl'⟩ := mread B (by omega : 0 < k)
  exact zero_ne_one ((hl' _ (anti B (by omega) le_rfl hv)).symm.trans hl)

theorem shortR (hw : W ∈ grid B (k-1) 1) (hy : g (Y B) = b • Y B + W)
    (ht : ¬2*k ≤ e+1) : g (R B) ∈ grid B e 0 := by
  have := h.lo
  have hp := preserve h hg (by omega : 1 ≤ k-2) (pmem B le_rfl)
  have hym : g (Y B) ∈ grid B (k-1) 0 := by
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mmem B le_rfl))
      (anti B le_rfl (by omega) hw)
  have hm := grid_mul B c' hp hym (.inl (by omega))
  rw [← hg,Y,pm B c h,show k-2+0+1=k-1 by omega] at hm
  exact anti B (by omega) (by omega) hm

theorem longY (hw : W ∈ grid B (e-k) 1) (hy : g (Y B) = b • Y B + W)
    (ht : 2*k ≤ e+1) : g (R B + Xtop B) = b^2 • (R B + Xtop B) := by
  have hyw := ykill B c' hw (by omega) le_rfl
  have hwy := (comm _ _ _ _).trans hyw
  have hww := grid_mul B c' hw hw (.inl le_rfl)
  rw [last B (by omega) (by omega),Submodule.mem_bot] at hww
  have he := hg (Y B) (Y B)
  have hyy (l : ℂ) : law B l (Y B) (Y B) = R B + Xtop B := by
    rw [Y,mm B l h,if_pos rfl,yyVec,if_pos ht]
  rw [hyy,hy] at he
  simpa only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    hyw,hwy,hww,hyy,smul_smul,smul_zero,add_zero,sq] using he

theorem shortY (hx : g (Xtop B) = a • Xtop B)
    (hw : W ∈ grid B (e-k) 1) (hy : g (Y B) = b • Y B + W)
    (ht : ¬2*k ≤ e+1) : a = b^2 ∧ g (R B) ∈ grid B e 0 := by
  have he := (hg (Y B) (Y B)).symm
  rw [hy,Y,mm B c h,if_pos rfl,yyVec,if_neg ht,hx] at he
  have hw' := improve h (bne h hg hw hy) ht hw he
  have hyw := ykill B c' hw' (by omega) le_rfl
  have hwy := (comm _ _ _ _).trans hyw
  have hww := grid_mul B c' hw' hw' (.inl le_rfl)
  rw [last B (by omega) (by omega),Submodule.mem_bot] at hww
  refine ⟨?_,shortR h hg hw' hy ht⟩
  change law B c' (b • Y B + W) (b • Y B + W) = _ at he
  have hyy : law B c' (Y B) (Y B) = Xtop B := by rw [Y,mm B c' h,if_pos rfl,yyVec,if_neg ht]
  obtain ⟨L,hl,_⟩ := xread B (by have := h.lt;omega)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    hyw,hwy,hww,hyy,smul_smul,smul_zero,add_zero] at he
  simpa [hl,sq] using congrArg L he.symm

end

variable {d e k : ℕ} {B : Frame e k d} {c c' : ℂ}

/-- The two terminal products force the same scale on both squares.
The mixed product then recovers the square of the parameter. -/
theorem invariant (h : Fits e k) (ho : law B c' ∈ lawOrbit (law B c)) : c^2 = c'^2 := by
  obtain ⟨g,hg⟩ := ho
  obtain ⟨a,hx,ha⟩ := changeX h hg
  obtain ⟨f,D,hD,hz⟩ := changeZ h hg
  obtain ⟨t,b,W,hw,hy⟩ := changeY h hg
  obtain ⟨ht,hc⟩ := cross h hg hx hD hz hw hy
  rw [ht,zero_smul,zero_add] at hy
  have hs := (zsquare h hg hD hz).1
  obtain ⟨L,hl,hl'⟩ := xread B (by have := h.lt;omega)
  have hr := hl' (R B) (mmem B (by omega))
  have hab : a = b^2 ∧ a = f^2 := by
    by_cases hh : 2*k ≤ e+1
    · rw [zzVec,if_pos hh] at hs
      have he := longY h hg hw hy hh
      rw [map_add,hs,hx] at he
      obtain ⟨J,_,hj,hj'⟩ := readZ (B := B) h
      have hb : a = b^2 := by simpa [hl,hr] using congrArg L he
      exact ⟨hb,hb.trans (by simpa [hj,hj'] using congrArg J he.symm)⟩
    · obtain ⟨hb,hr'⟩ := shortY h hg hx hw hy hh
      rw [zzVec,if_neg hh,map_add,hx] at hs
      exact ⟨hb,by simpa [hl,hr,hl' _ hr'] using congrArg L hs⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  calc
    c^2 * a^2 = (c*a)^2 := (mul_pow _ _ _).symm
    _ = f^2 * b^2 * c'^2 := by rw [hc,mul_pow,mul_pow]
    _ = c'^2 * a^2 := by rw [← hab.1,← hab.2]; ring
end HilbertModality.Drop

/-! The positive ternary tails have infinitely many orbits. -/
namespace HilbertModality.Drop
open Module

theorem lower {k s : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s) : ModalityAtLeast (narrow k s) 1 := by
  have h : Fits (k+s) k := ⟨hk,by omega⟩
  have hd : Fintype.card (Fin (radicalDim (narrow k s))) = Fintype.card (Words (k+s) k) := by
    simp [Words,radicalDim,narrow,block,List.sum_replicate]
    omega
  let B : Frame (k+s) k (radicalDim (narrow k s)) :=
    (Pi.basisFun ℂ (Fin (radicalDim (narrow k s)))).reindex (Fintype.equivOfCardEq hd)
  by_contra hn
  obtain ⟨S,hS,_,hc⟩ := (finitelyManyClasses_iff_finiteLawOrbits _).mp
    ((finitelyManyClasses_iff_not_one _).mpr hn)
  have hfam (n : ℕ) : ∃ y : S, law B (n:ℂ) ∈ lawOrbit y.val := by
    obtain ⟨y,hy,hy'⟩ := hc _ (mem_X (n:ℂ) B h)
    exact ⟨⟨y,hy⟩,hy'⟩
  choose f hrep using hfam
  have hi : Function.Injective f := by
    intro n m he
    have hn := hrep n
    rw [he] at hn
    have he' := invariant h (lawOrbit_trans (lawOrbit_symm hn) (hrep m))
    have heq : n^2 = m^2 := by exact_mod_cast he'
    nlinarith
  exact Set.infinite_univ (α := ℕ) (Set.finite_univ_iff.mpr
    (by haveI := hS.to_subtype; exact Finite.of_injective f hi))

end HilbertModality.Drop
