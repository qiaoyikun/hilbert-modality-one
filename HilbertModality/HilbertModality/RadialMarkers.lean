import HilbertModality.MixedPanelTests

/-! A single mixed correction marks the binary evaluations in the last full layer. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {r n : ℕ} {i : ℕ} {D : ℂ →+ ℂ} {p : ℕ → Point} {F : ℕ → Row} {b : ℕ}
variable {A : Change} {x : ℕ → ℂ} {a : Vec 2} {q : ℕ} {G : ℕ → Row} {w : ℕ → ℂ}

def pencil (u v : ℕ → ℂ) (i : ℕ) := cross (u i) (v i)

theorem pencil_fits (hp : Profile H r q) (hr : 2 < r)
    (hx : Function.Injective (fun i : Fin (r+1) ↦ x i.val)) (u v) :
    Fits H r q x (pencil u v) :=
  ⟨hp,hx,fun _ _ a ha ↦ (crossBox _ _).supp _ (by omega),
    fun _ _ _ hj ↦ (crossBox _ _).supp _ (by rw [binary_card hj];omega),
    fun _ _ _ ↦ cross_step hp _ _ _⟩

theorem crossEntry (u v : ℂ) :
    cross u v (mon 1 0 1) = u ∧ cross u v (mon 0 1 1) = v := by
  simp (config := { decide := true }) [cross,mon,pure,delta]

theorem pair (hr : 2 < r) (s u v : ℂ) :
    (point (dot s) r + cross u v) (mon 1 0 1) = u ∧
    (point (dot s) r + cross u v) (mon 0 1 1) = v := by
  rw [Pi.add_apply,Pi.add_apply,point_support _ _ _ (by rw [mon_card];omega),
    point_support _ _ _ (by rw [mon_card];omega),zero_add,zero_add]
  exact crossEntry _ _

def eval (A : Change) (r : ℕ) (s : ℂ) := A 2 (point (dot s) (r-1))

theorem measure {u v : ℕ → ℂ} (h : Fits H r q x (pencil u v)) (hr : 2 < r)
    (hs : Branch H (deck H r q x (pencil u v)) r b p F)
    (hA : Moves (rays H (deck H r q x (pencil u v)) r p F) A D) (hi : i ≤ r) :
    ∃ c : Vec (r+1), Moments A D x r i c ∧
      -eval A r (x i) + (D (u i) - ((lin A 0 0+lin A 2 2)*u i + lin A 0 1*v i)) =
        ∑ j, c j * u j.val ∧
      -x i * eval A r (x i) + (D (v i) - ((lin A 1 1+lin A 2 2)*v i + lin A 1 0*u i)) =
        ∑ j, c j * v j.val := by
  obtain ⟨c,hc,he⟩ := watch h hs hA hi (fun j hj ↦
    short _ _ (fun w hw ↦ (crossBox _ _).supp w hw.ne') hr hj)
  refine ⟨c,hc,?_⟩
  have h0 := he _ (by decide) (showX r q)
  have h1 := he _ (by decide) (showY r q)
  have hp := pointPair A D (x i) (by omega : 0 < r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hp
  obtain ⟨hx,hy,-⟩ := ratePair A D (u i) (v i)
  simp only [leaf,pencil,rate_add,hp.1,hp.2,hx,hy,fun s u v ↦ (pair hr s u v).1,
    fun s u v ↦ (pair hr s u v).2] at h0 h1
  exact ⟨h0,h1⟩

def spot (r : ℕ) (s : ℂ) (i : ℕ) : ℂ := if i = r then s else 0

def radial (r : ℕ) (x : ℕ → ℂ) := pencil (spot r 1) (spot r (x r))

theorem last_sum (r : ℕ) (s : ℂ) (c : Vec (r+1)) :
    ∑ j, c j * spot r s j.val = c (Fin.last r) * s := by
  rw [Fin.sum_univ_castSucc,Finset.sum_eq_zero]
  · simp [spot]
  intro i _
  simp [spot,i.isLt.ne]

theorem eval_zero (hx : Function.Injective (fun i : Fin (r+1) ↦ x i.val))
    (hr : 0 < r) (he : ∀ i, i < r → eval A r (x i) = 0) (s : ℂ) :
    eval A r s = 0 := by
  have hi : Function.Injective (fun i : Fin (r-1+1) ↦ x i.val) :=
    hx.comp (Fin.castLE_injective (by omega))
  have hh : Submodule.span ℂ (points (dot ∘ x) (r-1) (r-1+1)) ≤ LinearMap.ker (A 2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he i (by omega)
  exact hh (interpolate hi (point_support _ _) ((active _).bound _))

theorem locks (h : Fits H r q x (radial r x)) (hr : 2 < r)
    (hs : Branch H (deck H r q x (radial r x)) r b p F)
    (hD : Leibniz D) (hA : Moves (rays H (deck H r q x (radial r x)) r p F) A D) :
    (∀ i, i ≤ r → normal A D (x i) = 0) ∧
      -(lin A 0 0+lin A 2 2+lin A 0 1*x r) =
        -((r:ℂ)*(lin A 0 0+x r*lin A 0 1)) := by
  have ht (i) (hi : i < r) : normal A D (x i) = 0 ∧ eval A r (x i) = 0 := by
    obtain ⟨c,hc,hu,hv⟩ := measure h hr hs hA hi.le
    rw [last_sum] at hu hv
    simp [spot,hi.ne] at hu hv
    have hl : (Fin.last r) ≠ (⟨i,by omega⟩ : Fin (r+1)) := by simp [Fin.ext_iff,hi.ne']
    have hg := h.distinct.ne hl
    have hn : x r - x i ≠ 0 := sub_ne_zero.mpr hg
    have hz : c (Fin.last r) = 0 := by
      apply (mul_eq_zero.mp (show (x r - x i)*c (Fin.last r) = 0 from ?_)).resolve_left hn
      linear_combination x i*hu - hv
    exact ⟨pin hD h.distinct (by omega) ⟨i,by omega⟩ hc _ hl hz,by
      rw [hz] at hu;simpa using hu⟩
  have hz := eval_zero h.distinct (by omega) (fun i hi ↦ (ht i hi).2) (x r)
  obtain ⟨c,hc,hu,hv⟩ := measure h hr hs hA (le_refl r)
  rw [last_sum] at hu hv
  simp [spot,hD.one,hz] at hu hv
  have hn : normal A D (x r) = 0 := by
    unfold normal
    linear_combination hv - x r*hu
  refine ⟨fun i hi ↦ ?_,?_⟩
  · rcases hi.eq_or_lt with rfl|hi
    · exact hn
    exact (ht _ hi).1
  have hm := mass hD h.distinct (by omega) (Fin.last r) hc hn (spot r 1)
  rw [last_sum] at hm
  simpa [spot,hu] using hm

def label (q : ℕ) (w : ℕ → ℂ) (i : ℕ) := w i • point (axis 2) q

theorem labels (h : Fits H r q x G) (ha : Admissible H) (hq : q ≤ r+1)
    (hc : coeff H (r+1) = b) (hb : b ≤ r+1) (hg : ∀ i, i < b → G i = 0)
    (w : ℕ → ℂ) :
    Branch H (deck H r q x G) r b (dot ∘ x) (label q w) := by
  have hl := h.shape.pow
  refine h.branch ha hc hb hg (fun _ _ k _ j _ ↦ by
    simp [label,zpower (by omega : 0 < q)]) ?_ ?_
  · intro i _ a he
    simp [label,point_support _ q a (by omega)]
  intro i _ j
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [label,map_smul,point_shift _ (by omega : 0 < q)]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  apply incl (by omega : 0 < q) (by omega)
  apply Submodule.subset_span
  rcases (show q ≤ r by omega).eq_or_lt with rfl|ht
  · rw [topRow];exact z_mem (by omega)
  rw [lowRow ht];exact h.shape.extra (by omega) ht.le (by omega)

theorem label_test {u v : ℕ → ℂ} (h : Fits H r q x (pencil u v)) (hr : 2 < r)
    (hs : Branch H (deck H r q x (pencil u v)) r b (dot ∘ x) (label q w))
    (hD : Leibniz D)
    (hA : Moves (rays H (deck H r q x (pencil u v)) r (dot ∘ x) (label q w)) A D)
    (hi : i < b) :
    normal A D (x i) = 0 ∧
    D (w i) = (q*lin A 2 2-height H i*(lin A 0 0+x i*lin A 0 1))*w i := by
  have hx : Function.Injective (fun i : Fin b ↦ x i.val) :=
    h.distinct.comp (Fin.castLE_injective hs.small)
  have hq := h.shape.pow
  obtain ⟨hn,g,hg,he⟩ := end_test hs
    (fun _ _ _ _ _ _ ↦ by simp [label,zpower (by omega : 0 < q)]) hx hD hA hi
    (fun k hk t ht ↦ by
      rw [label,scale _ hD,zrate _ _ _ (by omega) ht,zpower (by omega)]
      simp)
  have hu := he (pure 2 q) (by rw [pure_card];omega)
    (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  have hz (j) (_hj : j ≤ r) : pencil u v j (pure 2 q) = 0 := by
    by_cases hh : q = 2
    · subst q
      simp (config := { decide := true }) [pencil,cross,mon,pure,delta]
    exact (crossBox _ _).supp _ (by rw [pure_card];omega)
  rw [vanishes h.shape hr hz hg,rate_add,blindZ _ _ _ _ hq,label,rateZ _ hD hq,
    Pi.smul_apply,point_axis] at hu
  simp only [delta,if_true,smul_eq_mul,mul_one,zero_add,weight] at hu
  exact ⟨hn,by linear_combination hu⟩

theorem radial_zero (hi : i < r) : radial r x i = 0 := by
  simp [radial,pencil,spot,cross,hi.ne]

theorem radial_poly (r i : ℕ) (w) :
    PolyOn id (fun a : Vec 2 ↦ radial r (nodes a) i w) := by
  simp only [radial,pencil,spot,cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · exact (PolyOn.const _ _).add ((polynomial r).mul (.const _ _))
  exact .const _ _
end HilbertModality.Rows.Tangent.Strand.Panel
