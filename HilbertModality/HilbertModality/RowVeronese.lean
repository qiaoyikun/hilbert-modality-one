import HilbertModality.RowAction

/-! Separation of any finite configuration by degree at least its size minus one. -/
noncomputable section
namespace HilbertModality.Rows
open TopLayer

section
variable {ι : Type} {p : ι → Point} {k q n : ℕ}

structure Distinct (p : ι → Point) : Prop where
  nonzero : ∀ i, p i ≠ 0
  apart : ∀ i j, i ≠ j → ∃ x y, p i x * p j y ≠ p i y * p j x

theorem Distinct.indep (h : Distinct p) (s : Finset ι) (hs : s.card ≤ k+1)
    (c : ι → ℂ) (he : ∀ a : W, a.card = k → ∑ i ∈ s, c i * ev (p i) a = 0)
    (i) (hi : i ∈ s) : c i = 0 := by
  classical
  have single (k : ℕ) (s : Finset ι) (c : ι → ℂ) (hi : i ∈ s) (hs : s.card ≤ 1)
      (he : ∀ a : W, a.card = k → ∑ j ∈ s, c j * ev (p j) a = 0) : c i = 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (h.nonzero i)
    change p i x ≠ 0 at hx
    have hz := he (pure x k) (pure_card _ _)
    rw [Finset.sum_eq_single_of_mem i hi,ev_pure] at hz
    · exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hx)
    intro j hj hn
    exact (hn (Finset.card_le_one.mp hs j hj i hi)).elim
  induction k generalizing s c with
  | zero => exact single _ _ _ hi hs he
  | succ k ih =>
    by_cases hm : s.card ≤ 1
    · exact single _ _ _ hi hm he
    obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) i
    obtain ⟨x,y,hxy⟩ := h.apart i j (Ne.symm hji)
    let t := fun l ↦ c l * (p l x * p j y - p l y * p j x)
    have ht : t i = 0 := by
      apply ih (s.erase j) (by rw [Finset.card_erase_of_mem hj];omega)
        t _ (Finset.mem_erase.mpr ⟨hji.symm,hi⟩)
      intro a ha
      rw [Finset.sum_erase_eq_sub hj,show t j = 0 by simp [t,mul_comm],zero_mul,sub_zero]
      have hx := he (x ::ₘ a) (by simp [ha])
      have hy := he (y ::ₘ a) (by simp [ha])
      rw [← show (∑ l ∈ s, c l * ev (p l) (x ::ₘ a)) * p j y -
        (∑ l ∈ s, c l * ev (p l) (y ::ₘ a)) * p j x = 0 by rw [hx,hy];ring,
        Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [ev_cons,ev_cons];unfold t;ring
    exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hxy)

variable [Fintype ι]
theorem full_of_coeff {f : ι → Row}
    (h : ∀ c : ι → ℂ, (∀ a : W, a.card = k → ∑ i, c i * f i a = 0) → ∀ i, c i = 0) :
    Full k f := by
  classical
  apply full_by_test
  intro L hL
  let c := fun i ↦ L (fun j ↦ if i = j then 1 else 0)
  have he (v : ι → ℂ) : L v = ∑ i, c i * v i := by
    conv_lhs => rw [pi_eq_sum_univ v,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
  have hc := h c fun a ha ↦ (he (fun i ↦ f i a)).symm.trans (hL _ ha)
  exact LinearMap.ext fun v ↦ by simp [he v,hc]

theorem Distinct.full (h : Distinct p) (hs : Fintype.card ι ≤ k+1) :
    Full k (fun i ↦ point (p i) k) := by
  apply full_of_coeff
  intro c he i
  apply h.indep Finset.univ hs c _ i (Finset.mem_univ _)
  intro a ha
  simpa only [point_at _ ha] using he _ ha

end

variable {ι : Type} [Fintype ι] {p : ι → Point} {k n : ℕ}
variable {H : HF} {R S : System} {B : Model H R} {C : Model H S}

theorem Full.zero_coeff {f : ι → Row} (h : Full k f)
    (c : ι → ℂ) (he : ∀ a : W, a.card = k → ∑ i, c i * f i a = 0) (i) : c i = 0 := by
  classical
  let L : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ j, c j • LinearMap.proj j
  have ht : ⊤ ≤ LinearMap.ker L := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa [L,LinearMap.sum_apply] using he a ha
  have hz := LinearMap.mem_ker.mp (ht (Submodule.mem_top (x := Pi.single i 1)))
  simpa [L,LinearMap.sum_apply,Pi.single_apply] using hz

theorem point_locus (h : Full k (fun i ↦ point (p i) k)) (hp : ∀ i, p i ≠ 0)
    {q : Point} (hq : q ≠ 0) {f : Row}
    (hf : f ∈ Submodule.span ℂ (Set.range fun i ↦ point (p i) (k+1)))
    (he : ∀ a : W, a.card = k+1 → ev q a = f a) :
    ∃ i, ∃ c : ℂ, c ≠ 0 ∧ q = c • p i := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c,rfl⟩ := hf
  have hh (a : W) (ha : a.card = k+1) : ev q a = ∑ i, c i * ev (p i) a := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point_at _ ha] using he _ ha
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hq
  change q b ≠ 0 at hb
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! hz
    have ht := hh (pure b (k+1)) (by simp)
    rw [ev_pure] at ht
    simp [hz,hb] at ht
  obtain ⟨i,hi⟩ := hn
  have ht (x y : ℕ) : p i x * q y = p i y * q x := by
    let t := fun j ↦ c j * (p j x * q y - p j y * q x)
    have hz : t i = 0 := by
      apply h.zero_coeff
      intro a ha
      have he := hh (x ::ₘ a) (by simp [ha])
      have he' := hh (y ::ₘ a) (by simp [ha])
      have h' : (∑ j, c j * ev (p j) (x ::ₘ a)) * q y -
          (∑ j, c j * ev (p j) (y ::ₘ a)) * q x = 0 := by
        rw [← he,← he',ev_cons,ev_cons];ring
      rw [← h',Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ev_cons,ev_cons,point_at _ ha];unfold t;ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (hp i)
  change p i x ≠ 0 at hx
  have hxb : p i b ≠ 0 := left_ne_zero_of_mul ((ht x b) ▸ mul_ne_zero hx hb)
  refine ⟨i,q b / p i b,div_ne_zero hb hxb,?_⟩
  funext y
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hxb,mul_comm,ht,mul_comm]

theorem Arrow.match_point {A : Subst n} {u : Arrow B C} (hu : u.Has A)
    (hr : Valid H R) (hs : S 1 = plain (Lex.box n 1)) (hb : B.letters n) (hc : C.letters n)
    (hp : R (k+1) = Set.range (fun i ↦ point (p i) (k+1)))
    (h : Full k (fun i ↦ point (p i) k)) (hn : ∀ i, p i ≠ 0)
    {q : Point} (ha : Active n q) (hq : q ≠ 0) (hm : point q (k+1) ∈ S (k+1)) :
    ∃ i, ∃ c : ℂ, c ≠ 0 ∧ act A q = c • p i := by
  obtain ⟨f,hf,he⟩ := u.transport hu hr (Nat.succ_pos k) (read (by omega) hm)
    (fun a ha ↦ point_support _ _ _ ha.ne')
  rw [hp] at hf
  exact point_locus h hn (Arrow.act_ne hu hb hc hs ha hq) hf
    fun a ha ↦ (pull_point A q ha).symm.trans (he _ ha)
end HilbertModality.Rows
