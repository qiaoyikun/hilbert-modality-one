import HilbertModality.Terminal.SymmetricPairs
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

section ShiftImage

/-! Rank sequences on the image of a shifted operator. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

def shift (T : End K U) (t : K) : End K U := T - t • 1

theorem shift_apply (T : End K U) (t : K) (x : U) :
    shift T t x = T x - t • x := rfl

def ranks (T : End K U) (t : K) (m : ℕ) :=
  finrank K (range (shift T t ^ m))

def part (T : End K U) (t : K) : End K (range (shift T t)) :=
  (shift T t).rangeRestrict.comp (range (shift T t)).subtype + t • 1

theorem part_apply (x : range (shift T t)) : (part T t x : U) = T x := by
  change shift T t x + t • (x : U) = _
  rw [shift_apply,sub_add_cancel]

theorem shifted_part (x : range (shift T t)) :
    shift (part T t) t x = (shift T t).rangeRestrict x := by
  apply Subtype.ext
  change (part T t x : U) - t • (x : U) = _
  rw [part_apply]
  rfl

theorem part_power (s : K) (m : ℕ) (x : range (shift T t)) :
    ((shift (part T t) s ^ m) x : U) = (shift T s ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,shift_apply,shift_apply]
    simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,part_apply,ih]

theorem part_same (T : End K U) (t : K) (m : ℕ) :
    ranks (part T t) t m = ranks T t (m+1) := by
  let A := shift T t
  have he : (range A).subtype.comp ((shift (part T t) t ^ m).comp A.rangeRestrict) =
      A^(m+1) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [pow_succ,End.mul_apply]
    exact part_power t m (A.rangeRestrict x)
  unfold ranks
  change _ = finrank K (range (A ^ (m+1)))
  rw [← he,range_comp,Submodule.finrank_map_subtype_eq,
    range_comp_of_range_eq_top _ A.range_rangeRestrict]

theorem ker_inside (T : End K U) (hs : s ≠ t) (m : ℕ) :
    ker (shift T s ^ m) ≤ range (shift T t) := by
  induction m with
  | zero =>
    intro x hx
    rw [mem_ker,pow_zero,End.one_apply] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  | succ m ih =>
    intro x hx
    rw [mem_ker,pow_succ,End.mul_apply] at hx
    have hi := (range (shift T t)).sub_mem (mem_range_self (shift T t) x)
      (ih (mem_ker.mpr hx))
    have he : shift T t x - shift T s x = (s-t) • x := by
      rw [shift_apply,shift_apply,sub_smul,sub_sub_sub_cancel_left]
    rw [he] at hi
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hs)).mp hi

theorem part_other (T : End K U) (hs : s ≠ t) (m : ℕ) :
    finrank K (ker (shift (part T t) s ^ m)) = finrank K (ker (shift T s ^ m)) := by
  have he : (ker (shift (part T t) s ^ m)).map (range (shift T t)).subtype =
      ker (shift T s ^ m) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_ker]
      change (shift T s ^ m) (y : U) = 0
      rw [← part_power s m y,show (shift (part T t) s ^ m) y = 0 from mem_ker.mp hy]
      rfl
    intro hx
    let y : range (shift T t) := ⟨x,ker_inside T hs m hx⟩
    refine ⟨y,mem_ker.mpr (Subtype.ext ?_),rfl⟩
    rw [part_power]
    exact mem_ker.mp hx
  rw [← he,Submodule.finrank_map_subtype_eq]

end TerminalGeometry.Operator

end

end ShiftImage

section RankReduction

/-! The finite rank test passes to the image at any eigenvalue. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

variable [FiniteDimensional K U] [FiniteDimensional K V]

structure SameRanks (T : End K U) (S : End K V) : Prop where
  dims : finrank K U = finrank K V
  test : ∀ (t : K) (m : ℕ), 1 ≤ m → m ≤ finrank K U → ranks T t m = ranks S t m

theorem SameRanks.nullities (h : SameRanks T S) (t : K)
    {m : ℕ} (hp : 1 ≤ m) (hm : m ≤ finrank K U) :
    finrank K (ker (shift T t ^ m)) = finrank K (ker (shift S t ^ m)) := by
  have he := h.test t m hp hm
  unfold ranks at he
  have h₁ := (shift T t ^ m).finrank_range_add_finrank_ker
  rw [he,h.dims,← (shift S t ^ m).finrank_range_add_finrank_ker] at h₁
  exact Nat.add_left_cancel h₁

theorem SameRanks.smaller (h : SameRanks T S)
    (ht : finrank K (range (shift T t)) < finrank K U) :
    SameRanks (part T t) (part S t) := by
  have hd : finrank K (range (shift T t)) = finrank K (range (shift S t)) := by
    simpa only [ranks,pow_one] using h.test t 1 le_rfl (by omega)
  refine ⟨hd,fun s m hp hm ↦ ?_⟩
  by_cases he : s = t
  · subst s
    rw [part_same,part_same]
    exact h.test _ _ (by omega) (by omega)
  have h₁ := (shift (part T t) s ^ m).finrank_range_add_finrank_ker
  have h₂ := (shift (part S t) s ^ m).finrank_range_add_finrank_ker
  rw [hd,← h₂,part_other T he,part_other S he,h.nullities s hp (hm.trans ht.le)] at h₁
  exact Nat.add_right_cancel h₁

theorem smaller_image [IsAlgClosed K] [Nontrivial U] (T : End K U) :
    ∃ t : K, finrank K (range (shift T t)) < finrank K U := by
  obtain ⟨t,ht⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  refine ⟨t,Submodule.finrank_lt ?_⟩
  intro hr
  have hi := LinearMap.injective_iff_surjective.mpr (range_eq_top.mp hr)
  exact hx.2 (hi (by rw [shift_apply,hx.apply_eq_smul,sub_self,map_zero]))

end TerminalGeometry.Operator

end

end RankReduction

section ImproveLift

/-! Extending a partial lifting and improving its image by a rank-one map. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.LinearLift

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : U →ₗ[K] W} {B : V →ₗ[K] W} {M : Submodule K U} {j : M →ₗ[K] V}
variable {f : U →ₗ[K] V}

structure Lifts (A : U →ₗ[K] W) (B : V →ₗ[K] W) {M : Submodule K U}
    (j : M →ₗ[K] V) (f : U →ₗ[K] V) : Prop where
  over : ∀ x, B (f x) = A x
  agrees : ∀ x : M, f x = j x

theorem start (hb : Function.Surjective B) (he : ∀ x : M, B (j x) = A x) :
    ∃ f, Lifts A B j f := by
  obtain ⟨g,hg⟩ := exists_extend j
  obtain ⟨s,hs⟩ := B.exists_rightInverse_of_surjective (range_eq_top.mpr hb)
  have hs' (w) : B (s w) = w := LinearMap.congr_fun hs w
  have hg' (x : M) : g x = j x := LinearMap.congr_fun hg x
  refine ⟨g + s.comp (A - B.comp g),?_,?_⟩
  · intro x
    simp only [add_apply,comp_apply,sub_apply,map_add,hs',add_sub_cancel]
  · intro x
    simp only [add_apply,comp_apply,sub_apply,hg',he,sub_self,map_zero,add_zero]

theorem Lifts.new_point (h : Lifts A B j f) (ha : Function.Surjective A)
    (hf : ¬ Function.Surjective f) : ∃ y, B y = 0 ∧ y ∉ range f := by
  by_contra! hn
  apply hf
  intro v
  obtain ⟨u,hu⟩ := ha (B v)
  obtain ⟨z,hz⟩ := hn (v - f u) (by rw [map_sub,h.over,hu,sub_self])
  exact ⟨z + u,by rw [map_add,hz,sub_add_cancel]⟩

theorem Lifts.improve (h : Lifts A B j f) (ha : Function.Surjective A)
    (hj : Function.Injective j) (hs : ¬ Function.Surjective f)
    (hi : ¬ Function.Injective f) :
    ∃ g, Lifts A B j g ∧ range f < range g := by
  rw [injective_iff_map_eq_zero] at hi
  push_neg at hi
  obtain ⟨x,hx,h0⟩ := hi
  have hm : x ∉ M := by
    intro hm
    have he : (⟨x,hm⟩ : M) = 0 :=
      hj (by rw [← h.agrees,map_zero]; exact hx)
    exact h0 (congrArg Subtype.val he)
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hm
  obtain ⟨y,hy,hout⟩ := h.new_point ha hs
  let g := f + l.smulRight ((l x)⁻¹ • y)
  have hg (z) : g z = f z + l z • (l x)⁻¹ • y := rfl
  have he : g x = y := by rw [hg,hx,zero_add,smul_inv_smul₀ hl]
  have hy' : y ∈ range g := ⟨x,he⟩
  refine ⟨g,⟨fun z ↦ ?_,fun z ↦ ?_⟩,lt_of_le_not_ge ?_ (fun H ↦ hout (H hy'))⟩
  · simp [hg,map_add,h.over,hy]
  · have hz : l z = 0 := hk z.property
    rw [hg,h.agrees,hz,zero_smul,add_zero]
  · rintro _ ⟨z,rfl⟩
    have hz := (range g).sub_mem (mem_range_self g z)
      ((range g).smul_mem (l z) ((range g).smul_mem (l x)⁻¹ hy'))
    rwa [hg,add_sub_cancel_right] at hz

end TerminalGeometry.LinearLift

end

end ImproveLift

section LinearExtension

/-! Extending a partial isomorphism over a fixed quotient. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.LinearLift

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : U →ₗ[K] W} {B : V →ₗ[K] W} {M : Submodule K U} {j : M →ₗ[K] V}
variable {f : U →ₗ[K] V}

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem extend (hd : finrank K U = finrank K V) (ha : Function.Surjective A)
    (hb : Function.Surjective B) (hj : Function.Injective j)
    (he : ∀ x : M, B (j x) = A x) :
    ∃ g : U ≃ₗ[K] V, Lifts A B j g.toLinearMap := by
  classical
  let P (n : ℕ) := ∃ f, Lifts A B j f ∧ finrank K (range f) = n
  obtain ⟨u,hu⟩ := start hb he
  obtain ⟨f,hf,hmax⟩ := Nat.findGreatest_spec (P := P) u.finrank_range_le ⟨u,hu,rfl⟩
  have hi : Function.Injective f := by
    by_contra hn
    have hs := mt (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hn
    obtain ⟨g,hg,hlt⟩ := hf.improve ha hj hs hn
    have hl : finrank K (range f) < finrank K (range g) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [hmax] at hl
    exact Nat.findGreatest_is_greatest hl g.finrank_range_le ⟨g,hg,rfl⟩
  exact ⟨LinearEquiv.ofBijective f
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,hf⟩

theorem on_image {T : End K U} {S : End K V} (hd : finrank K U = finrank K V)
    (e : range T ≃ₗ[K] range S)
    (he : ∀ x : range T, S.rangeRestrict (e x) = e (T.rangeRestrict x)) :
    ∃ g : U ≃ₗ[K] V, ∀ x, g (T x) = S (g x) := by
  let A := e.toLinearMap.comp T.rangeRestrict
  let j := (range S).subtype.comp e.toLinearMap
  have ha : Function.Surjective A := e.surjective.comp (range_eq_top.mp T.range_rangeRestrict)
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  obtain ⟨g,hg⟩ := extend hd ha (range_eq_top.mp S.range_rangeRestrict) hj he
  refine ⟨g,fun x ↦ ?_⟩
  exact (hg.agrees (T.rangeRestrict x)).trans (congrArg Subtype.val (hg.over x)).symm

end TerminalGeometry.LinearLift

end

end LinearExtension

section RankInduction

/-! Similarity from ranks, by induction on the image of a shift. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

variable [FiniteDimensional K U] [FiniteDimensional K V]

def Similar (T : End K U) (S : End K V) : Prop :=
  ∃ e : U ≃ₗ[K] V, ∀ x, e (T x) = S (e x)

theorem lift_similar (hd : finrank K U = finrank K V)
    (h : Similar (part T t) (part S t)) : Similar T S := by
  obtain ⟨e,he⟩ := h
  have hg (x : range (shift T t)) :
      (shift S t).rangeRestrict (e x) = e ((shift T t).rangeRestrict x) := by
    rw [← shifted_part,← shifted_part,shift_apply,shift_apply,map_sub,map_smul,he]
  obtain ⟨g,hg'⟩ := LinearLift.on_image hd e hg
  refine ⟨g,fun x ↦ ?_⟩
  have hx := hg' x
  rw [shift_apply,shift_apply,map_sub,map_smul] at hx
  exact sub_left_injective hx

theorem SameRanks.similar [IsAlgClosed K] (h : SameRanks T S) : Similar T S := by
  induction hd : finrank K U using Nat.strong_induction_on generalizing U V with
  | h n ih =>
    rcases subsingleton_or_nontrivial U with hn|hn
    · haveI : Subsingleton V := (finrank_zero_iff (R := K)).mp
        (h.dims.symm.trans (finrank_zero_iff.mpr hn))
      exact ⟨LinearEquiv.ofFinrankEq (R := K) (M := U) (M' := V) h.dims,fun _ ↦ Subsingleton.elim _ _⟩
    obtain ⟨t,ht⟩ := smaller_image T
    apply lift_similar (t := t) h.dims
    exact ih _ (ht.trans_eq hd) (h.smaller ht) rfl

end TerminalGeometry.Operator

end

end RankInduction

section SimilarityRanks

/-! Shifted ranks through the dimension form a complete similarity invariant. -/
noncomputable section
open Module LinearMap
namespace TerminalGeometry.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

theorem equal_rank (u : U ≃ₗ[K] V) {v : U →ₗ[K] V} (hv : Function.Surjective v)
    (he : ∀ x, u (T x) = S (v x)) :
    finrank K (range T) = finrank K (range S) := by
  have hm : u.toLinearMap.comp T = S.comp v := LinearMap.ext he
  rw [← u.finrank_map_eq,← range_comp,hm,range_comp_of_range_eq_top _ (range_eq_top.mpr hv)]

theorem equal_powers {u : U ≃ₗ[K] V} (h : ∀ x, u (T x) = S (u x))
    (j : ℕ) (x : U) : u ((T ^ j) x) = (S ^ j) (u x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,h,ih]

theorem Similar.ranks_eq (h : Similar T S) (s : K) (j : ℕ) :
    ranks T s j = ranks S s j := by
  obtain ⟨u,hu⟩ := h
  have he (x : U) : u (shift T s x) = shift S s (u x) := by
    rw [shift_apply,shift_apply,map_sub,map_smul,hu]
  exact equal_rank u (v := u.toLinearMap) u.surjective (equal_powers he j)

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem similar_iff [IsAlgClosed K] : Similar T S ↔ SameRanks T S := by
  refine ⟨fun h ↦ ⟨?_,fun s j _ _ ↦ h.ranks_eq s j⟩,SameRanks.similar⟩
  obtain ⟨e,_⟩ := h
  exact e.finrank_eq

end TerminalGeometry.Operator

end

end SimilarityRanks

section SegreBlocks

/-! A finite list of eigenvalues and block lengths, read from all shifted nullities. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

abbrev Blocks (K : Type*) := List (K × ℕ)

variable {K : Type*} {L M : Blocks K} {s t : K}

def valid (L : Blocks K) := ∀ x ∈ L, 0 < x.2
def size (L : Blocks K) := (L.map Prod.snd).sum
def profile (L : Blocks K) (t : K) (j : ℕ) :=
  (L.map (fun x ↦ if x.1 = t then min j x.2 else 0)).sum

structure Records [Field K] {U : Type*} [AddCommGroup U] [Module K U] (T : End K U) (L : Blocks K) : Prop where
  pos : valid L
  dim : size L = finrank K U
  eqn : ∀ t j, profile L t j = finrank K (ker (shift T t ^ j))

@[simp] theorem valid_nil : valid ([] : Blocks K) := by simp [valid]
@[simp] theorem size_nil : size ([] : Blocks K) = 0 := rfl
@[simp] theorem profile_nil (t : K) (j : ℕ) : profile [] t j = 0 := rfl

@[simp] theorem valid_cons (a : K) (m : ℕ) (L : Blocks K) :
    valid ((a,m)::L) ↔ 0 < m ∧ valid L := by simp [valid]

@[simp] theorem size_cons (a : K) (m : ℕ) (L : Blocks K) :
    size ((a,m)::L) = m + size L := rfl

@[simp] theorem profile_cons (a : K) (m : ℕ) (L : Blocks K) (t : K) (j : ℕ) :
    profile ((a,m)::L) t j = (if a = t then min j m else 0) + profile L t j := rfl

@[simp] theorem profile_zero (L : Blocks K) (t : K) : profile L t 0 = 0 := by
  simp [profile]

def grow (t : K) (L : Blocks K) : Blocks K :=
  L.map fun x ↦ (x.1,if x.1 = t then x.2+1 else x.2)

def ones (t : K) (n : ℕ) : Blocks K := List.replicate n (t,1)

theorem grow_valid (t : K) (hv : valid L) : valid (grow t L) := by
  unfold grow valid
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  dsimp
  split
  · omega
  exact hv _ hy

theorem grow_size (t : K) (hv : valid L) : size (grow t L) = size L + profile L t 1 := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    change size ((a,if a = t then m+1 else m)::grow t L) = _
    simp only [size_cons,profile_cons,ih hL]
    split <;> omega

theorem grow_same (t : K) (hv : valid L) (j : ℕ) :
    profile (grow t L) t (j+1) = profile L t 1 + profile L t j := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    change profile ((a,if a = t then m+1 else m)::grow t L) t (j+1) = _
    simp only [profile_cons,ih hL]
    split <;> omega

theorem grow_other (h : s ≠ t) (L : Blocks K) (j : ℕ) :
    profile (grow t L) s j = profile L s j := by
  induction L with
  | nil => simp [grow]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    change profile ((a,if a = t then m+1 else m)::grow t L) s j = _
    by_cases ha : a = s
    · subst a
      simp [h,ih]
    simp [ha,ih]

@[simp] theorem size_append (L M : Blocks K) : size (L ++ M) = size L + size M := by
  simp [size]

@[simp] theorem valid_append (L M : Blocks K) : valid (L ++ M) ↔ valid L ∧ valid M := by
  simp only [valid,List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (.inl ha),fun a ha ↦ h a (.inr ha)⟩,
    fun h a ha ↦ ha.elim (h.1 a) (h.2 a)⟩

@[simp] theorem profile_append (L M : Blocks K) (s : K) (j : ℕ) :
    profile (L ++ M) s j = profile L s j + profile M s j := by simp [profile]

@[simp] theorem valid_ones (t : K) (n : ℕ) : valid (ones t n) := by
  intro x hx
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  exact Nat.zero_lt_one

@[simp] theorem size_ones (t : K) (n : ℕ) : size (ones t n) = n := by
  induction n <;> simp [ones,List.replicate_succ,size,Nat.add_comm] at *

theorem profile_ones (t s : K) (n j : ℕ) :
    profile (ones t n) s (j+1) = if t = s then n else 0 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    change profile ((t,1)::ones t n) s (j+1) = _
    rw [profile_cons,ih]
    split <;> omega

end TerminalGeometry.Segre

end

end SegreBlocks

section SegreInduction

/-! Recovering all block lengths by induction on the image of one shift. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable [FiniteDimensional K U]

theorem ker_part_le (T : End K U) (t : K) :
    finrank K (ker (shift (part T t) t)) ≤ finrank K (ker (shift T t)) := by
  rw [← Submodule.finrank_map_subtype_eq (range (shift T t))]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  change shift (part T t) t x = 0 at hx
  rw [shifted_part] at hx
  exact mem_ker.mpr (congrArg Subtype.val hx)

theorem ker_part_sum (T : End K U) (t : K) (j : ℕ) :
    finrank K (ker (shift T t ^ (j+1))) =
      finrank K (ker (shift T t)) + finrank K (ker (shift (part T t) t ^ j)) := by
  have h := part_same T t j
  unfold ranks at h
  have := (shift (part T t) t ^ j).finrank_range_add_finrank_ker
  have := (shift T t ^ (j+1)).finrank_range_add_finrank_ker
  have := (shift T t).finrank_range_add_finrank_ker
  omega

theorem Records.grow_at (h : Records (part T t) L) :
    Records T (grow t L ++ ones t (finrank K (ker (shift T t)) - profile L t 1)) := by
  have hn : profile L t 1 ≤ finrank K (ker (shift T t)) := by
    rw [h.eqn,pow_one]
    exact ker_part_le T t
  refine ⟨(valid_append ..).mpr ⟨grow_valid _ h.pos,valid_ones _ _⟩,?_,?_⟩
  · rw [size_append,grow_size _ h.pos,size_ones,h.dim]
    have := (shift T t).finrank_range_add_finrank_ker
    omega
  intro s j
  cases j with
  | zero =>
    rw [profile_zero,pow_zero,show ker (1 : End K U) = ⊥ from ker_eq_bot.mpr Function.injective_id]
    simp
  | succ j =>
    rw [profile_append,profile_ones]
    by_cases he : s = t
    · subst s
      rw [grow_same _ h.pos,if_pos rfl,ker_part_sum,← h.eqn]
      omega
    rw [grow_other he,if_neg (Ne.symm he),add_zero,h.eqn,part_other T he]

theorem record [IsAlgClosed K] (T : End K U) : ∃ L : Blocks K, Records T L := by
  induction hd : finrank K U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases subsingleton_or_nontrivial U with hu|hu
    · refine ⟨[],valid_nil,(finrank_zero_iff.mpr hu).symm,fun s j ↦ ?_⟩
      exact (finrank_zero_iff.mpr inferInstance).symm
    obtain ⟨t,ht⟩ := smaller_image T
    obtain ⟨L,h⟩ := ih _ (ht.trans_eq hd) (part T t) rfl
    exact ⟨_,h.grow_at⟩

end TerminalGeometry.Segre

end

end SegreInduction

section SegreUnique

/-! A second difference recovers every block multiplicity. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} {L M : Blocks K} {s t : K}

theorem difference (L : Blocks K) (t : K) (j : ℕ) :
    profile L t j + profile L t (j+2) + L.count (t,j+1) = 2*profile L t (j+1) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    simp only [profile_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq]
    by_cases he : a = t
    · simp only [he,eq_self_iff_true,if_true,true_and]
      split <;> omega
    simp only [he,false_and,if_false]
    omega

theorem count_zero (hv : valid L) (t : K) : L.count (t,0) = 0 := by
  exact List.count_eq_zero.mpr (fun h ↦ (lt_irrefl 0) (hv _ h))

theorem profile_iff (h : valid L) (k : valid M) :
    L.Perm M ↔ ∀ t j, profile L t j = profile M t j := by
  constructor
  · intro he t j
    exact (he.map _).sum_eq
  intro he
  apply List.perm_iff_count.mpr
  rintro ⟨t,j⟩
  cases j with
  | zero => rw [count_zero h,count_zero k]
  | succ j =>
    have h₁ := difference L t j
    have h₂ := difference M t j
    rw [he,he,he] at h₁
    omega

variable [Field K] {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V}

theorem Records.unique (h : Records T L) (k : Records T M) : L.Perm M :=
  (profile_iff h.pos k.pos).mpr fun t j ↦ (h.eqn t j).trans (k.eqn t j).symm

theorem Records.perm (h : Records T L) (he : L.Perm M) : Records T M := by
  refine ⟨fun x hx ↦ h.pos x (he.mem_iff.mpr hx),?_,fun t j ↦ ?_⟩
  · exact (he.symm.map _).sum_eq.trans h.dim
  exact (he.symm.map _).sum_eq.trans (h.eqn t j)

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.balance (h : Records T L) (s : K) (j : ℕ) :
    ranks T s j + profile L s j = size L := by
  rw [h.dim,h.eqn]
  exact (shift T s ^ j).finrank_range_add_finrank_ker

theorem Records.similar_iff [IsAlgClosed K] (h : Records T L) (k : Records S M) :
    Similar T S ↔ L.Perm M := by
  constructor
  · intro he
    obtain ⟨e,_⟩ := (show Similar T S from he)
    apply (profile_iff h.pos k.pos).mpr
    intro t j
    have h₁ := h.balance t j
    rw [he.ranks_eq,h.dim,e.finrank_eq,← k.dim,← k.balance t j] at h₁
    exact Nat.add_left_cancel h₁
  intro p
  have h' := h.perm p
  refine SameRanks.similar ⟨h'.dim.symm.trans k.dim,fun t j _ _ ↦ ?_⟩
  exact Nat.add_right_cancel ((h'.balance t j).trans (k.balance t j).symm)

end TerminalGeometry.Segre

end

end SegreUnique

section PencilFraction

/-! A projective change of parameter needs no separate denominator hypothesis. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

structure Fraction (T : End K U) (S : End K V) (u : U ≃ₗ[K] V) (a b c d : K) : Prop where
  det : a*d-b*c ≠ 0
  eqn : ∀ x, u (line T c d x) = S (u (line T a b x))

def ProjectiveSimilarity (T : End K U) (S : End K V) : Prop :=
  ∃ (u : U ≃ₗ[K] V) (a b c d : K), Fraction T S u a b c d

theorem Fraction.injective (f : Fraction T S u a b c d) :
    Function.Injective (line T a b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hy : line T c d x = 0 := by
    apply u.injective
    rw [f.eqn,hx,map_zero,map_zero]
  have he : (a*d-b*c) • x = 0 := calc
    _ = d • line T a b x - b • line T c d x := by
      rw [line_apply,line_apply]
      module
    _ = 0 := by rw [hx,hy,smul_zero,smul_zero,sub_zero]
  exact (smul_eq_zero.mp he).resolve_left f.det

theorem Fraction.regular [FiniteDimensional K U] (h : Regular B first) (hw : Coeff w a b c d)
    (f : Fraction (op h) S u a b c d) : Regular B (w.dualMap first) := by
  rw [regular_iff h,(hw.rows h).1]
  exact ⟨f.injective,LinearMap.injective_iff_surjective.mp f.injective⟩

end TerminalGeometry.RegularPencil

end

end PencilFraction

section PencilCross

/-! The fractional equation in an ordered pair of quadrics. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

theorem line_comm (T : End K U) (a b c d : K) :
    line T a b * line T c d = line T c d * line T a b := by
  apply LinearMap.ext
  intro x
  simp only [End.mul_apply,line_apply,map_add,map_smul]
  module

theorem Coeff.cross (hw : Coeff w a b c d) (h : Regular B first)
    (h' : Regular B (w.dualMap first)) (x : U) :
    ratio h' (w.dualMap second) (line (op h) a b x) = line (op h) c d x := by
  have hi := ((regular_iff h _).mp h').1
  rw [(hw.rows h).1] at hi
  apply hi
  have he := ratio_change h h' (w.dualMap second)
  rw [(hw.rows h).1,(hw.rows h).2] at he
  rw [← End.mul_apply,he,← End.mul_apply,line_comm,End.mul_apply]

theorem fraction_of_transport {u v : U ≃ₗ[K] V} (h : Regular B first) (k : Regular C first)
    (ht : Transports w u v B C) (hw : Coeff w a b c d) (hd : a*d-b*c ≠ 0) :
    Fraction (op h) (op k) u a b c d := by
  refine ⟨hd,fun x ↦ ?_⟩
  rw [← hw.cross h (ht.regular k),ht.similar k second]

theorem Fraction.intertwine [FiniteDimensional K U] {u : U ≃ₗ[K] V}
    (h : Regular B first) (k : Regular C first) (hw : Coeff w a b c d)
    (f : Fraction (op h) (op k) u a b c d) (x : U) :
    u (ratio (f.regular h hw) (w.dualMap second) x) = op k (u x) := by
  obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective.mp f.injective) x
  rw [hw.cross h,f.eqn]

end TerminalGeometry.RegularPencil

end

end PencilCross

section ProjectivePowers

/-! A projective change of coordinates on all powers of linear factors. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open TerminalGeometry.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

def powerRank (T : End K U) (r s : K) (j : ℕ) :=
  finrank K (range (line T r s ^ j))

theorem line_expansion (T : End K U) (a b c d r s : K) (x : U) :
    line T (r*a+s*c) (r*b+s*d) x = r • line T a b x + s • line T c d x := by
  simp only [line_apply]
  module

theorem Fraction.transform (h : Fraction T S u a b c d) (r s : K) (x : U) :
    u (line T (r*a+s*c) (r*b+s*d) x) = line S r s (u (line T a b x)) := by
  rw [line_expansion,map_add,map_smul,map_smul,h.eqn,line_apply S]

theorem Fraction.powers (h : Fraction T S u a b c d) (r s : K) (j : ℕ) (x : U) :
    u ((line T (r*a+s*c) (r*b+s*d) ^ j) x) =
      (line S r s ^ j) (u ((line T a b ^ j) x)) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',End.mul_apply,h.transform]
    have he := (show Commute (line T a b) (line T (r*a+s*c) (r*b+s*d)) from
      line_comm _ _ _ _ _).pow_right j
    rw [← End.mul_apply,he.eq,End.mul_apply,ih,pow_succ' (line S r s),End.mul_apply,
      pow_succ (line T a b),End.mul_apply]

theorem Fraction.power_rank [FiniteDimensional K U] (h : Fraction T S u a b c d)
    (r s : K) (j : ℕ) :
    powerRank T (r*a+s*c) (r*b+s*d) j = powerRank S r s j := by
  have hs : Function.Surjective (line T a b ^ j) := by
    rw [End.coe_pow]
    exact (LinearMap.injective_iff_surjective.mp h.injective).iterate _
  exact equal_rank u (v := u.toLinearMap.comp (line T a b ^ j))
    (u.surjective.comp hs) (h.powers r s j)

end TerminalGeometry.RegularPencil

end

end ProjectivePowers

section PencilRankChange

/-! A rank test in affine coordinates, with the point at infinity included. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open TerminalGeometry.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

structure RankChange (T : End K U) (S : End K V) (a b c d : K) : Prop where
  det : a*d-b*c ≠ 0
  infinity : finrank K (range (line T a b)) = finrank K U
  affine : ∀ (t : K) (j : ℕ), 1 ≤ j → j ≤ finrank K U →
    powerRank T (c-t*a) (d-t*b) j = ranks S t j

theorem power_shift (T : End K U) (t : K) (j : ℕ) :
    powerRank T (-t) 1 j = ranks T t j := by
  have he : line T (-t) 1 = shift T t := by
    rw [line,shift,one_smul,neg_smul,add_comm,sub_eq_add_neg]
  unfold powerRank
  rw [he]
  rfl

variable [FiniteDimensional K U]

theorem Fraction.rank_change (h : Fraction T S u a b c d) :
    RankChange T S a b c d := by
  refine ⟨h.det,finrank_range_of_inj h.injective,fun t j _ _ ↦ ?_⟩
  simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using h.power_rank (-t) 1 j

theorem RankChange.bijective (h : RankChange T S a b c d) :
    Function.Bijective (line T a b) := by
  have hs : Function.Surjective (line T a b) := by
    rw [← range_eq_top]
    by_contra hn
    exact (Submodule.finrank_lt hn).ne h.infinity
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

theorem RankChange.fraction (h : RankChange T S a b c d) :
    ∃ D : End K U, Fraction T D (LinearEquiv.refl K U) a b c d := by
  let e := LinearEquiv.ofBijective _ h.bijective
  refine ⟨(line T c d).comp e.symm.toLinearMap,h.det,fun x ↦ ?_⟩
  change line T c d x = line T c d (e.symm (e x))
  rw [e.symm_apply_apply]

end TerminalGeometry.RegularPencil

end

end PencilRankChange

section PencilRankTest

/-! The ranks of the powers after one scalar coordinate change are sufficient. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open TerminalGeometry.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

variable [FiniteDimensional K U] [FiniteDimensional K V] [IsAlgClosed K]

theorem RankChange.realize (h : RankChange T S a b c d) (hd : finrank K U = finrank K V) :
    ∃ u, Fraction T S u a b c d := by
  obtain ⟨D,hD⟩ := h.fraction
  have he : SameRanks D S := by
    refine ⟨hd,fun t m hp hm ↦ ?_⟩
    exact (hD.rank_change.affine t m hp hm).symm.trans (h.affine t m hp hm)
  obtain ⟨g,hg⟩ := he.similar
  refine ⟨g,h.det,fun x ↦ ?_⟩
  have hx : line T c d x = D (line T a b x) := hD.eqn x
  rw [hx,hg]

theorem projective_iff (hd : finrank K U = finrank K V) :
    ProjectiveSimilarity T S ↔ ∃ a b c d, RankChange T S a b c d := by
  constructor
  · rintro ⟨u,a,b,c,d,h⟩
    exact ⟨a,b,c,d,h.rank_change⟩
  rintro ⟨a,b,c,d,h⟩
  obtain ⟨u,hu⟩ := h.realize hd
  exact ⟨u,a,b,c,d,hu⟩

theorem homogeneous_iff (hd : finrank K U = finrank K V) :
    ProjectiveSimilarity T S ↔ ∃ a b c d : K, a*d-b*c ≠ 0 ∧
      ∀ (r s : K) (j : ℕ), 1 ≤ j → j ≤ finrank K U →
        powerRank T (r*a+s*c) (r*b+s*d) j = powerRank S r s j := by
  constructor
  · rintro ⟨u,a,b,c,d,h⟩
    exact ⟨a,b,c,d,h.det,fun r s j _ _ ↦ h.power_rank r s j⟩
  rintro ⟨a,b,c,d,hdet,hr⟩
  refine (projective_iff hd).mpr ⟨a,b,c,d,hdet,?_,fun t j hp hj ↦ ?_⟩
  · rcases subsingleton_or_nontrivial U with hu|hu
    · exact finrank_range_of_inj (Function.injective_of_subsingleton _)
    have ht := hr 1 0 1 le_rfl finrank_pos
    simp only [one_mul,zero_mul,add_zero] at ht
    rw [powerRank,powerRank,pow_one,pow_one] at ht
    rw [ht,hd]
    apply finrank_range_of_inj
    simpa only [line,one_smul,zero_smul,add_zero] using
      (show Function.Injective (1 : End K V) from Function.injective_id)
  · simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using hr (-t) 1 j hp hj

end TerminalGeometry.RegularPencil

end

end PencilRankTest

section SegreWeights

/-! The nullity at a projective point and the effect of changing the pencil generators. -/
noncomputable section
open TerminalGeometry.RegularPencil Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}

def weight (L : Blocks K) (r s : K) (j : ℕ) :=
  (L.map fun x ↦ if r + s*x.1 = 0 then min j x.2 else 0).sum

@[simp] theorem weight_nil (r s : K) (j : ℕ) : weight [] r s j = 0 := rfl
@[simp] theorem weight_cons (r s x : K) (n : ℕ) (L : Blocks K) (j : ℕ) :
    weight ((x,n)::L) r s j =
      (if r + s*x = 0 then min j n else 0) + weight L r s j := rfl

theorem weight_zero (ha : a ≠ 0) (L : Blocks K) (j : ℕ) :
    weight L a 0 j = 0 := by simp [weight,ha]

theorem weight_finite (hb : b ≠ 0) (L : Blocks K) (j : ℕ) :
    weight L a b j = profile L (-a/b) j := by
  have he (x : K) : a+b*x = 0 ↔ x = -a/b := by
    rw [eq_div_iff hb,mul_comm x]
    exact add_eq_zero_iff_neg_eq.trans eq_comm
  simp only [weight,profile,he]

theorem Records.power [FiniteDimensional K U] (h : Records T L)
    (hn : a ≠ 0 ∨ b ≠ 0) (j : ℕ) :
    powerRank T a b j + weight L a b j = size L := by
  by_cases hb : b = 0
  · subst b
    have ha := hn.resolve_right (not_not.mpr rfl)
    rw [weight_zero ha,add_zero,h.dim,powerRank,line,zero_smul,add_zero,smul_pow,
      range_smul _ _ (pow_ne_zero _ ha),one_pow]
    exact finrank_range_of_inj (f := (1 : End K U)) Function.injective_id
  have he : line T a b = b • shift T (-a/b) := by
    unfold line shift
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hb,neg_smul,sub_neg_eq_add,add_comm]
  rw [powerRank,he,smul_pow,range_smul _ _ (pow_ne_zero _ hb),weight_finite hb]
  exact h.balance _ _

def Avoids (L : Blocks K) (a b : K) : Prop := ∀ x ∈ L, a + b*x.1 ≠ 0

theorem avoids_iff (hv : valid L) : Avoids L a b ↔ weight L a b 1 = 0 := by
  induction L with
  | nil => simp [Avoids]
  | cons x L ih =>
    obtain ⟨x,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    rw [weight_cons,Nat.add_eq_zero,← ih hL]
    have he : (if a+b*x = 0 then min 1 m else 0) = 0 ↔ a+b*x ≠ 0 := by
      by_cases he : a+b*x = 0 <;> simp [he,min_eq_left (show 1 ≤ m by omega)]
    rw [he]
    simp [Avoids]

end TerminalGeometry.Segre

end

end SegreWeights

section SegreMove

/-! A single fractional change of variables on a whole block list. -/
noncomputable section
open TerminalGeometry.RegularPencil Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}

def move (a b c d x : K) := (c+d*x)/(a+b*x)
def moved (L : Blocks K) (a b c d : K) : Blocks K := L.map fun x ↦ (move a b c d x.1,x.2)

def Match (L M : Blocks K) :=
  ∃ a b c d : K, a*d-b*c ≠ 0 ∧ Avoids L a b ∧ (moved L a b c d).Perm M

theorem moved_valid (h : valid L) : valid (moved L a b c d) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

theorem moved_size (L : Blocks K) (a b c d : K) :
    size (moved L a b c d) = size L := by simp [size,moved,Function.comp_def]

theorem Match.size_eq (h : Match L M) : size L = size M := by
  obtain ⟨a,b,c,d,_,_,p⟩ := h
  exact (moved_size L a b c d).symm.trans ((p.map _).sum_eq)

theorem Match.refl (L : Blocks K) : Match L L := by
  refine ⟨1,0,0,1,by simp,by simp [Avoids],?_⟩
  simp [moved,move]

theorem nonpole (hd : a*d-b*c ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h
  simp [h] at hd

theorem finite_row (hd : a*d-b*c ≠ 0) (t : K) : c-t*a ≠ 0 ∨ d-t*b ≠ 0 := by
  by_contra! h
  apply hd
  linear_combination a*h.2 - b*h.1

theorem moved_profile (h : Avoids L a b) (t c d : K) (j : ℕ) :
    profile (moved L a b c d) t j = weight L (c-t*a) (d-t*b) j := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨x,n⟩ := x
    have hx : a+b*x ≠ 0 := h (x,n) List.mem_cons_self
    have hy : Avoids L a b := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have he : move a b c d x = t ↔ c-t*a+(d-t*b)*x = 0 := by
      rw [move,div_eq_iff hx]
      constructor
      · intro hz
        linear_combination hz
      intro hz
      linear_combination hz
    change profile ((move a b c d x,n)::moved L a b c d) t j = _
    rw [profile_cons,weight_cons,he,ih hy]

end TerminalGeometry.Segre

end

end SegreMove

section SegreMatch

/-! From projective similarity to a permutation of the blocks, and back. -/
noncomputable section
open TerminalGeometry.RegularPencil Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}
variable {V : Type*} [AddCommGroup V] [Module K V] {S : End K V}
variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.avoids_iff (h : Records T L) (hn : a ≠ 0 ∨ b ≠ 0) :
    Avoids L a b ↔ finrank K (range (line T a b)) = finrank K U := by
  rw [Segre.avoids_iff h.pos]
  have he := h.power hn 1
  rw [powerRank,pow_one,h.dim] at he
  omega

theorem Records.moved_balance (h : Records T L) (hd : a*d-b*c ≠ 0)
    (ha : Avoids L a b) (t : K) (j : ℕ) :
    powerRank T (c-t*a) (d-t*b) j + profile (moved L a b c d) t j = size L := by
  rw [moved_profile ha]
  exact h.power (finite_row hd t) j

theorem Records.permutation (h : Records T L) (k : Records S M) {u : U ≃ₗ[K] V}
    (f : Fraction T S u a b c d) :
    Avoids L a b ∧ (moved L a b c d).Perm M := by
  have ha := (h.avoids_iff (nonpole f.det)).mpr (finrank_range_of_inj f.injective)
  refine ⟨ha,(profile_iff (moved_valid h.pos) k.pos).mpr fun t j ↦ ?_⟩
  have he : powerRank T (c-t*a) (d-t*b) j = ranks S t j := by
    simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using f.power_rank (-t) 1 j
  have hb := h.moved_balance f.det ha t j
  rw [he,h.dim,u.finrank_eq,← k.dim,← k.balance t j] at hb
  exact Nat.add_left_cancel hb

theorem Records.projective_iff [IsAlgClosed K] (h : Records T L) (k : Records S M) :
    ProjectiveSimilarity T S ↔ Match L M := by
  constructor
  · rintro ⟨u,a,b,c,d,f⟩
    exact ⟨a,b,c,d,f.det,h.permutation k f⟩
  intro hm
  have hd := hm.size_eq
  refine (RegularPencil.projective_iff (h.dim.symm.trans (hd.trans k.dim))).mpr ?_
  obtain ⟨a,b,c,d,hn,ha,hp⟩ := hm
  refine ⟨a,b,c,d,hn,(h.avoids_iff (nonpole hn)).mp ha,fun t j _ _ ↦ ?_⟩
  have he := h.moved_balance hn ha t j
  rw [(profile_iff (moved_valid h.pos) k.pos).mp hp,hd,← k.balance t j] at he
  exact Nat.add_right_cancel he

end TerminalGeometry.Segre

end

end SegreMatch

section PencilSimilarity

/-! A regular symmetric pencil is classified by one operator up to projective similarity. -/
noncomputable section
open Module TerminalGeometry.Congruence
namespace TerminalGeometry.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

variable [FiniteDimensional K U]

theorem Fraction.transports {u : U ≃ₗ[K] V} (h : Regular B first) (k : Regular C first)
    (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x) (hw : Coeff w a b c d)
    (f : Fraction (op h) (op k) u a b c d) :
    Transports w u (partner (f.regular h hw) k u) B C := by
  let h' := f.regular h hw
  have h₀ (x y) : first (w (B x y)) = first (C (u x) (partner h' k u y)) := by
    rw [hs',partner_pair,hs y x]
  intro x y
  apply split_rows (h₀ x y)
  rw [← ratio_spec k second]
  change _ = first (C (op k (u x)) _)
  rw [← f.intertwine h k hw,← h₀]
  exact (ratio_spec h' (w.dualMap second) x y).symm

theorem classification [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]
    (h : Regular B first) (k : Regular C first)
    (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x) :
    (∃ (w : Rows K ≃ₗ[K] Rows K) (g : U ≃ₗ[K] V), Transports w g g B C) ↔
    ProjectiveSimilarity (op h) (op k) := by
  constructor
  · rintro ⟨w,g,ht⟩
    obtain ⟨a,b,c,d,hd,hw⟩ := coefficients w
    exact ⟨g,a,b,c,d,fraction_of_transport h k ht hw hd⟩
  rintro ⟨u,a,b,c,d,f⟩
  obtain ⟨w,hw⟩ := from_coeff f.det
  have ht := f.transports h k hs hs' hw
  obtain ⟨g,hg⟩ := symmetrize C hs' u (partner (f.regular h hw) k u)
    (fun x y ↦ by rw [← ht,← ht,hs])
  exact ⟨w,g,fun x y ↦ (ht x y).trans (hg x y)⟩

end TerminalGeometry.RegularPencil

end

end PencilSimilarity

section PencilRegularClasses

/-! The criterion on actual isomorphism classes. -/
noncomputable section
open HilbertModality TerminalGeometry.Congruence TerminalGeometry.SymSq
namespace TerminalGeometry.RegularPencil

variable {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

theorem class_iff (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    a = b ↔ ProjectiveSimilarity (op h) (op k) := by
  rw [class_tensor ha hb,← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb),
    orbit_congruence (surj_of_orbit ha) (surj_of_orbit hb)]
  exact classification h k (tensor_symm A) (tensor_symm B)

end TerminalGeometry.RegularPencil

end

end PencilRegularClasses

section SegreClasses

/-! The elementary divisors classify regular algebra pencils on both sides of duality. -/
noncomputable section
open HilbertModality Module TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

theorem class_iff (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first)
    (hL : Records (op h) L) (hM : Records (op k) M) :
    x = y ↔ Match L M :=
  (RegularPencil.class_iff hx hy h k).trans (hL.projective_iff hM)

theorem dual_iff {x' y' : Classes [1,n,q]} (hp : DualPair x x') (hk : DualPair y y')
    (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first)
    (hL : Records (op h) L) (hM : Records (op k) M) :
    x' = y' ↔ Match L M := by
  rw [← class_iff hx hy h k hL hM]
  constructor
  · rintro rfl
    exact hp.symm.unique hk.symm
  rintro rfl
  exact hp.unique hk

end TerminalGeometry.Segre

end

end SegreClasses
