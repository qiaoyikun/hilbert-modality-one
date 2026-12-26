import HilbertModality.Stretched
import HilbertModality.Terminal.Quartic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section PowerVariation

/-!
# Variation of the generators of a commutative nilpotent algebra

The table W records products of the chosen generators. It need not be a
monomial quotient. Constant monomials act by the identity, without adding
a unit to the underlying vector space.
-/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Variation
open OrbitParam

abbrev Powers (n : ℕ) := Fin n → ℕ
abbrev Images (n d : ℕ) := Fin n → Vec d

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d} {m k : Powers n}

def gen (i : Fin n) : Powers n := Pi.single i 1
def degree (p : Powers n) := ∑ i, p i

theorem degree_add (m k : Powers n) : degree (m+k) = degree m + degree k := by
  simp [degree,Finset.sum_add_distrib]

theorem degree_gen (i : Fin n) : degree (gen i) = 1 := by
  simp [degree,gen,Pi.single_apply]

theorem degree_pos (hm : m ≠ 0) : 0 < degree m := by
  by_contra! h
  apply hm
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le (m i))).mp
    (Nat.eq_zero_of_le_zero h) i (Finset.mem_univ i)

theorem gen_le (i : Fin n) (h : m i ≠ 0) : gen i ≤ m := by
  intro j
  by_cases he : j = i
  · subst j; simpa [gen] using Nat.one_le_iff_ne_zero.mpr h
  simp [gen,Pi.single_apply,he]

theorem induction {P : Powers n → Prop} (hm : m ≠ 0)
    (hg : ∀ i, P (gen i))
    (hs : ∀ i k, k ≠ 0 → P k → P (gen i+k)) : P m := by
  suffices ∀ l, ∀ w : Powers n, degree w < l → w ≠ 0 → P w from this _ m (lt_add_one _) hm
  intro l
  induction l with
  | zero => intro w hw; omega
  | succ l ih =>
    intro w hw hw'
    have hex : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw' (funext h)
    obtain ⟨i,hi⟩ := hex
    obtain ⟨k,rfl⟩ := exists_add_of_le (gen_le i hi)
    rw [degree_add,degree_gen] at hw
    by_cases hk : k = 0
    · rw [hk,add_zero]; exact hg i
    exact hs i k hk (ih k (by omega) hk)

structure Table (β : Law d) (W : Powers n → Vec d) : Prop where
  comm : ∀ x y, β x y = β y x
  assoc : ∀ x y z, β (β x y) z = β x (β y z)
  mul : ∀ {m k}, m ≠ 0 → k ≠ 0 → β (W m) (W k) = W (m+k)

def act (β : Law d) (W : Powers n → Vec d) (m : Powers n) : Endom d :=
  if m = 0 then LinearMap.id else β (W m)

def vary (β : Law d) (W : Powers n → Vec d) (m : Powers n) :
    Images n d →ₗ[ℂ] Vec d :=
  ∑ i, (m i : ℂ) • (act β W (m-gen i)).comp (LinearMap.proj i)

theorem vary_apply (β : Law d) (W : Powers n → Vec d) (u : Images n d) (m : Powers n) :
    vary β W m u = ∑ i, (m i : ℂ) • act β W (m-gen i) (u i) := by
  simp only [vary,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem vary_gen (β : Law d) (W : Powers n → Vec d) (u : Images n d) (i : Fin n) :
    vary β W (gen i) u = u i := by
  rw [vary_apply,Fintype.sum_eq_single i]
  · rw [show gen i - gen i = 0 by funext j; simp]
    simp [gen,act]
  intro j hj
  simp [gen,Pi.single_apply,hj]

theorem gen_ne (i : Fin n) : gen i ≠ 0 := by
  intro hi
  have := degree_gen i
  simp [hi,degree] at this

def images (W : Powers n → Vec d) : Endom d →ₗ[ℂ] Images n d :=
  LinearMap.pi fun i ↦ (LinearMap.id : Endom d →ₗ[ℂ] Endom d).flip (W (gen i))

namespace Table
variable (h : Table β W)
include h

theorem act_mul (hm : m ≠ 0) (k : Powers n) (v : Vec d) :
    β (W m) (act β W k v) = act β W (m+k) v := by
  have hmk : m+k ≠ 0 := fun he ↦ hm (add_eq_zero.mp he).1
  rw [act,act,if_neg hmk]
  split
  · subst k; rw [add_zero]; rfl
  · rename_i hk
    rw [← h.assoc,h.mul hm hk]

theorem term (hm : m ≠ 0) (k : Powers n) (i : Fin n) (v : Vec d) :
    β (W m) ((k i : ℂ) • act β W (k-gen i) v) =
      (k i : ℂ) • act β W (m+k-gen i) v := by
  by_cases hi : k i = 0
  · simp [hi]
  have he : m+k-gen i = m+(k-gen i) := by
    funext j
    exact Nat.add_sub_assoc (gen_le i hi j) _
  rw [map_smul,h.act_mul hm,he]

theorem product (hm : m ≠ 0) (hk : k ≠ 0) (u : Images n d) :
    vary β W (m+k) u = β (vary β W m u) (W k) + β (W m) (vary β W k u) := by
  rw [h.comm _ (W k)]
  simp only [vary_apply,map_sum,h.term hm,h.term hk,Pi.add_apply,Nat.cast_add,
    add_smul,Finset.sum_add_distrib,add_comm k m]

theorem on_words {D : Endom d} (hd : D ∈ lawDerivations β) (hm : m ≠ 0) :
    D (W m) = vary β W m (images W D) := by
  refine Variation.induction (P := fun v ↦ D (W v) = vary β W v (images W D)) hm ?_ ?_
  · intro i; rw [vary_gen]; rfl
  · intro i k hk ih
    rw [← h.mul (gen_ne i) hk,(mem_lawDerivations _ _).mp hd,ih,
      h.product (gen_ne i) hk,vary_gen]
    rfl

theorem filtration (u : Images n d) {t : ℕ} (ht : t < degree m) :
    W m ∈ powerFromOne β t ∧ vary β W m u ∈ powerFromOne β t := by
  induction t generalizing m with
  | zero => exact ⟨Submodule.mem_top,Submodule.mem_top⟩
  | succ t ih =>
    have hex : ∃ i, m i ≠ 0 := by
      by_contra! hn
      have hh : m = 0 := funext hn
      simp [hh,degree] at ht
    obtain ⟨i,hi⟩ := hex
    obtain ⟨k,rfl⟩ := exists_add_of_le (gen_le i hi)
    rw [degree_add,degree_gen] at ht
    have hk : k ≠ 0 := by
      intro hz
      rw [hz,show degree (0 : Powers n) = 0 by simp [degree]] at ht
      omega
    obtain ⟨hw,hv⟩ := ih (m := k) (by omega)
    rw [← h.mul (gen_ne i) hk,h.product (gen_ne i) hk]
    exact ⟨law_mul_mem _ hw,Submodule.add_mem _ (law_mul_mem _ hw) (law_mul_mem _ hv)⟩

theorem stop {e : ℕ} (he : powerFromOne β e = ⊥) (u : Images n d) (hm : e < degree m) :
    W m = 0 ∧ vary β W m u = 0 := by
  simpa only [he,Submodule.mem_bot] using h.filtration u hm

end Table
end TerminalGeometry.Variation

end

end PowerVariation

section LinearRanks

/-! Counting independent linear conditions by imposing them in stages. -/

noncomputable section
open Module LinearMap
namespace TerminalGeometry

section
variable {K U V W Z : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem rank_le_of_ker (E : U →ₗ[K] V) (F : U →ₗ[K] W) (h : ker F ≤ ker E) :
    finrank K (range E) ≤ finrank K (range F) := by
  have := Submodule.finrank_mono h
  have := E.finrank_range_add_finrank_ker
  have := F.finrank_range_add_finrank_ker
  omega

theorem rank_prod (F : U →ₗ[K] V) (G : U →ₗ[K] W) :
    finrank K (range (F.prod G)) = finrank K (range F) + finrank K ((ker F).map G) := by
  have hk : ker (G.domRestrict (ker F)) = (ker (F.prod G)).submoduleOf (ker F) := by
    ext x
    rw [ker_prod]
    exact ⟨fun h ↦ ⟨x.property,h⟩,fun h ↦ h.2⟩
  have hr := (G.domRestrict (ker F)).finrank_range_add_finrank_ker
  have hl : ker (F.prod G) ≤ ker F := by rw [ker_prod]; exact inf_le_left
  rw [range_domRestrict,hk,(Submodule.submoduleOfEquivOfLe hl).finrank_eq] at hr
  have := F.finrank_range_add_finrank_ker
  have := (F.prod G).finrank_range_add_finrank_ker
  omega

theorem rank_prod_le (F : U →ₗ[K] V) (G : U →ₗ[K] W) :
    finrank K (range (F.prod G)) ≤ finrank K (range F) + finrank K (range G) := by
  rw [rank_prod]
  apply Nat.add_le_add_left
  apply Submodule.finrank_mono
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

/-- Count the remaining linear conditions on the solution space of the first ones. -/
theorem rank_by_stages (E : U →ₗ[K] V) (F : U →ₗ[K] W) (G : U →ₗ[K] Z)
    (h : ker F ⊓ ker G ≤ ker E) :
    finrank K (range E) ≤ finrank K (range F) + finrank K ((ker F).map G) := by
  rw [← rank_prod]
  exact rank_le_of_ker _ _ (by rw [ker_prod]; exact h)

omit [FiniteDimensional K U]
variable {I : Type} [Fintype I] [FiniteDimensional K V]

theorem rank_pi_bound (F : U →ₗ[K] (I → V)) (S : I → Submodule K V)
    (h : ∀ x i, F x i ∈ S i) :
    finrank K (range F) ≤ ∑ i, finrank K (S i) := by
  let g : range F →ₗ[K] ((i : I) → S i) :=
    LinearMap.pi fun i ↦ ((LinearMap.proj i).comp (range F).subtype).codRestrict (S i)
      fun x ↦ by
        obtain ⟨x,u,rfl⟩ := x
        exact h u i
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun he i))
  simpa only [finrank_pi_fintype] using finrank_le_finrank_of_injective hi

theorem rank_bound (F : U →ₗ[K] V) (S : Submodule K V) (h : ∀ u, F u ∈ S) :
    finrank K (range F) ≤ finrank K S := by
  apply Submodule.finrank_mono
  rintro _ ⟨u,rfl⟩
  exact h u

end

end TerminalGeometry

end

end LinearRanks

section RelationRank

/-!
# Dimension by differentiation in a monomial basis

Let a linear map E on generator images record the differentiated relations.
Necessity alone gives a lower bound. Sufficiency alone gives an upper bound.
The theorem permits any target space for the equations.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace TerminalGeometry.Variation
open OrbitParam

variable {n d : ℕ} {β : Law d} {W : Powers n → Vec d} {I : Type}
  {B : Basis I ℂ (Vec d)}

structure Chart (β : Law d) (W : Powers n → Vec d) (B : Basis I ℂ (Vec d))
    extends Table β W where
  label : I → Powers n
  positive : ∀ i, label i ≠ 0
  basis : ∀ i, W (label i) = B i

namespace Chart

variable (C : Chart β W B)

def extend : Images n d →ₗ[ℂ] Endom d :=
  (B.constr ℂ (fun i ↦ vary β W (C.label i))).flip

theorem extend_basis (u : Images n d) (i : I) :
    C.extend u (B i) = vary β W (C.label i) u := by
  rw [extend,flip_apply,B.constr_basis]

def Agree (u : Images n d) (m : Powers n) := C.extend u (W m) = vary β W m u

theorem agree_label (u : Images n d) (i : I) : C.Agree u (C.label i) := by
  rw [Agree,C.basis,C.extend_basis]

theorem agree_high {e : ℕ} (he : powerFromOne β e = ⊥) (u : Images n d)
    {m : Powers n} (hm : e < degree m) : C.Agree u m := by
  obtain ⟨h₁,h₂⟩ := C.stop he u hm
  rw [Agree,h₁,map_zero,h₂]

def test : Images n d →ₗ[ℂ] ({m : Powers n // m ≠ 0} → Vec d) :=
  LinearMap.pi fun m ↦ (C.extend.flip (W m.val)) - vary β W m.val

theorem test_iff {u : Images n d} :
    u ∈ ker C.test ↔ ∀ m, m ≠ 0 → C.Agree u m := by
  rw [mem_ker]
  exact ⟨fun h m hm ↦ sub_eq_zero.mp (congrFun h ⟨m,hm⟩),
    fun h ↦ funext fun m ↦ sub_eq_zero.mpr (h _ m.property)⟩

theorem forced {D : Endom d} (h : D ∈ lawDerivations β) :
    C.extend (images W D) = D := by
  apply B.ext
  intro i
  rw [C.extend_basis,← C.on_words h (C.positive i),C.basis]

theorem necessary {D : Endom d} (h : D ∈ lawDerivations β) :
    images W D ∈ ker C.test := by
  rw [C.test_iff]
  intro m hm
  rw [Agree,C.forced h,C.on_words h hm]

theorem recover {u : Images n d} (h : u ∈ ker C.test) :
    images W (C.extend u) = u := by
  funext i
  change C.extend u (W (gen i)) = u i
  rw [(C.test_iff.mp h _ (gen_ne i) : C.extend u (W (gen i)) = _),vary_gen]

theorem sufficient {u : Images n d} (h : u ∈ ker C.test) :
    C.extend u ∈ lawDerivations β := by
  rw [mem_ker]
  apply B.ext
  intro i
  apply B.ext
  intro j
  have hi := C.positive i
  have hj := C.positive j
  have hn : C.label i + C.label j ≠ 0 := fun he ↦ hi (add_eq_zero.mp he).1
  have hh := C.test_iff.mp h _ hn
  rw [Agree,C.product hi hj,← C.mul hi hj,C.basis,C.basis] at hh
  rw [leibniz_apply,C.extend_basis,C.extend_basis,hh,add_sub_cancel_left,sub_self]
  rfl

def derivationEquiv : lawDerivations β ≃ₗ[ℂ] ker C.test :=
  LinearEquiv.ofLinear
    (((images W).domRestrict _).codRestrict _ fun D ↦ C.necessary D.property)
    ((C.extend.domRestrict _).codRestrict _ fun u ↦ C.sufficient u.property)
    (LinearMap.ext fun u ↦ Subtype.ext (C.recover u.property))
    (LinearMap.ext fun D ↦ Subtype.ext (C.forced D.property))

theorem test_rank : finrank ℂ (range C.test) + derivationDim β = n*d := by
  rw [derivationDim,C.derivationEquiv.finrank_eq,finrank_range_add_finrank_ker]
  simp [Images,finrank_pi_fintype,Vec]

section
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- Any collection of necessary linear equations gives a lower bound. -/
theorem lower (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, (∀ m, m ≠ 0 → C.Agree u m) → E u = 0) :
    finrank ℂ (range E) ≤ finrank ℂ (range C.test) :=
  rank_le_of_ker _ _ fun u hu ↦ mem_ker.mpr (h u (C.test_iff.mp hu))

/-- Any sufficient linear system gives an upper bound. -/
theorem upper (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, E u = 0 → ∀ m, m ≠ 0 → C.Agree u m) :
    finrank ℂ (range C.test) ≤ finrank ℂ (range E) :=
  rank_le_of_ker _ _ fun u hu ↦ C.test_iff.mpr (h u (mem_ker.mp hu))

theorem rank_eq (E : Images n d →ₗ[ℂ] Z)
    (h : ∀ u, E u = 0 ↔ ∀ m, m ≠ 0 → C.Agree u m) :
    finrank ℂ (range C.test) = finrank ℂ (range E) :=
  le_antisymm (C.upper E fun u ↦ (h u).mp) (C.lower E fun u ↦ (h u).mpr)

end

theorem presentation_rank {H : HF} {b : Law (radicalDim H)} {w : Powers n → Vec (radicalDim H)}
    {B : Basis I ℂ (Vec (radicalDim H))} (C : Chart b w B) (a : Classes H)
    (hn : embDim H = n) (ha : b ∈ orbit a) :
    Presentation.fiberDimension a = finrank ℂ (range C.test) := by
  have he := (class_dimensions a b ha).2
  rw [hn] at he
  exact Nat.add_right_cancel (he.trans C.test_rank.symm)

theorem fiber_rank {H : HF} {b : Law (radicalDim H)} {w : Powers n → Vec (radicalDim H)}
    {B : Basis I ℂ (Vec (radicalDim H))} (C : Chart b w B) (hn : embDim H = n) (hb : b ∈ X H) :
    Presentation.fiberDimension (ofLaw (H := H) ⟨b,hb⟩) = finrank ℂ (range C.test) :=
  C.presentation_rank _ hn ((eq_ofLaw_iff _ (⟨b,hb⟩ : Locus H)).mp rfl)

end Chart
end TerminalGeometry.Variation

end

end RelationRank

section CoordinateVariation

/-! Generator variations in binary and ternary coordinates. -/

noncomputable section
open HilbertModality Module
namespace TerminalGeometry.Variation

variable {d p q r i j k : ℕ} {β : Law d} {I : Type} {B : Basis I ℂ (Vec d)}

theorem pair_eq (m : Powers 2) : ![m 0,m 1] = m := by funext i; fin_cases i <;> rfl
theorem triple_eq (m : Powers 3) : ![m 0,m 1,m 2] = m := by funext i; fin_cases i <;> rfl

theorem pair_pos {m : Powers 2} (hm : m ≠ 0) : 0 < m 0 + m 1 := by
  simpa only [degree,Fin.sum_univ_two] using degree_pos hm

theorem triple_pos {m : Powers 3} (hm : m ≠ 0) : 0 < m 0 + m 1 + m 2 := by
  simpa only [degree,Fin.sum_univ_three] using degree_pos hm

theorem pair_ne (h : 0 < p+q) : (![p,q] : Powers 2) ≠ 0 := by
  intro he
  have hp : p = 0 := congrFun he 0
  have hq : q = 0 := congrFun he 1
  omega

theorem triple_ne (h : 0 < p+q+r) : (![p,q,r] : Powers 3) ≠ 0 := by
  intro he
  have hp : p = 0 := congrFun he 0
  have hq : q = 0 := congrFun he 1
  have hr : r = 0 := congrFun he 2
  omega

theorem degree_two (p q : ℕ) : degree ![p,q] = p+q := Fin.sum_univ_two _
theorem degree_three (p q r : ℕ) : degree ![p,q,r] = p+q+r := Fin.sum_univ_three _

theorem add_two (p q i j : ℕ) : ![p,q] + ![i,j] = ![p+i,q+j] := by
  funext a; fin_cases a <;> rfl

theorem add_three (p q r i j k : ℕ) : ![p,q,r] + ![i,j,k] = ![p+i,q+j,r+k] := by
  funext a; fin_cases a <;> rfl

def two (F : ℕ → ℕ → Vec d) (m : Powers 2) := F (m 0) (m 1)
def three (F : ℕ → ℕ → ℕ → Vec d) (m : Powers 3) := F (m 0) (m 1) (m 2)

@[simp] theorem two_pair (F : ℕ → ℕ → Vec d) (p q) : two F ![p,q] = F p q := rfl

@[simp] theorem three_triple (F : ℕ → ℕ → ℕ → Vec d) (p q r) :
    three F ![p,q,r] = F p q r := rfl

theorem vary_two (β : Law d) (F : ℕ → ℕ → Vec d) (u : Images 2 d) (h : 2 ≤ p+q) :
    vary β (two F) ![p,q] u = (p : ℂ) • β (F (p-1) q) (u 0) +
      (q : ℂ) • β (F p (q-1)) (u 1) := by
  have ha : (![p,q] : Powers 2) - gen 0 = ![p-1,q] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hb : (![p,q] : Powers 2) - gen 1 = ![p,q-1] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  rw [vary_apply,Fin.sum_univ_two,ha,hb,act,if_neg (pair_ne (by omega)),act,
    if_neg (pair_ne (by omega))]
  rfl

theorem vary_three (β : Law d) (F : ℕ → ℕ → ℕ → Vec d) (u : Images 3 d) (h : 2 ≤ p+q+r) :
    vary β (three F) ![p,q,r] u = (p : ℂ) • β (F (p-1) q r) (u 0) +
      (q : ℂ) • β (F p (q-1) r) (u 1) + (r : ℂ) • β (F p q (r-1)) (u 2) := by
  have ha : (![p,q,r] : Powers 3) - gen 0 = ![p-1,q,r] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hb : (![p,q,r] : Powers 3) - gen 1 = ![p,q-1,r] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have hc : (![p,q,r] : Powers 3) - gen 2 = ![p,q,r-1] := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  rw [vary_apply,Fin.sum_univ_three,ha,hb,hc,act,if_neg (triple_ne (by omega)),act,
    if_neg (triple_ne (by omega)),act,if_neg (triple_ne (by omega))]
  rfl

/-- A listing of the standard words and the product rule suffice to use
the generator test, regardless of how nonstandard words are reduced. -/
def pairChart (B : Basis I ℂ (Vec d)) (β : Law d) (F : ℕ → ℕ → Vec d)
    (x y : I → ℕ) (hc : ∀ a b, β a b = β b a) (ha : ∀ a b c, β (β a b) c = β a (β b c))
    (hm : ∀ {p q i j}, 0 < p+q → 0 < i+j → β (F p q) (F i j) = F (p+i) (q+j))
    (hp : ∀ a, 0 < x a + y a) (hb : ∀ a, F (x a) (y a) = B a) :
    Chart β (two F) B where
  comm := hc
  assoc := ha
  mul h k := hm (pair_pos h) (pair_pos k)
  label a := ![x a, y a]
  positive a := pair_ne (hp a)
  basis := hb

def tripleChart (B : Basis I ℂ (Vec d)) (β : Law d) (F : ℕ → ℕ → ℕ → Vec d)
    (x y z : I → ℕ) (hc : ∀ a b, β a b = β b a) (ha : ∀ a b c, β (β a b) c = β a (β b c))
    (hm : ∀ {p q r i j k}, 0 < p+q+r → 0 < i+j+k →
      β (F p q r) (F i j k) = F (p+i) (q+j) (r+k))
    (hp : ∀ a, 0 < x a + y a + z a) (hb : ∀ a, F (x a) (y a) (z a) = B a) :
    Chart β (three F) B where
  comm := hc
  assoc := ha
  mul h k := hm (triple_pos h) (triple_pos k)
  label a := ![x a, y a, z a]
  positive a := triple_ne (hp a)
  basis := hb

theorem pair_forall {P : Powers 2 → Prop} :
    (∀ m, m ≠ 0 → P m) ↔ ∀ p q, 0 < p+q → P ![p,q] :=
  ⟨fun h _ _ hp ↦ h _ (pair_ne hp),fun h m hm ↦ pair_eq m ▸ h _ _ (pair_pos hm)⟩

theorem triple_forall {P : Powers 3 → Prop} :
    (∀ m, m ≠ 0 → P m) ↔ ∀ p q r, 0 < p+q+r → P ![p,q,r] :=
  ⟨fun h _ _ _ hp ↦ h _ (triple_ne hp),fun h m hm ↦ triple_eq m ▸ h _ _ _ (triple_pos hm)⟩

end TerminalGeometry.Variation

end

end CoordinateVariation

section ScalarVariation

/-!
# Relations with values in the last power

If a relation takes a word to a multiple of a word in the last nonzero
degree, differentiation of any proper multiple is automatic. The same
argument applies in any embedding dimension.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace TerminalGeometry.Variation
variable {n d e : ℕ} {β : Law d} {W : Powers n → Vec d} {I : Type} {B : Basis I ℂ (Vec d)}

theorem top_kill (he : powerFromOne β e = ⊥) (hp : 0 < e)
    (v : Vec d) {z : Vec d} (hz : z ∈ powerFromOne β (e-1)) : β v z = 0 := by
  have h := law_mul_mem v hz
  rwa [Nat.sub_add_cancel hp,he,Submodule.mem_bot] at h

namespace Chart
variable (C : Chart β W B) {u : Images n d} {m k t : Powers n}

theorem agree_multiple (he : powerFromOne β e = ⊥) (hp : 0 < e)
    (hm : m ≠ 0) (hk : k ≠ 0)
    (hu : C.Agree u m) (ht : C.Agree u t) (hd : degree t = e)
    {c : ℂ} (h : W m = c • W t) : C.Agree u (m+k) := by
  obtain ⟨hw,hv⟩ := C.filtration u (m := t) (t := e-1) (by omega)
  rw [Agree,← C.mul hm hk,C.product hm hk,← show C.extend u (W m) = _ from hu,
    h,map_smul (C.extend u),show C.extend u (W t) = _ from ht]
  rw [C.comm _ (W k),top_kill he hp _ (Submodule.smul_mem _ _ hw),map_zero,
    C.comm _ (W k),top_kill he hp _ (Submodule.smul_mem _ _ hv),
    C.comm _ (vary β W k u),top_kill he hp _ (Submodule.smul_mem _ _ hw),zero_add]

end Chart

theorem basis_image (B : Basis I ℂ (Vec d)) (f : Vec d →ₗ[ℂ] Vec d)
    {S : Submodule ℂ (Vec d)} (h : ∀ i, f (B i) ∈ S) (v : Vec d) : f v ∈ S := by
  have hl : ⊤ ≤ S.comap f := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hl Submodule.mem_top
end TerminalGeometry.Variation

end

end ScalarVariation

section ScalarRelations

/-!
# Full binary growth followed by ones

For any starting degree d at least two, the d mixed products of degree d
give all the equations. Only the first equation can take values outside
the last power.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace TerminalGeometry.ScalarTail
open Variation

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)

def chart (hd : 2 ≤ d) (he : d ≤ e) : Chart (law B c) (two (W B c)) B :=
  pairChart B _ _ xp yp (comm B c) (assoc B c hd he) (mul B c hd he) pos (W_basis B c)

def rate (p q : ℕ) := vary (law B c) (two (W B c)) ![p,q]

def error (q : ℕ) := rate B c (d-q) q - c q • rate B c e 0

def relations : Images 2 m →ₗ[ℂ] (Fin d → Vec m) :=
  LinearMap.pi fun i ↦ error B c (i.val+1)

variable {B c}
variable (hd : 2 ≤ d) (he : d ≤ e)

theorem pure_agree (u : Images 2 m) (hp : 0 < p) (hp' : p ≤ e) :
    (chart B c hd he).Agree u ![p,0] := by
  have h := (chart B c hd he).agree_label u (.inl ⟨p-1,by omega⟩)
  change (chart B c hd he).Agree u ![p-1+1,0] at h
  rwa [Nat.sub_add_cancel hp] at h

theorem mixed_agree (u : Images 2 m) (hq : 0 < q) (hl : p+q < d) :
    (chart B c hd he).Agree u ![p,q] := by
  let i : Idx e d := .inr (mixed p q hq hl)
  have h := (chart B c hd he).agree_label u i
  change (chart B c hd he).Agree u ![xp i,yp i] at h
  rwa [show xp i = p from xp_mixed hq hl,show yp i = q from yp_mixed hq hl] at h

theorem edge_agree (u : Images 2 m) (hq : 0 < q) (hl : p+q = d) :
    (chart B c hd he).Agree u ![p,q] ↔ error B c q u = 0 := by
  have ht := pure_agree (B := B) (c := c) hd he u (show 0 < e by omega) le_rfl
  rw [Chart.Agree,two_pair,W_zero] at ht
  rw [Chart.Agree,two_pair,W_edge B c hq hl,map_smul,ht,error,sub_apply,smul_apply,
    sub_eq_zero,show d-q = p by omega]
  exact eq_comm

theorem last_rank (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e)
    (t : ℕ) (ht : d-1 ≤ t) : finrank ℂ (powerFromOne (law B c) t) = e-t := by
  let f : Fin (e-t) ≃ {i : Idx e d // t ≤ degree i} :=
    { toFun := fun i ↦ ⟨.inl ⟨i.val+t,by omega⟩,show t ≤ i.val+t by omega⟩
      invFun := fun i ↦ ⟨degree i.val-t,by
        rcases i with ⟨i|⟨j,i⟩,h⟩
        · change t ≤ i.val at h
          change i.val-t < e-t
          omega
        · change t ≤ j.val at h
          omega⟩
      left_inv := fun i ↦ Fin.ext (by simp [degree])
      right_inv := fun i ↦ by
        rcases i with ⟨i|⟨j,i⟩,h⟩
        · change t ≤ i.val at h
          apply Subtype.ext
          exact congrArg Sum.inl (Fin.ext (show i.val-t+t = i.val by omega))
        · change t ≤ j.val at h
          omega }
  rw [powers B c hd he,Words.layer_rank,← Nat.card_congr f,Nat.card_fin]

theorem stop_power (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    powerFromOne (law B c) e = ⊥ := by
  rw [← Submodule.finrank_eq_zero,last_rank B c hd he _ (by omega),Nat.sub_self]

theorem all_relations (u : Images 2 m) (hu : relations B c u = 0) (hq : 0 < q)
    (hq' : q ≤ d) : (chart B c hd he).Agree u ![d-q,q] := by
  rw [edge_agree hd he u hq (Nat.sub_add_cancel hq')]
  have hh : error B c (q-1+1) u = 0 := congrFun hu ⟨q-1,by omega⟩
  rwa [Nat.sub_add_cancel hq] at hh

theorem agree_above (u : Images 2 m) (hu : relations B c u = 0) (hq : 0 < q)
    (hl : d < p+q) : (chart B c hd he).Agree u ![p,q] := by
  let j := min d q
  have hj : 0 < j := by unfold j; omega
  have hj' : j ≤ d := min_le_left _ _
  have hq' : j ≤ q := min_le_right _ _
  have hh : d-j ≤ p := by unfold j; omega
  have heq : ![p,q] = ![d-j,j] + ![p-(d-j),q-j] := by
    rw [add_two,Nat.add_sub_of_le hh,Nat.add_sub_of_le hq']
  rw [heq]
  refine (chart B c hd he).agree_multiple (stop_power B c hd he) (by omega)
    (pair_ne (by omega)) (pair_ne (by omega)) (all_relations hd he u hu hj hj')
    (pure_agree hd he u (show 0 < e by omega) le_rfl) (degree_two _ _) (c := c j) ?_
  rw [two_pair,two_pair,W_edge B c hj (Nat.sub_add_cancel hj'),W_zero]

theorem relations_iff (u : Images 2 m) :
    relations B c u = 0 ↔ ∀ v, v ≠ 0 → (chart B c hd he).Agree u v := by
  rw [pair_forall]
  constructor
  · intro hu p q h₀
    by_cases hm : e < p+q
    · exact (chart B c hd he).agree_high (stop_power B c hd he) u (by rwa [degree_two])
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · exact pure_agree hd he u h₀ (by omega)
    rcases lt_trichotomy (p+q) d with hl|hl|hl
    · exact mixed_agree hd he u hq hl
    · rw [show p = d-q by omega]
      exact all_relations hd he u hu hq (by omega)
    exact agree_above hd he u hu hq hl
  intro hi
  funext i
  exact (edge_agree hd he u (Nat.succ_pos i.val) (Nat.sub_add_cancel i.isLt)).mp
    (hi _ _ (by omega))

theorem test_rank (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    finrank ℂ (range (chart B c hd he).test) = finrank ℂ (range (relations B c)) :=
  (chart B c hd he).rank_eq _ (relations_iff hd he)

end TerminalGeometry.ScalarTail

end

end ScalarRelations

section ScalarBounds

/-! Uniform bounds for the dimension of every binary scalar-tail table. -/

noncomputable section
open HilbertModality Module LinearMap
namespace TerminalGeometry.ScalarTail
open Variation

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)
variable (hd : 2 ≤ d) (he : d ≤ e)
include hd he

theorem last_product (hq : 0 < q) (hl : d-1 ≤ p+q) (v : Vec m) :
    law B c (W B c p q) v ∈ powerFromOne (law B c) (e-1) := by
  apply basis_image B (law B c (W B c p q)) _ v
  intro i
  have hi := pos i
  rw [← W_basis B c i,mul B c hd he (by omega) hi]
  by_cases h : p+xp i+(q+yp i) = d
  · rw [W_edge B c (by omega) h]
    apply Submodule.smul_mem
    rw [← W_zero B c]
    exact reach B c hd he (by omega)
  rw [W_stop B c (by omega) (by omega)]
  exact Submodule.zero_mem _

theorem error_first (u : Images 2 m) (hq : q ≤ d) :
    error B c q u ∈ powerFromOne (law B c) (d-1) := by
  rw [error,sub_apply,smul_apply]
  exact Submodule.sub_mem _
    ((chart B c hd he).filtration u (m := ![d-q,q]) (by rw [degree_two]; omega)).2
    (Submodule.smul_mem _ _ ((chart B c hd he).filtration u
      (m := ![e,0]) (by rw [degree_two]; omega)).2)

theorem error_rest (u : Images 2 m) (hq : 2 ≤ q) (hq' : q ≤ d) :
    error B c q u ∈ powerFromOne (law B c) (e-1) := by
  rw [error,sub_apply,smul_apply,rate,vary_two _ _ _ (by omega)]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
  · exact last_product B c hd he (by omega) (by omega) _
  · exact last_product B c hd he (by omega) (by omega) _
  · exact ((chart B c hd he).filtration u (m := ![e,0]) (by rw [degree_two]; omega)).2

theorem rank_upper : finrank ℂ (range (relations B c)) ≤ e := by
  let S := fun i : Fin d ↦ powerFromOne (law B c) (if i.val = 0 then d-1 else e-1)
  have hs (u : Images 2 m) (i : Fin d) : relations B c u i ∈ S i := by
    change error B c (i.val+1) u ∈ S i
    dsimp [S]
    split
    · exact error_first B c hd he u i.isLt
    · exact error_rest B c hd he u (by omega) i.isLt
  apply (rank_pi_bound _ S hs).trans
  have hr (i : Fin d) : finrank ℂ (S i) = 1 + if i.val = 0 then e-d else 0 := by
    let t := if i.val = 0 then d-1 else e-1
    have ht : d-1 ≤ t := by unfold t; split <;> omega
    refine (last_rank B c hd he t ht).trans ?_
    unfold t
    split <;> omega
  simp only [hr,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  let z : Fin d := ⟨0,by omega⟩
  have hz (i : Fin d) : i.val = 0 ↔ i = z := by rw [Fin.ext_iff]
  simp only [hz,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  omega

/-- Varying y by a pure power differentiates the first equation onto
the entire tail. The coefficient of x^e on the right may be arbitrary. -/
theorem rank_lower : e-d+1 ≤ finrank ℂ (range (relations B c)) := by
  have hl : powerFromOne (law B c) (d-1) ≤ range (error B c 1) := by
    rw [powers B c hd he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i|⟨j,i⟩,hi,rfl⟩
    · change d-1 ≤ i.val at hi
      let n := i.val+1-(d-1)
      have hn : 0 < n := by dsimp [n]; omega
      have hh : d-1+n = i.val+1 := by dsimp [n]; omega
      refine ⟨![0,P B n],?_⟩
      rw [error,sub_apply,smul_apply,rate,rate,vary_two _ _ _ (by omega),vary_two _ _ _ (by omega)]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,smul_zero,Nat.cast_zero,
        zero_smul,zero_add,Nat.cast_one,one_smul,sub_zero,Nat.sub_self,W_zero]
      rw [pp B c hd he (by omega) hn,hh,P_basis]
    change d-1 ≤ j.val at hi
    omega
  have hr := Submodule.finrank_mono hl
  rw [last_rank B c hd he _ le_rfl,show e-(d-1) = e-d+1 by omega] at hr
  apply hr.trans
  refine rank_le_of_ker _ _ ?_
  intro u hu
  exact mem_ker.mpr (congrFun (mem_ker.mp hu) ⟨0,by omega⟩)

end TerminalGeometry.ScalarTail

end

end ScalarBounds

section ScalarEuler

/-!
# Terminal binary relations have rank at most three

With no tail past degree d, only the images of x and y modulo
the radical square matter. Their scalar part infinitesimally
rescales every homogeneous relation by the same factor d.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace TerminalGeometry.ScalarTail
open Variation

variable {d m p q : ℕ} (B : Frame d d m) (c : Coeff) (hd : 2 ≤ d)

def xi : Idx d d := .inl ⟨0,by omega⟩
def yi : Idx d d := .inr ⟨⟨0,by omega⟩,⟨0,Nat.zero_lt_succ _⟩⟩

theorem high_degree (i : Idx d d) (hx : i ≠ xi hd) (hy : i ≠ yi hd) :
    2 ≤ xp i + yp i := by
  rw [degree_eq]
  rcases i with i|⟨j,i⟩
  · have : i.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
    simp only [degree]
    omega
  have h0 : 0 < d-1 := by omega
  have hj : j.val ≠ 0 := by
    intro h
    obtain rfl : j = ⟨0,h0⟩ := Fin.ext h
    obtain rfl : i = ⟨0,Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
    exact hy rfl
  simp only [degree]
  omega

include hd in
theorem mul_terminal (h : p+q+1 = d) (v : Vec m) :
    law B c (W B c p q) v =
      B.coord (xi hd) v • W B c (p+1) q + B.coord (yi hd) v • W B c p (q+1) := by
  have he : law B c (W B c p q) =
      (B.coord (xi hd)).smulRight (W B c (p+1) q) +
      (B.coord (yi hd)).smulRight (W B c p (q+1)) := by
    apply B.ext
    intro i
    rw [add_apply,smulRight_apply,smulRight_apply,Basis.coord_apply,Basis.coord_apply,
      Basis.repr_self,← W_basis B c i,mul B c hd le_rfl (by omega) (pos i)]
    by_cases hx : i = xi hd
    · subst i
      simp [xi,yi,xp,yp,Finsupp.single_apply]
    by_cases hy : i = yi hd
    · subst i
      simp [xi,yi,xp,yp,Finsupp.single_apply]
    have hi := high_degree hd i hx hy
    rw [W_high B c le_rfl (by omega)]
    simp [Finsupp.single_apply,hx,hy]
  exact LinearMap.congr_fun he v


def projectivePart : Images 2 m →ₗ[ℂ] (Fin 3 → ℂ) :=
  let x : Fin 2 → Images 2 m →ₗ[ℂ] ℂ := fun i ↦ (B.coord (xi hd)).comp (proj i)
  let y : Fin 2 → Images 2 m →ₗ[ℂ] ℂ := fun i ↦ (B.coord (yi hd)).comp (proj i)
  LinearMap.pi ![y 0,x 1,y 1 - x 0]

theorem rate_euler {u : Images 2 m} (hu : projectivePart B hd u = 0) (h : p+q = d) :
    rate B c p q u = (d : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
  have hy : B.coord (yi hd) (u 0) = 0 := congrFun hu 0
  have hx : B.coord (xi hd) (u 1) = 0 := congrFun hu 1
  have he : B.coord (yi hd) (u 1) = B.coord (xi hd) (u 0) :=
    sub_eq_zero.mp (congrFun hu 2)
  rw [rate,vary_two _ _ _ (by omega)]
  have h₁ : (p : ℂ) • law B c (W B c (p-1) q) (u 0) =
      (p : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
    rcases Nat.eq_zero_or_pos p with rfl|hp
    · simp
    rw [mul_terminal B c hd (by omega),hy,zero_smul,add_zero,Nat.sub_add_cancel hp]
  have h₂ : (q : ℂ) • law B c (W B c p (q-1)) (u 1) =
      (q : ℂ) • (B.coord (xi hd) (u 0) • W B c p q) := by
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · simp
    rw [mul_terminal B c hd (by omega),hx,zero_smul,zero_add,he,Nat.sub_add_cancel hq]
  rw [h₁,h₂,← add_smul,← Nat.cast_add,h]

include hd in
theorem rank_projective : finrank ℂ (range (relations B c)) ≤ 3 := by
  refine (rank_le_of_ker _ (projectivePart B hd) ?_).trans
    ((Submodule.finrank_le _).trans (by rw [finrank_pi,Fintype.card_fin]))
  intro u hu
  rw [mem_ker] at hu ⊢
  funext i
  change error B c (i.val+1) u = 0
  have hi : i.val+1 ≤ d := i.isLt
  rw [error,sub_apply,smul_apply,rate_euler B c hd hu (Nat.sub_add_cancel hi),
    rate_euler B c hd hu (Nat.add_zero d),W_edge B c (by omega) (Nat.sub_add_cancel hi),
    W_zero]
  rw [smul_comm (B.coord _ _) (c _),smul_comm (d : ℂ) (c _),sub_self]

end TerminalGeometry.ScalarTail

end

end ScalarEuler

section ScalarTerminalBound

/-!
# Presentation orbit bounds for a binary algebra given by a scalar table
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry
open Presentation

theorem ScalarTail.terminal_bounds {H : HF} {d : ℕ}
    (B : ScalarTail.Frame d d (radicalDim H)) (c : ScalarTail.Coeff)
    (hd : 2 ≤ d) (hn : embDim H = 2) (hm : ScalarTail.law B c ∈ X H) :
    1 ≤ fiberDimension (ofLaw (H := H) ⟨ScalarTail.law B c,hm⟩) ∧
    fiberDimension (ofLaw (H := H) ⟨ScalarTail.law B c,hm⟩) ≤ 3 := by
  rw [(ScalarTail.chart B c hd le_rfl).fiber_rank hn hm,ScalarTail.test_rank]
  simpa only [Nat.sub_self] using And.intro
    (ScalarTail.rank_lower B c hd le_rfl) (ScalarTail.rank_projective B c hd)

end TerminalGeometry

end

end ScalarTerminalBound

section QuarticDimensions

/-!
# Exact orbit and derivation dimensions at a terminal quartic
-/

noncomputable section
open HilbertModality
namespace TerminalGeometry.TerminalQuartic

open Presentation Vertex

theorem bounds (v : Vertex) :
    1 ≤ fiberDimension (diagram v) ∧ fiberDimension (diagram v) ≤ 3 := by
  have h := diagram_has v
  obtain ⟨t,ht⟩ := nonzero_chart (h.ne_zero (diagram v).out.property)
  rw [(chart_iff _ ht).mp (h.shear t)]
  exact ScalarTail.terminal_bounds (H := H) frame _ (by decide) rfl (mem _)

theorem along {t : Option ℂ} {m : Vertex}
    (h₁ : edge m Vertex.pure) (h₂ : edge (regular t) m) :
    fiberDimension (diagram Vertex.pure) = 1 ∧ fiberDimension (diagram m) = 2 ∧
    fiberDimension (diagram (regular t)) = 3 := by
  have h₀ := (bounds Vertex.pure).1
  have h₃ := (bounds (regular t)).2
  have hu := fiberDimension_strictMono H (diagram.strictMono ((cover_iff _ _).mpr h₁).lt)
  have hv := fiberDimension_strictMono H (diagram.strictMono ((cover_iff _ _).mpr h₂).lt)
  omega

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v := by
  cases v with
  | pure => exact (along (t := none) (m := triple) trivial trivial).1
  | triple => exact (along (t := none) (m := triple) trivial trivial).2.1
  | double => exact (along (t := some special) (m := double) trivial rfl).2.1
  | regular t => exact (along (t := t) (m := triple) trivial trivial).2.2

namespace Relation

abbrev K : HF := [1,2,3,4,4]

theorem complement : Terminal.Paired H K :=
  Terminal.paired (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) (by decide) rfl

/-- The complementary quartic has the same order, including all cover relations. -/
def diagram : Vertex ≃o Classes K := TerminalQuartic.diagram.trans complement.orderIso

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (complement.arrow_iff (TerminalQuartic.diagram v) (TerminalQuartic.diagram w)).trans
    (TerminalQuartic.arrow_iff v w)

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v :=
  (complement.fiber_eq (TerminalQuartic.diagram v)).trans (TerminalQuartic.dimensions v)

end Relation
end TerminalGeometry.TerminalQuartic

end

end QuarticDimensions
