import HilbertModality.Terminal.SegreRegular
import Mathlib.LinearAlgebra.Eigenspace.Basic

section SegreStep

/-! One nilpotent block on the standard coordinates, including dimension zero. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}

def step (K : Type*) [Field K] (m : ℕ) : End K (Fin m → K) where
  toFun x i := if h : i.val+1 < m then x ⟨i.val+1,h⟩ else 0
  map_add' := by intros; funext i; simp [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext i; simp [Pi.smul_apply]

theorem step_power (x : Fin m → K) (j : ℕ) (i : Fin m) :
    (step K m ^ j) x i = if h : i.val+j < m then x ⟨i.val+j,h⟩ else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',End.mul_apply]
    change (if h : i.val+1 < m then (step K m ^ j) x ⟨i.val+1,h⟩ else 0) = _
    by_cases hi : i.val+1 < m
    · rw [dif_pos hi,ih]
      simp only [Nat.add_assoc,add_comm 1 j]
    rw [dif_neg hi,dif_neg (by omega)]

theorem step_nil (x : Fin m → K) : (step K m ^ m) x = 0 := by
  funext i
  rw [step_power,dif_neg (by omega)]
  rfl

theorem ker_step (x : Fin m → K) (j : ℕ) :
    x ∈ ker (step K m ^ j) ↔ ∀ i : Fin m, j ≤ i.val → x i = 0 := by
  rw [mem_ker]
  constructor
  · intro h i hi
    let k : Fin m := ⟨i.val-j,by omega⟩
    have he : k.val+j = i.val := Nat.sub_add_cancel hi
    have hk : k.val+j < m := he ▸ i.isLt
    have hh := congrFun h k
    rw [step_power,dif_pos hk,show (⟨k.val+j,hk⟩ : Fin m) = i from Fin.ext he] at hh
    exact hh
  intro h
  funext i
  rw [step_power]
  split
  · exact h _ (Nat.le_add_left _ _)
  rfl

def truncate (K : Type*) [Field K] (m j : ℕ) :
    ker (step K m ^ j) →ₗ[K] (Fin (min j m) → K) where
  toFun x i := x.val ⟨i.val,lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem step_nullity (K : Type*) [Field K] (m j : ℕ) :
    finrank K (ker (step K m ^ j)) = min j m := by
  have hf : Function.Bijective (truncate K m j) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      funext i
      by_cases hi : j ≤ i.val
      · exact (ker_step _ _).mp x.property i hi
      exact congrFun hx ⟨i.val,by omega⟩
    intro y
    let x : Fin m → K := fun i ↦ if h : i.val < min j m then y ⟨i.val,h⟩ else 0
    have hx : x ∈ ker (step K m ^ j) :=
      (ker_step _ _).mpr fun i hi ↦ dif_neg (by omega)
    refine ⟨⟨x,hx⟩,?_⟩
    funext i
    exact dif_pos i.isLt
  simpa using (LinearEquiv.ofBijective _ hf).finrank_eq

end TerminalGeometry.Segre

end

end SegreStep

section SegreJordan

/-! Realizing a one-entry list over the ground field. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}
variable {s t : K}

def jordan (t : K) (m : ℕ) : End K (Fin m → K) := step K m + t • 1

theorem jordan_shift (t : K) (m : ℕ) : shift (jordan t m) t = step K m :=
  add_sub_cancel_right _ _

theorem jordan_injective (hs : s ≠ t) (m : ℕ) : Function.Injective (shift (jordan t m) s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he : step K m x = (s-t) • x := by
    rw [shift_apply,jordan,add_apply,smul_apply,End.one_apply,sub_eq_zero] at hx
    rw [sub_smul]
    exact eq_sub_of_add_eq hx
  have hp (j : ℕ) : (step K m ^ j) x = (s-t)^j • x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,he,smul_smul,pow_succ]
  exact (smul_eq_zero.mp ((hp m).symm.trans (step_nil x))).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr hs))

theorem jordan_record (t : K) (hm : 0 < m) : Records (jordan t m) [(t,m)] := by
  refine ⟨by simp [hm],by simp,fun s j ↦ ?_⟩
  by_cases hs : s = t
  · subst s
    rw [jordan_shift,step_nullity]
    simp
  have hi : Function.Injective (shift (jordan t m) s ^ j) := by
    intro x y h
    rw [End.pow_apply,End.pow_apply] at h
    exact (jordan_injective hs m).iterate j h
  rw [ker_eq_bot.mpr hi]
  simp [Ne.symm hs]

end TerminalGeometry.Segre

end

end SegreJordan

section SegrePairing

/-! The anti-diagonal pairing is nondegenerate and makes the block self-adjoint. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}

def anti (K : Type*) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] Dual K (Fin m → K) :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i : Fin m, x i * y i.rev)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])

theorem anti_apply (x y : Fin m → K) :
    anti K m x y = ∑ i : Fin m, x i*y i.rev := rfl

theorem anti_symm (x y : Fin m → K) : anti K m x y = anti K m y x := by
  rw [anti_apply,anti_apply,← Equiv.sum_comp (Fin.revPerm (n := m)) (fun i ↦ y i*x i.rev)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change x i*y i.rev = y i.rev*x i.rev.rev
    rw [Fin.rev_rev,mul_comm]

theorem anti_left (x : Fin m → K) (i : Fin m) :
    anti K m (Pi.single i 1) x = x i.rev := by
  simp [anti_apply,Pi.single_apply]

theorem anti_injective (K : Type*) [Field K] (m : ℕ) :
    Function.Injective (anti K m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  have he := anti_left x i.rev
  rw [anti_symm,hx,LinearMap.zero_apply,Fin.rev_rev] at he
  exact he.symm

theorem anti_step (x y : Fin m → K) :
    anti K m (step K m x) y = anti K m x (step K m y) := by
  have hl : (anti K m).comp (step K m) = (anti K m).compl₁₂ id (step K m) := by
    apply (Pi.basisFun K (Fin m)).ext
    intro i
    apply (Pi.basisFun K (Fin m)).ext
    intro j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.compl₁₂_apply,id_apply]
    rw [anti_symm,anti_left,anti_left]
    simp only [step,coe_mk,AddHom.coe_mk,Pi.single_apply]
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff,Fin.val_rev] at *; omega)
  exact DFunLike.congr_fun (DFunLike.congr_fun hl x) y

theorem anti_jordan (t : K) (x y : Fin m → K) :
    anti K m (jordan t m x) y = anti K m x (jordan t m y) := by
  simp only [jordan,add_apply,smul_apply,End.one_apply,map_add,map_smul,anti_step]

end TerminalGeometry.Segre

end

end SegrePairing

section SegreSum

/-! Orthogonal sums concatenate block lists. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

theorem shift_prod (T : End K U) (S : End K V) (t : K) (j : ℕ) :
    shift (T.prodMap S) t ^ j = (shift T t ^ j).prodMap (shift S t ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',ih,pow_succ',pow_succ']
    rfl

def prodSpace (P : Submodule K U) (Q : Submodule K V) :
    ↥(P.prod Q) ≃ₗ[K] (P × Q) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun y := ⟨(y.1.val,y.2.val),⟨y.1.property,y.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.prod (h : Records T L) (k : Records S M) :
    Records (T.prodMap S) (L ++ M) := by
  refine ⟨(valid_append ..).mpr ⟨h.pos,k.pos⟩,?_,fun t j ↦ ?_⟩
  · rw [size_append,h.dim,k.dim,finrank_prod]
  rw [profile_append,shift_prod,ker_prodMap,(prodSpace _ _).finrank_eq,
    finrank_prod,h.eqn,k.eqn]

theorem Records.transfer (h : Records T L) (he : Similar T S) : Records S L := by
  have hd : finrank K U = finrank K V := by
    obtain ⟨e,_⟩ := he
    exact e.finrank_eq
  refine ⟨h.pos,h.dim.trans hd,fun t j ↦ ?_⟩
  have heq := h.balance t j
  rw [he.ranks_eq,h.dim,hd] at heq
  exact Nat.add_left_cancel (heq.trans (shift S t ^ j).finrank_range_add_finrank_ker.symm)

end TerminalGeometry.Segre

end

end SegreSum

section SegrePairSum

/-! An explicit symmetric form making each sum self-adjoint. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

def Admits (T : End K U) : Prop :=
  ∃ B : U →ₗ[K] Dual K U, Function.Injective B ∧
    (∀ x y, B x y = B y x) ∧ ∀ x y, B (T x) y = B x (T y)

theorem Admits.transfer (h : Admits T) (he : Similar T S) : Admits S := by
  obtain ⟨B,hi,hs,ht⟩ := h
  obtain ⟨e,he⟩ := he
  refine ⟨B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,?_,fun _ _ ↦ hs _ _,?_⟩
  · intro x y hxy
    apply e.symm.injective
    apply hi
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := e.symm.surjective z
    exact DFunLike.congr_fun hxy v
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  simp only [compl₁₂_apply,LinearEquiv.coe_coe,← he,LinearEquiv.symm_apply_apply,ht]

theorem Admits.prod (h : Admits T) (k : Admits S) : Admits (T.prodMap S) := by
  obtain ⟨B,hi,hs,ht⟩ := h
  obtain ⟨C,hi',hs',ht'⟩ := k
  let P := B.compl₁₂ (fst K U V) (fst K U V) + C.compl₁₂ (snd K U V) (snd K U V)
  have hp (x y : U × V) : P x y = B x.1 y.1 + C x.2 y.2 := rfl
  refine ⟨P,?_,fun x y ↦ ?_,fun x y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hz (y : U × V) : B x.1 y.1 + C x.2 y.2 = 0 := by rw [← hp,hx]; rfl
    apply Prod.ext
    · apply hi
      exact LinearMap.ext fun y ↦ by simpa using hz (y,0)
    apply hi'
    exact LinearMap.ext fun y ↦ by simpa using hz (0,y)
  · rw [hp,hp,hs,hs' x.2]
  rw [hp,hp,prodMap_apply,prodMap_apply]
  exact congrArg₂ (· + ·) (ht _ _) (ht' _ _)

theorem admits_block (t : K) (m : ℕ) : Admits (jordan t m) :=
  ⟨anti K m,anti_injective K m,anti_symm,anti_jordan t⟩

theorem transport (T : End K U) (e : U ≃ₗ[K] V) : Similar T (e.conj T) :=
  ⟨e,fun x ↦ by rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]⟩

end TerminalGeometry.Segre

end

end SegrePairSum

section SegreRealize

/-! Symmetric realization of arbitrary block lists, and of every split similarity class. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

theorem empty_record (K : Type*) [Field K] :
    Records (jordan (0 : K) 0) [] := by
  refine ⟨valid_nil,by simp,fun t j ↦ ?_⟩
  exact (finrank_zero_iff.mpr inferInstance).symm

theorem realize (h : valid L) :
    ∃ T : End K (Fin (size L) → K), Records T L ∧ Admits T := by
  induction L with
  | nil => exact ⟨jordan 0 0,empty_record K,admits_block _ _⟩
  | cons x L ih =>
    obtain ⟨t,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h
    obtain ⟨S,hs,hb⟩ := ih hL
    let T := (jordan t m).prodMap S
    let e := LinearEquiv.ofFinrankEq (R := K)
      ((Fin m → K) × (Fin (size L) → K)) (Fin (size ((t,m)::L)) → K)
      (by simp [finrank_prod])
    have he := transport T e
    exact ⟨_,((jordan_record t hm).prod hs).transfer he,
      ((admits_block t m).prod hb).transfer he⟩

theorem Records.admits [FiniteDimensional K U] [IsAlgClosed K] (h : Records T L) :
    Admits T := by
  obtain ⟨S,hs,hb⟩ := realize h.pos
  exact hb.transfer ((hs.similar_iff h).mpr (List.Perm.refl L))

theorem admits [FiniteDimensional K U] [IsAlgClosed K] (T : End K U) :
    Admits T := by
  obtain ⟨L,h⟩ := record T
  exact h.admits

end TerminalGeometry.Segre

end

end SegreRealize

section QuadraticRestriction

/-! Rectangular changes of generators and outputs, without rank conditions. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

def pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p) :
    Projection m p :=
  lift (((tensor A).compl₁₂ f f).compr₂ g) (fun x y ↦ congrArg g (tensor_symm A (f x) (f y)))

theorem tensor_pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (x y : Vec m) : tensor (pull A f g) x y = g (tensor A (f x) (f y)) :=
  by rw [tensor_apply,pull,lift_mul]; rfl

theorem pull_id (A : Projection n q) : pull A LinearMap.id LinearMap.id = A :=
  hom_ext fun x y ↦ tensor_pull A _ _ x y

theorem pull_comp (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n)
    (g : Vec q →ₗ[ℂ] Vec p) (u : Vec r →ₗ[ℂ] Vec m) (v : Vec p →ₗ[ℂ] Vec s) :
    pull (pull A f g) u v = pull A (f.comp u) (v.comp g) := by
  apply hom_ext
  intro x y
  rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,tensor_pull]
  rfl

def restrictLaw (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (z : Law (n+q)) : Law (m+p) :=
  let F := (left n q).comp (f.comp (front m p))
  let G := (right m p).comp (g.comp (back n q))
  (z.compl₁₂ F F).compr₂ G

theorem restrict_apply (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (z : Law (n+q)) (x y : Vec (m+p)) :
    restrictLaw f g z x y =
      right m p (g (back n q (z (left n q (f (front m p x))) (left n q (f (front m p y)))))) :=
  rfl

theorem law_tensor (A : Projection n q) (x y : Vec (n+q)) :
    law A x y = right n q (tensor A (front n q x) (front n q y)) := law_apply _ _ _

theorem restrict_eq (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p) :
    restrictLaw f g (law A) = law (pull A f g) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [restrict_apply,law_tensor,law_tensor,tensor_pull,front_left,front_left,back_right]

theorem restrict_poly (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    (i : LawIndex (m+p)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (restrictLaw f g z) i) := by
  obtain ⟨x,y,j⟩ := i
  let L : Law (n+q) →ₗ[ℂ] ℂ :=
    { toFun z := restrictLaw f g z (basisVector x) (basisVector y) j
      map_add' := by intros; simp [restrict_apply]
      map_smul' := by intros; simp [restrict_apply] }
  exact law_linear L

end TerminalGeometry.SymSq

end

end QuadraticRestriction

section RectangularOrder

/-! Transitivity by pulling a law-closure test back along fixed linear maps. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

def changes (A : Projection n q) (m p : ℕ) : Set (Law (m+p)) :=
  {z | ∃ (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p), z = law (pull A f g)}

def Restricts (A : Projection n q) (B : Projection m p) : Prop :=
  law B ∈ lawClosure (changes A m p)

theorem Restricts.of_pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n)
    (g : Vec q →ₗ[ℂ] Vec p) : Restricts A (pull A f g) :=
  subset_lawClosure _ ⟨f,g,rfl⟩

theorem Restricts.refl (A : Projection n q) : Restricts A A := by
  simpa only [pull_id] using Restricts.of_pull A LinearMap.id LinearMap.id

theorem Restricts.pull_right (h : Restricts A B)
    (u : Vec r →ₗ[ℂ] Vec m) (v : Vec p →ₗ[ℂ] Vec s) : Restricts A (pull B u v) := by
  unfold Restricts
  rw [← restrict_eq]
  apply map_closure _ (restrict_poly u v) _ h
  rintro _ ⟨f,g,rfl⟩
  exact ⟨_,_,(restrict_eq _ _ _).trans (congrArg law (pull_comp A f g u v))⟩

theorem Restricts.trans (h : Restricts A B) (k : Restricts B C) : Restricts A C := by
  have he : changes B r s ⊆ lawClosure (changes A r s) := by
    rintro _ ⟨f,g,rfl⟩
    exact h.pull_right f g
  exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp k u (subset_lawClosure_iff.mp he hu)

theorem orbit_restriction (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    {z : Law (n+q)} (hz : z ∈ lawOrbit (law A)) :
    restrictLaw f g z ∈ changes A m p := by
  obtain ⟨e,he⟩ := hz
  let u := (front n q).comp (e.symm.toLinearMap.comp ((left n q).comp f))
  let v := g.comp ((back n q).comp (e.toLinearMap.comp (right n q)))
  have ht (x y) : z x y = e (law A (e.symm x) (e.symm y)) := by
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨u,v,LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [restrict_apply,ht,law_tensor,law_tensor,tensor_pull]
  rfl

theorem restricts_of_degenerates {A B : Projection n q}
    (h : Degenerates (law A) (law B)) : Restricts A B := by
  have he := map_closure _ (restrict_poly (LinearMap.id : End ℂ (Vec n))
    (LinearMap.id : End ℂ (Vec q))) (fun _ ha ↦ orbit_restriction _ _ ha) h
  rwa [restrict_eq,pull_id] at he

end TerminalGeometry.SymSq

end

end RectangularOrder

section SingularMembers

/-! Singular systems of quadrics, allowing an arbitrary number of outputs. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil

variable {n q p : ℕ} {A : Projection n q}

def EntirelySingular (A : Projection n q) : Prop :=
  ∀ l : Dual ℂ (Vec q), ∃ x : Vec n, x ≠ 0 ∧ ∀ y, l (tensor A x y) = 0

theorem EntirelySingular.pull (h : EntirelySingular A)
    (f : End ℂ (Vec n)) (g : Vec q →ₗ[ℂ] Vec p) :
    EntirelySingular (SymSq.pull A f g) := by
  intro l
  by_cases hf : Function.Injective f
  · obtain ⟨x,hx,hh⟩ := h (l.comp g)
    obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective hf x
    refine ⟨v,fun hv ↦ hx (by rw [hv,map_zero]),fun y ↦ ?_⟩
    rw [tensor_pull]
    exact hh (f y)
  rw [injective_iff_map_eq_zero] at hf
  push_neg at hf
  obtain ⟨x,hx,hn⟩ := hf
  exact ⟨x,hn,fun y ↦ by simp [tensor_pull,hx]⟩

def readMember (n : ℕ) (l : Dual ℂ (Vec q)) (z : Law (n+q)) : End ℂ (Vec n) :=
  let L := left n q
  let D := (Pi.basisFun ℂ (Fin n)).toDualEquiv.symm
  D.toLinearMap.comp ((z.compl₁₂ L L).compr₂ (l.comp (back n q)))

theorem read_det (l : Dual ℂ (Vec q)) :
    (LinearMap.toMatrix' (readMember n l (law A))).det = 0 ↔
      ∃ x : Vec n, x ≠ 0 ∧ ∀ y, l (tensor A x y) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  unfold readMember
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,EmbeddingLike.map_eq_zero_iff]
  rw [LinearMap.ext_iff]
  refine forall_congr' fun y ↦ ?_
  change l (back n q (law A (left n q x) (left n q y))) = 0 ↔ _
  rw [law_tensor,front_left,front_left,back_right]

theorem read_poly (n : ℕ) (l : Dual ℂ (Vec q)) :
    PolyOn lawCoordinates fun z ↦ (LinearMap.toMatrix' (readMember n l z)).det := by
  apply PolyOn.det
  intro i j
  rw [show (fun z ↦ LinearMap.toMatrix' (readMember n l z) i j) =
      fun z ↦ readMember n l z (fun k ↦ if k = j then 1 else 0) i from
        funext fun z ↦ LinearMap.toMatrix'_apply _ i j]
  have ha (a b : Law (n+q)) : readMember n l (a+b) = readMember n l a + readMember n l b := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [readMember,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.add_apply,← map_add]
    congr 1
    ext y
    simp
  have hs (a : ℂ) (b : Law (n+q)) : readMember n l (a • b) = a • readMember n l b := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [readMember,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.smul_apply,← map_smul]
    congr 1
    ext y
    simp
  let F : Law (n+q) →ₗ[ℂ] ℂ :=
    { toFun z := readMember n l z (fun k ↦ if k = j then 1 else 0) i
      map_add' := fun a b ↦ by rw [ha]; rfl
      map_smul' := fun a b ↦ by rw [hs]; rfl }
  exact law_linear F

theorem zero_of_restriction {m : ℕ} {B : Projection m p} (h : Restricts A B)
    {P : Law (m+p) → ℂ} (hp : PolyOn lawCoordinates P)
    (hz : ∀ (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p), P (law (pull A f g)) = 0) :
    P (law B) = 0 := by
  obtain ⟨F,hF⟩ := hp
  refine (hF _).trans (mem_lawClosure.mp h F (mem_equations.mpr ?_))
  rintro _ ⟨f,g,rfl⟩
  exact (hF _).symm.trans (hz f g)

theorem EntirelySingular.specialize {B : Projection n p} (h : EntirelySingular A)
    (hr : Restricts A B) : EntirelySingular B := by
  intro l
  exact (read_det l).mp (zero_of_restriction hr (read_poly n l) fun f g ↦
    (read_det l).mpr ((h.pull f g) l))

end TerminalGeometry.SingularPencil

end

end SingularMembers

section QuadraticPerturbation

/-! Linear changes of either factor may be singular in a specialization test. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

open Filter

def perturb (f : End ℂ (Vec n)) (t : ℂ) := f - t • (1 : End ℂ (Vec n))

theorem perturb_good (f : End ℂ (Vec n)) :
    ∀ᶠ t in cofinite, Function.Bijective (perturb f t) := by
  rw [eventually_cofinite]
  apply f.finite_hasEigenvalue.subset
  intro t ht
  change ¬Function.Bijective (perturb f t) at ht
  by_contra hn
  have he : f.eigenspace t = ⊥ := not_not.mp
    (fun hh ↦ hn (End.hasEigenvalue_iff.mpr hh))
  have hi : Function.Injective (perturb f t) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change f x - t • x = 0 at hx
    exact (show x ∈ (⊥ : Submodule ℂ (Vec n)) from
      he ▸ (End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx)))
  exact ht ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem pull_invertible (A : Projection n q) {f : End ℂ (Vec n)} {g : End ℂ (Vec q)}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    law (pull A f g) ∈ lawOrbit (law A) := by
  let u := LinearEquiv.ofBijective f hf
  let v := LinearEquiv.ofBijective g hg
  let e := ((Quad.split n q).trans (u.symm.prodCongr v)).trans (Quad.split n q).symm
  have hr (x) : e (right n q x) = right n q (g x) := by
    change (Quad.split n q).symm ((u.symm.prodCongr v)
      (Quad.split n q ((Quad.split n q).symm (0,x)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply,map_zero]
    rfl
  have hl (x) : f (front n q (e x)) = front n q x := by
    change u (Quad.split n q ((Quad.split n q).symm
      ((u.symm.prodCongr v) (Quad.split n q x)))).1 = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply]
    exact u.apply_symm_apply _
  refine ⟨e,fun x y ↦ ?_⟩
  rw [law_tensor,hr,law_tensor,tensor_pull,hl,hl]

theorem pull_curve (A : Projection n q) (f : End ℂ (Vec n)) (g : End ℂ (Vec q)) :
    PolynomialCurve (fun t ↦ law (pull A (perturb f t) (perturb g t))) := by
  rintro ⟨i,j,k⟩
  let x := front n q (basisVector i)
  let y := front n q (basisVector j)
  let P (u v : Vec n) :=
    Polynomial.C (right n q (g (tensor A u v)) k) -
    Polynomial.X * Polynomial.C (right n q (tensor A u v) k)
  refine ⟨P (f x) (f y) - Polynomial.X * P (f x) y -
    Polynomial.X * (P x (f y) - Polynomial.X * P x y),fun t ↦ ?_⟩
  simp only [lawCoordinates,law_tensor,tensor_pull,perturb,LinearMap.sub_apply,
    LinearMap.smul_apply,End.one_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,P,x,y,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  ring

end TerminalGeometry.SymSq

end

end QuadraticPerturbation

section RestrictionOrder

/-! On equal dimensions, rectangular comparison gives precisely the orbit order. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

theorem pull_specializes (A : Projection n q) (f : End ℂ (Vec n)) (g : End ℂ (Vec q)) :
    Degenerates (law A) (law (pull A f g)) := by
  have hs := closure_of_curve (S := lawOrbit (law A)) (pull_curve A f g)
    (((perturb_good f).and (perturb_good g)).mono fun _ ht ↦ pull_invertible A ht.1 ht.2) 0
  simpa only [perturb,zero_smul,sub_zero] using hs

theorem Restricts.degenerates {A B : Projection n q} (h : Restricts A B) :
    Degenerates (law A) (law B) := by
  have hs : changes A n q ⊆ lawClosure (lawOrbit (law A)) := by
    rintro _ ⟨f,g,rfl⟩
    exact pull_specializes A f g
  exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp h u (subset_lawClosure_iff.mp hs hu)

theorem restricts_iff {A B : Projection n q} :
    Restricts A B ↔ Degenerates (law A) (law B) :=
  ⟨Restricts.degenerates,restricts_of_degenerates⟩

end TerminalGeometry.SymSq

end

end RestrictionOrder

section ActiveGenerators

/-! Counting the active generators by the rank of the first input. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace TerminalGeometry.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

def activeDim (a : Classes [1,n,q]) := n + q - annDim (rep a).val

theorem tensor_rank (A : Projection n q) :
    finrank ℂ (LinearMap.range (tensor A)) + annDim (law A) = n + q := by
  let F := (tensor A).comp (front n q)
  have hr : LinearMap.range F = LinearMap.range (tensor A) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (show Function.Surjective (front n q) from fun x ↦ ⟨_,front_left n q x⟩))
  have hk : LinearMap.ker F = LinearMap.ker (law A) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      change tensor A (front n q x) = 0 at h
      rw [law_tensor,h,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      apply right_injective n q
      have he := DFunLike.congr_fun h (left n q y)
      rw [law_tensor,front_left,LinearMap.zero_apply] at he
      rw [LinearMap.zero_apply,map_zero]
      exact he
  have he := F.finrank_range_add_finrank_ker
  rw [hr,hk] at he
  simpa only [annDim,Vec,finrank_pi,Fintype.card_fin] using he

theorem active_rank (ha : law A ∈ orbit a) :
    activeDim a = finrank ℂ (LinearMap.range (tensor A)) := by
  unfold activeDim
  rw [← annDim_orbit ha]
  exact Nat.sub_eq_of_eq_add (tensor_rank A).symm

theorem active_mono (h : a ≤ b) : activeDim a ≤ activeDim b :=
  Nat.sub_le_sub_left ((le_iff _ _).mp h).annDim_le _

theorem active_le (a : Classes [1,n,q]) : activeDim a ≤ n := by
  obtain ⟨A,h⟩ := projection_in_orbit a
  rw [active_rank h]
  exact (tensor A).finrank_range_le.trans_eq (by simp [Vec])

theorem active_full (ha : law A ∈ orbit a) :
    activeDim a = n ↔ Function.Injective (tensor A) := by
  rw [active_rank ha]
  have he := (tensor A).finrank_range_add_finrank_ker
  rw [show finrank ℂ (Vec n) = n by simp [Vec]] at he
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

theorem le_restricts {A B : Projection n q} (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) :
    b ≤ a ↔ Restricts A B := by
  rw [restricts_iff,le_iff,degenerates_iff,degenerates_iff,
    lawOrbit_eq ha,lawOrbit_eq hb]

end TerminalGeometry.SymSq

end

end ActiveGenerators

section SingularLocus

/-! The class-level singular locus is closed under specialization. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module TerminalGeometry.SymSq
namespace TerminalGeometry.SingularPencil

open RegularPencil
variable {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

theorem expand_pair (l : Dual ℂ (Vec 2)) (z : Vec 2) :
    l z = z 0 * l ![1,0] + z 1 * l ![0,1] := by
  have he : z = z 0 • (![1,0] : Vec 2) + z 1 • (![0,1] : Vec 2) := by
    funext i
    fin_cases i <;> simp
  calc
    l z = l (z 0 • (![1,0] : Vec 2) + z 1 • (![0,1] : Vec 2)) := congrArg l he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem singular_iff : Singular A ↔ EntirelySingular A := by
  constructor
  · intro h l
    let r := l ![1,0]
    let s := l ![0,1]
    by_cases hn : r ≠ 0 ∨ s ≠ 0
    · obtain ⟨x,hx,he⟩ := h r s hn
      refine ⟨x,hx,fun y ↦ ?_⟩
      have hy := DFunLike.congr_fun he y
      change r * tensor A x y 0 + s * tensor A x y 1 = 0 at hy
      rw [expand_pair,mul_comm,mul_comm (tensor A x y 1)]
      exact hy
    obtain ⟨x,hx,_⟩ := h 1 0 (Or.inl one_ne_zero)
    push_neg at hn
    unfold r s at hn
    exact ⟨x,hx,fun y ↦ by rw [expand_pair,hn.1,hn.2,mul_zero,mul_zero,zero_add]⟩
  intro h r s _
  obtain ⟨x,hx,he⟩ := h (r • first + s • second)
  exact ⟨x,hx,LinearMap.ext fun y ↦ he y⟩

theorem singular_of_inactive (h : ¬Function.Injective (tensor A)) : Singular A := by
  rw [← essential_iff,Essential] at h
  push_neg at h
  obtain ⟨v,hv,hw,hn⟩ := h
  intro r s _
  exact ⟨v,hn,by simp [hv,hw]⟩

def locus (n : ℕ) : Set (Classes [1,n,2]) :=
  {c | ∃ A : Projection n 2, law A ∈ orbit c ∧ Singular A}

theorem singular_of_le (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : b ≤ a) (hs : Singular A) : Singular B :=
  singular_iff.mpr ((singular_iff.mp hs).specialize ((le_restricts ha hb).mp h))

theorem in_locus (ha : law A ∈ orbit a) : a ∈ locus n ↔ Singular A := by
  constructor
  · rintro ⟨P,hP,h⟩
    exact singular_of_le hP ha le_rfl h
  exact fun h ↦ ⟨A,ha,h⟩

theorem lower (n : ℕ) : IsLowerSet (locus n) := by
  rintro a b h ⟨A,ha,hs⟩
  obtain ⟨B,hb⟩ := projection_in_orbit b
  exact ⟨B,hb,singular_of_le ha hb h hs⟩

end TerminalGeometry.SingularPencil

end

end SingularLocus

section SegreOutputs

/-! A regular pencil has two independent outputs precisely for nonscalar ratios. -/
noncomputable section
open HilbertModality Module LinearMap TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

def Admissible (L : Blocks ℂ) : Prop :=
  valid L ∧ ∀ t, profile L t 1 < size L

theorem Records.scalar {T : End ℂ (Vec n)} (hr : Records T L) (t : ℂ) :
    profile L t 1 = size L ↔ T = t • 1 := by
  rw [hr.eqn,hr.dim,pow_one,← sub_eq_zero (a := T),← Operator.shift]
  constructor
  · exact fun he ↦ ker_eq_top.mp (Submodule.eq_top_of_finrank_eq he)
  intro he
  rw [ker_eq_top.mpr he,finrank_top]

theorem Records.nonscalar {T : End ℂ (Vec n)} (hr : Records T L) :
    Admissible L ↔ ∀ t : ℂ, T ≠ t • 1 := by
  constructor
  · exact fun h t ↦ fun ht ↦ (h.2 t).ne ((hr.scalar t).mpr ht)
  intro h
  refine ⟨hr.pos,fun t ↦ lt_of_le_of_ne ?_ (mt (hr.scalar t).mp (h t))⟩
  rw [hr.eqn,hr.dim]
  exact Submodule.finrank_le _

theorem dual_zero (h : Regular (tensor A) first) (f : Dual ℂ (Vec 2)) :
    A.dualMap f = 0 ↔ line (op h) (f ![1,0]) (f ![0,1]) = 0 := by
  have hf (z : Vec 2) : f z = f ![1,0]*z 0 + f ![0,1]*z 1 := by
    rw [SingularPencil.expand_pair,mul_comm,mul_comm (z 1)]
  rw [← ratio_row h f hf]
  constructor
  · intro he
    refine LinearMap.ext fun x ↦ h.ext fun y ↦ ?_
    rw [ratio_spec,zero_apply,map_zero,zero_apply,map_zero]
    exact DFunLike.congr_fun he (SymSq.mul n x y)
  intro he
  apply hom_ext
  intro x y
  change f (tensor A x y) = 0
  rw [← ratio_spec h f,he,zero_apply,map_zero,zero_apply,map_zero]

theorem onto_iff (h : Regular (tensor A) first) :
    Function.Surjective A ↔ ∀ t : ℂ, op h ≠ t • 1 := by
  rw [← dualMap_injective_iff,injective_iff_map_eq_zero]
  constructor
  · intro hi t he
    let f : Dual ℂ (Vec 2) := second - t • first
    have hz : A.dualMap f = 0 := by
      rw [dual_zero h,line,he]
      simp [f,first,second]
      module
    have hh := DFunLike.congr_fun (hi f hz) ![0,1]
    simp [f,first,second] at hh
  intro ht f hf
  have he := (dual_zero h f).mp hf
  unfold line at he
  by_cases hb : f ![0,1] = 0
  · rw [hb,zero_smul,add_zero] at he
    have ha : f ![1,0] = 0 := by
      by_contra ha
      have ho := (smul_eq_zero.mp he).resolve_left ha
      exact ht 0 (by rw [zero_smul]; exact (mul_one (op h)).symm.trans (by rw [ho,mul_zero]))
    exact LinearMap.ext fun z ↦ by rw [SingularPencil.expand_pair,ha,hb]; simp
  exfalso
  apply ht (-(f ![1,0])/f ![0,1])
  apply smul_right_injective (End ℂ (Vec n)) hb
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hb,neg_smul]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

end TerminalGeometry.Segre

end

end SegreOutputs

section SegreAlgebras

/-! Realizing a prescribed list by two symmetric products on standard coordinates. -/
noncomputable section
open HilbertModality Module LinearMap TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

def pair (B : Vec n →ₗ[ℂ] Dual ℂ (Vec n)) (T : End ℂ (Vec n)) : Product n (Vec 2) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![B x y,B (T x) y])
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)

theorem pencil_of_admits {T : End ℂ (Vec n)} (h : Admits T) :
    ∃ (A : Projection n 2) (k : Regular (tensor A) first), op k = T := by
  obtain ⟨B,hi,hs,ht⟩ := h
  have hp (x y) : pair B T x y = pair B T y x := by
    change ![B x y,B (T x) y] = ![B y x,B (T y) x]
    rw [hs x y,ht x y,hs x (T y)]
  let A := lift (pair B T) hp
  have ha (x y) : tensor A x y = ![B x y,B (T x) y] := lift_mul (pair B T) hp x y
  have hk : Regular (tensor A) first := by
    have he : member (tensor A) first = B := by
      refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      rw [member_apply,ha]
      rfl
    rw [Regular,he]
    exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
  refine ⟨A,hk,LinearMap.ext fun x ↦ hk.ext fun y ↦ ?_⟩
  rw [op,ratio_spec,ha,ha]
  rfl

theorem exists_pencil (h : Admissible L) (hd : size L = n) :
    ∃ (A : Projection n 2) (k : Regular (tensor A) first),
      Function.Surjective A ∧ Records (op k) L := by
  subst n
  obtain ⟨T,hr,hb⟩ := realize h.1
  obtain ⟨A,k,he⟩ := pencil_of_admits hb
  have hr' : Records (op k) L := he.symm ▸ hr
  exact ⟨A,k,(onto_iff k).mpr (hr'.nonscalar.mp h),hr'⟩

def Represents (L : Blocks ℂ) (x : Classes [1,n,2]) : Prop :=
  ∃ (A : Projection n 2) (k : Regular (tensor A) first), law A ∈ orbit x ∧ Records (op k) L

theorem admissible_iff (hd : size L = n) :
    Admissible L ↔ ∃ x : Classes [1,n,2], Represents L x := by
  constructor
  · intro h
    obtain ⟨A,k,ha,hr⟩ := exists_pencil h hd
    have hn : 0 < n := hd ▸ (Nat.zero_le _).trans_lt (h.2 0)
    let z : Locus [1,n,2] := ⟨law A,mem hn (by decide) ha⟩
    exact ⟨ofLaw z,A,k,law_in_orbit z,hr⟩
  rintro ⟨x,A,k,ha,hr⟩
  exact hr.nonscalar.mpr ((onto_iff k).mp (surj_of_orbit ha))

theorem Represents.eq_iff (h : Represents L x) (k : Represents M y) :
    x = y ↔ Match L M := by
  obtain ⟨A,u,ha,hL⟩ := h
  obtain ⟨B,v,hb,hM⟩ := k
  exact class_iff ha hb u v hL hM

theorem Represents.unique (h : Represents L x) (k : Represents L y) : x = y :=
  (h.eq_iff k).mpr (Match.refl L)

end TerminalGeometry.Segre

end

end SegreAlgebras

section SegreChart

/-! A regular pencil may always be put in the chart where the first member is invertible. -/
noncomputable section
open HilbertModality Module LinearMap TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre

open scoped Classical

open SingularPencil
variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

theorem complete_row {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, ∀ z, w z 0 = a*z 0 + b*z 1 := by
  rcases h with h|h
  · obtain ⟨w,hw⟩ := from_coeff (show a*1-b*0 ≠ 0 by simpa using h)
    exact ⟨w,hw.1⟩
  obtain ⟨w,hw⟩ := from_coeff (show a*0-b*1 ≠ 0 by simpa using h)
  exact ⟨w,hw.1⟩

theorem regular_chart (ha : law A ∈ orbit x) (hs : ¬Singular A) :
    ∃ B : Projection n 2, law B ∈ orbit x ∧ Regular (tensor B) first := by
  unfold Singular AllSingular at hs
  push_neg at hs
  obtain ⟨a,b,hn,hi⟩ := hs
  obtain ⟨w,hw⟩ := complete_row hn
  let B := w.toLinearMap.comp A
  have hb : Function.Surjective B := w.surjective.comp (surj_of_orbit ha)
  have ho : law B ∈ lawOrbit (law A) :=
    (orbit_congruence (surj_of_orbit ha) hb).mpr
      ⟨w,LinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩
  have he : member (tensor B) first = a • row₀ A + b • row₁ A := by
    exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hw (tensor A u v)
  have hj : Function.Injective (member (tensor B) first) := by
    rw [he,injective_iff_map_eq_zero]
    exact fun u hu ↦ by_contra fun hn ↦ hi u hn hu
  exact ⟨B,lawOrbit_trans ha ho,hj,
    (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hj⟩

theorem Represents.regular (h : Represents L x) : x ∉ locus n := by
  obtain ⟨A,k,ha,_⟩ := h
  rw [in_locus ha]
  intro hs
  obtain ⟨v,hv,he⟩ := hs 1 0 (Or.inl one_ne_zero)
  rw [one_smul,zero_smul,add_zero] at he
  exact hv (k.1 (he.trans (map_zero _).symm))

theorem Represents.properties (h : Represents L x) :
    Admissible L ∧ size L = n := by
  obtain ⟨A,k,ha,hr⟩ := h
  exact ⟨hr.nonscalar.mpr ((onto_iff k).mp (surj_of_orbit ha)),hr.dim.trans (by simp [Vec])⟩

theorem regular_iff (x : Classes [1,n,2]) :
    x ∉ locus n ↔ ∃ L : Blocks ℂ, Represents L x := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := projection_in_orbit x
    obtain ⟨B,hb,k⟩ := regular_chart ha (mt (in_locus ha).mpr h)
    obtain ⟨L,hr⟩ := record (op k)
    exact ⟨L,B,k,hb,hr⟩
  rintro ⟨L,h⟩
  exact h.regular

end TerminalGeometry.Segre

end

end SegreChart
