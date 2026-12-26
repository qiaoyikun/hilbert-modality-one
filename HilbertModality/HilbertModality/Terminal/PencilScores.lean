import HilbertModality.Terminal.SingularOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Setoid.Basic

section SegreCoordinates

/-! Explicit choices of projective coordinates for at most three support points. -/
noncomputable section
namespace TerminalGeometry.Segre.Four

open scoped Classical

variable {x y z : ℂ}

theorem to_one (x : ℂ) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ move a b c d x = 0 := by
  exact ⟨1,0,-x,1,by simp,by simp,by simp [move]⟩

theorem to_two (h : x ≠ y) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ a+b*y ≠ 0 ∧
      move a b c d x = 0 ∧ move a b c d y = 1 := by
  have he := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨y-x,0,-x,1,by simpa using he,by simpa using he,by simpa using he,by simp [move],?_⟩
  simp [move,neg_add_eq_sub,he]

theorem to_three (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ a+b*y ≠ 0 ∧ a+b*z ≠ 0 ∧
      move a b c d x = 0 ∧ move a b c d y = 1 ∧ move a b c d z = 2 := by
  let b := x+z-2*y
  let a := (z-x)*(y-x)-b*x
  let d := 2*(z-y)
  let c := -d*x
  have hx := sub_ne_zero.mpr (Ne.symm h)
  have hy := sub_ne_zero.mpr (Ne.symm i)
  have hz := sub_ne_zero.mpr (Ne.symm j)
  have hd : d ≠ 0 := mul_ne_zero two_ne_zero hz
  have ha : a+b*x ≠ 0 := by simpa [a] using mul_ne_zero hy hx
  have hb : a+b*y ≠ 0 := by
    rw [show a+b*y = d*(y-x) by unfold a b d; ring]
    exact mul_ne_zero hd hx
  have hc : a+b*z ≠ 0 := by
    rw [show a+b*z = (z-y)*(z-x) by unfold a b; ring]
    exact mul_ne_zero hz hy
  refine ⟨a,b,c,d,?_,ha,hb,hc,?_,?_,?_⟩
  · rw [show a*d-b*c = (a+b*x)*d by unfold c; ring]
    exact mul_ne_zero ha hd
  all_goals
    rw [move,div_eq_iff (by assumption)]
    unfold a b c d
    ring

end TerminalGeometry.Segre.Four

end

end SegreCoordinates

section SegreClassification

/-! The isomorphism classes of regular pencils as an explicit quotient of finite lists. -/
noncomputable section
open HilbertModality Module LinearMap TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre

open scoped Classical

open SingularPencil
variable {n : ℕ}

abbrev Lists (n : ℕ) := {L : Blocks ℂ // Admissible L ∧ size L = n}
abbrev RegularClasses (n : ℕ) := {x : Classes [1,n,2] // x ∉ locus n}

def Lists.point (d : Lists n) : Classes [1,n,2] :=
  ((admissible_iff d.property.2).mp d.property.1).choose

theorem Lists.represents (d : Lists n) : Represents d.val d.point :=
  ((admissible_iff d.property.2).mp d.property.1).choose_spec

def Lists.classOf (d : Lists n) : RegularClasses n := ⟨d.point,d.represents.regular⟩

theorem Lists.eq_iff (d e : Lists n) :
    d.classOf = e.classOf ↔ Match d.val e.val := by
  rw [← d.represents.eq_iff e.represents]
  exact Subtype.ext_iff

theorem Lists.onto (n : ℕ) : Function.Surjective (classOf (n := n)) := by
  rintro ⟨x,hx⟩
  obtain ⟨L,hL⟩ := (regular_iff x).mp hx
  let d : Lists n := ⟨L,hL.properties⟩
  exact ⟨d,Subtype.ext (d.represents.unique hL)⟩

def relation (n : ℕ) : Setoid (Lists n) := Setoid.ker (Lists.classOf (n := n))

def Types (n : ℕ) := Quotient (relation n)

def typeOf (d : Lists n) : Types n := Quotient.mk _ d

theorem same_type (d e : Lists n) : typeOf d = typeOf e ↔ Match d.val e.val :=
  Quotient.eq.trans (d.eq_iff e)

def classification (n : ℕ) : Types n ≃ RegularClasses n :=
  Setoid.quotientKerEquivOfSurjective _ (Lists.onto n)

theorem classification_spec (d : Lists n) :
    Represents d.val ((classification n) (typeOf d)).val :=
  d.represents

open SingularPencil.FourVariables

def dualClassification : Types 4 ≃ {y : Classes [1,4,8] // y ∉ dualLocus} :=
  (classification 4).trans (polar.toEquiv.subtypeEquiv fun x ↦ by
    change x ∉ locus 4 ↔ polar.symm (polar x) ∉ locus 4
    rw [polar.symm_apply_apply])

theorem dual_spec (d : Types 4) :
    DualPair ((classification 4) d).val (dualClassification d).val :=
  polar_pair _

end TerminalGeometry.Segre

end

end SegreClassification

section SegreScore

/-! The two sums of squares of multiplicities, before and after combining equal roots. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} {L M : Blocks K} {s t : K}

def blockSquare (L : Blocks K) : ℕ := (L.map fun x ↦ x.2^2).sum
def total (L : Blocks K) (t : K) : ℕ := (L.map fun x ↦ if x.1 = t then x.2 else 0).sum
def rootSquare (L : Blocks K) : ℕ := (L.map fun x ↦ x.2*total L x.1).sum

def score (L : Blocks K) := (blockSquare L,rootSquare L)

@[simp] theorem total_nil (t : K) : total [] t = 0 := rfl
@[simp] theorem total_cons (a : K) (m : ℕ) (L : Blocks K) (t : K) :
    total ((a,m)::L) t = (if a = t then m else 0) + total L t := rfl

@[simp] theorem score_nil : score ([] : Blocks K) = (0,0) := rfl

theorem score_perm (h : L.Perm M) : score L = score M := by
  have ht : total L = total M := funext fun _ ↦ (h.map _).sum_eq
  unfold score rootSquare
  rw [ht]
  exact Prod.ext (h.map _).sum_eq (h.map _).sum_eq

theorem total_mul (L : Blocks K) (a : K) (m : ℕ) :
    (L.map (fun x ↦ x.2 * (if a = x.1 then m else 0))).sum = m * total L a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨u,n⟩ := x
    simp only [List.map_cons,List.sum_cons,total_cons,ih,mul_add]
    by_cases h : a = u
    · simp [h,mul_comm]
    simp [h,Ne.symm h]

theorem root_cons (a : K) (m : ℕ) (L : Blocks K) :
    rootSquare ((a,m)::L) = m^2 + 2*m*total L a + rootSquare L := by
  have he : (L.map fun x ↦ x.2 * total ((a,m)::L) x.1).sum =
      m * total L a + rootSquare L := by
    rw [← total_mul]
    unfold rootSquare
    simp only [total_cons,mul_add]
    exact List.sum_map_add
  simp only [rootSquare,List.map_cons,List.sum_cons] at he ⊢
  rw [he,total_cons,if_pos rfl]
  ring

@[simp] theorem score_cons (a : K) (m : ℕ) (L : Blocks K) :
    score ((a,m)::L) =
      (m^2+(score L).1,m^2+2*m*total L a+(score L).2) := by
  rw [score,root_cons]
  rfl

end TerminalGeometry.Segre

end

end SegreScore

section SegreScoreChange

/-! Invariance under projective equivalence even when block lengths repeat. -/
noncomputable section
open Module LinearMap TerminalGeometry.Operator
namespace TerminalGeometry.Segre

open scoped Classical

variable {K : Type*} [Field K] {L M : Blocks K} {a b c d x y : K}

theorem move_inj (hd : a*d-b*c ≠ 0) (hx : a+b*x ≠ 0) (hy : a+b*y ≠ 0) :
    move a b c d x = move a b c d y ↔ x = y := by
  rw [move,move,div_eq_div_iff hx hy]
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(x-y) = 0 by linear_combination he)).resolve_left hd
  rintro rfl
  rfl

theorem total_move (hd : a*d-b*c ≠ 0) (h : Avoids L a b) (hx : a+b*x ≠ 0) :
    total (moved L a b c d) (move a b c d x) = total L x := by
  unfold total moved
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
  simp only [Function.comp_apply,move_inj hd (h y hy) hx]

theorem score_move (hd : a*d-b*c ≠ 0) (h : Avoids L a b) :
    score (moved L a b c d) = score L := by
  apply Prod.ext
  · simp [score,blockSquare,moved,Function.comp_def]
  change rootSquare _ = rootSquare _
  unfold rootSquare
  unfold moved
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
  exact congrArg (y.2 * ·) (total_move hd h (h y hy))

theorem Match.score_eq (h : Match L M) : score L = score M := by
  obtain ⟨a,b,c,d,hd,ha,hp⟩ := h
  exact (score_move hd ha).symm.trans (score_perm hp)

end TerminalGeometry.Segre

end

end SegreScoreChange

section SegreTwelve

/-! Twelve pairwise inequivalent regular pencils with a repeated root. -/
noncomputable section
open HilbertModality Module TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre.Four

open scoped Classical

def symbol : Fin 12 → String :=
  !["211","31","22","(11)11","4","(21)1","2(11)","(31)","(11)(11)","(111)1","(22)","(211)"]

def table : Fin 12 → Blocks ℂ :=
  ![[(0,2),(1,1),(2,1)],
    [(0,3),(1,1)],
    [(0,2),(1,2)],
    [(0,1),(0,1),(1,1),(2,1)],
    [(0,4)],
    [(0,2),(0,1),(1,1)],
    [(0,2),(1,1),(1,1)],
    [(0,3),(0,1)],
    [(0,1),(0,1),(1,1),(1,1)],
    [(0,1),(0,1),(0,1),(1,1)],
    [(0,2),(0,2)],
    [(0,2),(0,1),(0,1)]]

def scores : Fin 12 → ℕ × ℕ :=
  ![(6,6),(10,10),(8,8),(4,6),(16,16),(6,10),(6,8),(10,16),(4,8),(4,10),(8,16),(6,16)]

theorem table_size (i : Fin 12) : size (table i) = 4 := by
  fin_cases i <;> rfl

theorem table_score (i : Fin 12) : score (table i) = scores i := by
  fin_cases i <;> norm_num [table,scores]

theorem table_valid (i : Fin 12) : valid (table i) := by
  fin_cases i <;> norm_num [table]

theorem table_admissible (i : Fin 12) : Admissible (table i) := by
  refine ⟨table_valid i,fun t ↦ ?_⟩
  rw [table_size]
  by_cases h : 0 = t
  · subst t
    fin_cases i <;> norm_num [table]
  fin_cases i <;> simp [table,h] <;> split_ifs <;> omega

theorem score_injective : Function.Injective scores :=
  show ∀ i j : Fin 12, scores i = scores j → i = j from by decide

theorem repeated_score (i : Fin 12) : (scores i).2 ≠ 4 := by
  revert i
  decide

def entry (i : Fin 12) : Lists 4 := ⟨table i,table_admissible i,table_size i⟩
def discrete (i : Fin 12) := (entry i).point

theorem table_represents (i : Fin 12) : Represents (table i) (discrete i) :=
  (entry i).represents

theorem discrete_injective : Function.Injective discrete := by
  intro i j h
  have hs := (((table_represents i).eq_iff (table_represents j)).mp h).score_eq
  rw [table_score,table_score] at hs
  exact score_injective hs

end TerminalGeometry.Segre.Four

end

end SegreTwelve

section SegreNormalize

/-! Normalizing the eigenvalues of the twelve records. -/
noncomputable section
open HilbertModality Module TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre.Four

open scoped Classical

variable {x y z : ℂ} {L M : Blocks ℂ}

def Classified (L : Blocks ℂ) : Prop := ∃ i, Match L (table i)

theorem Classified.of_perm (p : L.Perm M) (h : Classified M) : Classified L := by
  obtain ⟨i,a,b,c,d,hd,ha,hm⟩ := h
  exact ⟨i,a,b,c,d,hd,fun x hx ↦ ha x (p.mem_iff.mp hx),(p.map _).trans hm⟩

theorem class_0 (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    Classified [(x,2),(y,1),(z,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,ux,uy,uz⟩ := to_three h k l
  exact ⟨0,a,b,c,d,hd,by simp [Avoids,hx,hy,hz],by simp [moved,table,ux,uy,uz]⟩

theorem class_1 (h : x ≠ y) :
    Classified [(x,3),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨1,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_2 (h : x ≠ y) :
    Classified [(x,2),(y,2)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨2,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_3 (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) :
    Classified [(x,1),(x,1),(y,1),(z,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,hz,ux,uy,uz⟩ := to_three h k l
  exact ⟨3,a,b,c,d,hd,by simp [Avoids,hx,hy,hz],by simp [moved,table,ux,uy,uz]⟩

theorem class_4 (x : ℂ) :
    Classified [(x,4)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨4,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_5 (h : x ≠ y) :
    Classified [(x,2),(x,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨5,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_6 (h : x ≠ y) :
    Classified [(x,2),(y,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨6,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_7 (x : ℂ) :
    Classified [(x,3),(x,1)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨7,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_8 (h : x ≠ y) :
    Classified [(x,1),(x,1),(y,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨8,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_9 (h : x ≠ y) :
    Classified [(x,1),(x,1),(x,1),(y,1)] := by
  obtain ⟨a,b,c,d,hd,hx,hy,ux,uy⟩ := to_two h
  exact ⟨9,a,b,c,d,hd,by simp [Avoids,hx,hy],by simp [moved,table,ux,uy]⟩

theorem class_10 (x : ℂ) :
    Classified [(x,2),(x,2)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨10,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

theorem class_11 (x : ℂ) :
    Classified [(x,2),(x,1),(x,1)] := by
  obtain ⟨a,b,c,d,hd,hx,ux⟩ := to_one x
  exact ⟨11,a,b,c,d,hd,by simp [Avoids,hx],by simp [moved,table,ux]⟩

end TerminalGeometry.Segre.Four

end

end SegreNormalize

section SegrePartitions

/-! At size four there are only five possible partitions of the block lengths. -/
noncomputable section
namespace TerminalGeometry.Segre.Four

variable {K : Type*} {L : Blocks K}

theorem empty_of_zero (h : valid L) (hd : size L = 0) : L = [] := by
  rcases L with _ | ⟨⟨a,m⟩,L⟩
  · rfl
  rw [valid_cons] at h
  rw [size_cons] at hd
  omega

theorem split_positive (h : valid L) (hpos : 0 < size L) :
    ∃ (a : K) (m : ℕ) (M : Blocks K), L = (a,m)::M ∧ 0 < m ∧ valid M := by
  rcases L with _ | ⟨⟨a,m⟩,M⟩
  · exact False.elim (by simp at hpos)
  exact ⟨a,m,M,rfl,(valid_cons ..).mp h⟩

theorem size_one (h : valid L) (hd : size L = 1) : ∃ x : K, L = [(x,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  exact ⟨a,by rw [empty_of_zero hM (by omega),show m = 1 by omega]⟩

theorem size_two (h : valid L) (hd : size L = 2) :
    (∃ x : K, L = [(x,2)]) ∨ ∃ x y : K, L = [(x,1),(y,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr ⟨_,_,rfl⟩
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

theorem size_three (h : valid L) (hd : size L = 3) :
    (∃ x : K, L = [(x,3)]) ∨ (∃ x y : K, L.Perm [(x,2),(y,1)]) ∨
      ∃ x y z : K, L = [(x,1),(y,1),(z,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl
  · rcases size_two hM (by omega) with ⟨x,rfl⟩|⟨x,y,rfl⟩
    · exact Or.inr (.inl ⟨x,a,.swap ..⟩)
    exact Or.inr (.inr ⟨_,_,_,rfl⟩)
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr (.inl ⟨a,x,.refl _⟩)
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

theorem size_four (h : valid L) (hd : size L = 4) :
    (∃ x : K, L = [(x,4)]) ∨ (∃ x y : K, L.Perm [(x,3),(y,1)]) ∨
    (∃ x y : K, L = [(x,2),(y,2)]) ∨ (∃ x y z : K, L.Perm [(x,2),(y,1),(z,1)]) ∨
    ∃ x y z w : K, L = [(x,1),(y,1),(z,1),(w,1)] := by
  obtain ⟨a,m,M,rfl,hm,hM⟩ := split_positive h (by omega)
  rw [size_cons] at hd
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl|rfl
  · rcases size_three hM (by omega) with ⟨x,rfl⟩|⟨x,y,p⟩|⟨x,y,z,rfl⟩
    · exact Or.inr (.inl ⟨x,a,.swap ..⟩)
    · exact Or.inr (.inr (.inr (.inl ⟨x,a,y,(p.cons _).trans (.swap ..)⟩)))
    exact Or.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl⟩)))
  · rcases size_two hM (by omega) with ⟨x,rfl⟩|⟨x,y,rfl⟩
    · exact Or.inr (.inr (.inl ⟨_,_,rfl⟩))
    exact Or.inr (.inr (.inr (.inl ⟨a,x,y,.refl _⟩)))
  · obtain ⟨x,rfl⟩ := size_one hM (by omega)
    exact Or.inr (.inl ⟨a,x,.refl _⟩)
  exact Or.inl ⟨a,by rw [empty_of_zero hM (by omega)]⟩

end TerminalGeometry.Segre.Four

end

end SegrePartitions

section SegrePatterns

/-! Classification by the pattern of equal eigenvalues in each partition. -/
noncomputable section
open HilbertModality Module TerminalGeometry.SymSq TerminalGeometry.Congruence
open TerminalGeometry.RegularPencil
namespace TerminalGeometry.Segre.Four

open scoped Classical

variable {x y z w : ℂ} {L M : Blocks ℂ}

theorem three_blocks (x y z : ℂ) : Classified [(x,2),(y,1),(z,1)] := by
  by_cases h : x = y
  · subst y
    by_cases k : x = z
    · subst z
      exact class_11 x
    exact class_5 k
  by_cases k : x = z
  · subst z
    exact Classified.of_perm (.cons _ (.swap ..)) (class_5 h)
  by_cases l : y = z
  · subst z
    exact class_6 h
  exact class_0 h k l

theorem first_pair (x y z : ℂ) (hn : x ≠ y ∨ x ≠ z) :
    Classified [(x,1),(x,1),(y,1),(z,1)] := by
  by_cases h : x = y
  · subst y
    exact class_9 (hn.resolve_left (not_not.mpr rfl))
  by_cases k : x = z
  · subst z
    exact Classified.of_perm (.cons _ (.cons _ (.swap ..))) (class_9 h)
  by_cases l : y = z
  · subst z
    exact class_8 h
  exact class_3 h k l

def singles {n : ℕ} (u : Vec n) : Blocks ℂ := List.ofFn fun i ↦ (u i,1)

def Distinct (L : Blocks ℂ) : Prop :=
  ∃ u : Vec 4, Function.Injective u ∧ L = singles u

theorem four_blocks (h : Admissible [(x,1),(y,1),(z,1),(w,1)]) :
    Classified [(x,1),(y,1),(z,1),(w,1)] ∨ Distinct [(x,1),(y,1),(z,1),(w,1)] := by
  by_cases hxy : x = y
  · subst y
    left
    apply first_pair
    by_contra! he
    have ht := h.2 x
    rw [← he.1,← he.2] at ht
    simp at ht
  by_cases hxz : x = z
  · subst z
    exact Or.inl (Classified.of_perm (.cons _ (.swap ..)) (first_pair x y w (.inl hxy)))
  by_cases hxw : x = w
  · subst w
    exact Or.inl (Classified.of_perm
      (.cons _ (List.perm_middle (l₁ := [(y,1),(z,1)]) (l₂ := [])))
      (first_pair x y z (.inl hxy)))
  by_cases hyz : y = z
  · subst z
    exact Or.inl (Classified.of_perm
      (List.perm_middle (l₁ := [(y,1),(y,1)]) (l₂ := [(w,1)])).symm
      (first_pair y x w (.inl (Ne.symm hxy))))
  by_cases hyw : y = w
  · subst w
    exact Or.inl (Classified.of_perm ((List.Perm.cons _ (.cons _ (.swap ..))).trans
      (List.perm_middle (l₁ := [(y,1),(y,1)]) (l₂ := [(z,1)])).symm)
      (first_pair y x z (.inl (Ne.symm hxy))))
  by_cases hzw : z = w
  · subst w
    exact Or.inl (Classified.of_perm
      (List.perm_append_comm (l₁ := [(x,1),(y,1)]) (l₂ := [(z,1),(z,1)]))
      (first_pair z x y (.inl (Ne.symm hxz))))
  right
  refine ⟨![x,y,z,w],?_,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hxy,hxz,hxw,hyz,hyw,hzw,Ne.symm hxy,Ne.symm hxz,Ne.symm hxw,
      Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem exhaustive (h : Admissible L) (hd : size L = 4) :
    Classified L ∨ Distinct L := by
  rcases size_four h.1 hd with ⟨x,rfl⟩|⟨x,y,p⟩|⟨x,y,rfl⟩|⟨x,y,z,p⟩|⟨x,y,z,w,rfl⟩
  · exact Or.inl (class_4 x)
  · left
    apply Classified.of_perm p
    by_cases he : x = y
    · subst y
      exact class_7 x
    exact class_1 he
  · left
    by_cases he : x = y
    · subst y
      exact class_10 x
    exact class_2 he
  · exact Or.inl (Classified.of_perm p (three_blocks x y z))
  exact four_blocks h

end TerminalGeometry.Segre.Four

end

end SegrePatterns

section SegreFive

/-! The numerical classification in size four fails already in size five. -/
noncomputable section
open HilbertModality
namespace TerminalGeometry.Segre.Five

open scoped Classical

def left : Lists 5 :=
  ⟨[(0,2),(0,1),(1,1),(1,1)],⟨by simp,fun t ↦ by simp; split_ifs <;> omega⟩,rfl⟩

def right : Lists 5 :=
  ⟨[(0,2),(1,1),(1,1),(1,1)],⟨by simp,fun t ↦ by simp; split_ifs <;> omega⟩,rfl⟩

theorem different : ¬Match left.val right.val := by
  rintro ⟨a,b,c,d,he,hp,h⟩
  have hm : (move a b c d 0,2) ∈ right.val := h.mem_iff.mp List.mem_cons_self
  simp [right] at hm
  have ht := total_move he hp (x := 0) (hp (0,2) List.mem_cons_self)
  have hk : total (moved left.val a b c d) = total right.val :=
    funext fun _ ↦ (h.map _).sum_eq
  rw [hk,hm] at ht
  norm_num [left,right] at ht

theorem collision :
    score left.val = (7,13) ∧ score right.val = (7,13) ∧ left.classOf ≠ right.classOf :=
  ⟨by norm_num [left],by norm_num [right],fun h ↦ different ((left.eq_iff right).mp h)⟩

end TerminalGeometry.Segre.Five

end

end SegreFive
