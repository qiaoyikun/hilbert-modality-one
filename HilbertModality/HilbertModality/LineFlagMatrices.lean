import HilbertModality.TangentRestriction

/-! Matrix parameters for a plane with up to four marked points on a line. -/
noncomputable section
namespace HilbertModality.Rows.LineFlag
open Module Fibers TopLayer Lex
variable {H : HF} {n : ℕ} {q : ℕ} {A : Mat n n}

abbrev p := Line.pt 0
abbrev Label := Fin 3 → Fin 4

def cost (q : ℕ) := 7 - min q 3

def get (z : Vec n) (j : ℕ) := if h : j < n then z ⟨j,h⟩ else 0

def cross (i j : ℕ) := p i 0 * p j 1 - p i 1 * p j 0

def ratio (l : Label) := -(cross (l 0) (l 2)) / cross (l 1) (l 2)

def mat (q : ℕ) (l : Label) (z : Vec (cost q)) : Mat 3 3 := fun ij ↦
  let i := ij.1.val
  let j := ij.2.val
  if j = 2 then get z i
  else if 2 ≤ i then 0
  else if j = 1 then
    if q = 0 then get z (3+i) else get z 3 * p (l 0) i
  else if q ≤ 1 then get z (5-q+i)
  else if q = 2 then get z 4 * p (l 1) i
  else get z 3 * ratio l * p (l 1) i

theorem get_poly (i) : PolyOn id (fun z : Vec n ↦ get z i) := by
  by_cases h : i < n
  · simp only [get,dif_pos h];exact PolyOn.coord _ _
  simp only [get,dif_neg h];exact .const _ _

theorem poly (q : ℕ) (l : Label) (ij) : PolyOn id (fun z ↦ mat q l z ij) := by
  simp only [mat]
  split_ifs
  all_goals first
    | exact get_poly _
    | exact PolyOn.const _ _
    | exact (get_poly _).mul (PolyOn.const _ _)
    | exact ((get_poly _).mul (PolyOn.const _ _)).mul (PolyOn.const _ _)

def space (q : ℕ) := ⋃ l, mat q l '' Set.univ

theorem dim (q : ℕ) : affineDim (space q) ≤ natDim (cost q) :=
  affineDim_iUnion_le fun l ↦ (affineDim_polynomial_image _ (poly q l)).trans_eq
    (by rw [Extra.univ_dim,Fintype.card_fin])

def Condition (q : ℕ) (l : Label) (a b : ℂ) (F : Mat 3 3) :=
  (∀ j : Fin 3, j.val < 2 → F (2,j) = 0) ∧
  (1 ≤ q → ∀ i, F (i,1) = a * p (l 0) i.val) ∧
  (2 ≤ q → ∀ i, F (i,0) = b * p (l 1) i.val) ∧
  (3 ≤ q → b = a * ratio l)

set_option maxHeartbeats 600000 in
theorem pack {F : Mat 3 3} {l : Label} {a b : ℂ} (hh : Condition q l a b F) :
    F ∈ space q := by
  obtain ⟨hz,ha,hb,he⟩ := hh
  apply Set.mem_iUnion.mpr
  refine ⟨l,?_⟩
  have h0 := hz 0 (by decide)
  have h1 := hz 1 (by decide)
  match q with
  | 0 =>
    refine ⟨![F (0,2),F (1,2),F (2,2),F (0,1),F (1,1),F (0,0),F (1,0)],Set.mem_univ _,?_⟩
    funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> simp [mat,get,cost,h0,h1]
  | 1 =>
    refine ⟨![F (0,2),F (1,2),F (2,2),a,F (0,0),F (1,0)],Set.mem_univ _,?_⟩
    funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> simp [mat,get,cost,h0,h1,ha le_rfl]
  | 2 =>
    refine ⟨![F (0,2),F (1,2),F (2,2),a,b],Set.mem_univ _,?_⟩
    funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;>
      simp [mat,get,cost,h0,h1,ha (by decide),hb le_rfl]
  | q+3 =>
    have hc : cost (q+3) = 4 := by unfold cost;omega
    refine ⟨fun i ↦ (![F (0,2),F (1,2),F (2,2),a] : Vec 4) ⟨i.val,by omega⟩,
      Set.mem_univ _,?_⟩
    funext ⟨i,j⟩
    simp only [mat,show q+3 ≠ 0 by omega,show ¬ q+3 ≤ 1 by omega,show q+3 ≠ 2 by omega,
      ↓reduceIte,get]
    fin_cases i <;> fin_cases j <;>
      simp [hc,h0,h1,ha (by omega),hb (by omega),he (by omega)]

theorem sep {i j : ℕ} (h : i ≠ j) : cross i j ≠ 0 := by
  unfold cross p
  cases i <;> cases j <;> simp [Line.pt,axis] at *
  exact sub_ne_zero.mpr fun he ↦ h ((Line.inj _ (by exact_mod_cast he)).symm)

theorem proportional {l : Label} {a b c : ℂ}
    (hl : l 1 ≠ l 2) (hh : b • p (l 1) + a • p (l 0) = c • p (l 2)) :
    b = a * ratio l := by
  have hd := sep (show (l 1).val ≠ (l 2).val from fun e ↦ hl (Fin.ext e))
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h0 h1
  rw [ratio,← mul_div_assoc,eq_div_iff hd]
  unfold cross
  linear_combination p (l 2) 1 * h0 - p (l 2) 0 * h1

variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C}

theorem apart (hn : 3 ≤ n) (hl : S 1 = plain (box n 1))
    (hb : B.letters n) (hc : C.letters n) (hu : u.Has (sub A))
    {i j : Fin 4} {b c : ℂ}
    (h1 : act (sub A) (p 1) = b • p i) (h2 : act (sub A) (p 2) = c • p j) :
    i ≠ j := by
  intro he
  subst j
  obtain ⟨F,hF⟩ := u.inv.matrix hc hb
  have h1' := Arrow.reverse_act hu hF hl ((Line.active 0 1).mono (by omega))
  have h2' := Arrow.reverse_act hu hF hl ((Line.active 0 2).mono (by omega))
  change act _ (act (sub A) (p 1)) = p 1 at h1'
  change act _ (act (sub A) (p 2)) = p 2 at h2'
  rw [h1,act_smul] at h1'
  rw [h2,act_smul] at h2'
  have hy := congrFun h1' 1
  have hz := congrFun h1' 0
  have hx := congrFun h2' 1
  simp [p,Line.pt,Line.t,axis] at hy hz hx
  exact (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_eq_one hz))
    (right_ne_zero_of_mul (ne_zero_of_eq_one hx))) (mul_eq_zero.mpr hy)
end HilbertModality.Rows.LineFlag
