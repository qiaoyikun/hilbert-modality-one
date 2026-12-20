import HilbertModality.DropGrid
import HilbertModality.QuadraticBounds

/-! A chain of length e and a ternary pencil valued in the span of z and x^e.
The line of x^e is intrinsically distinguished. -/
noncomputable section
namespace HilbertModality.FlagPencil
open Module Drop
variable {e d i j : ℕ} (B : Frame e 3 d)

abbrev Coeff := Quad.Index 3 2 → ℂ
abbrev V (i : Fin 3) := B (.inr (.inl i))
abbrev pureSpace (n : ℕ) := grid B n 3

def component : Vec d →ₗ[ℂ] Vec 3 := LinearMap.pi fun i ↦ B.coord (.inr (.inl i))
def out : Vec 2 →ₗ[ℂ] Vec d :=
  LinearMap.mk (M := Vec 2) (M₂ := Vec d)
    ⟨fun w ↦ w 0 • Z B + w 1 • Xtop B,by intros;simp [add_smul,add_add_add_comm]⟩
    (by intros;simp [smul_add,smul_smul])

theorem output (w) : out B w = w 0 • Z B + w 1 • Xtop B := rfl
theorem out0 : out B (basisVector 0) = Z B := by simp [output,basisVector]
theorem out1 : out B (basisVector 1) = Xtop B := by simp [output,basisVector]

theorem cv (i) : component B (V B i) = basisVector i := by
  ext j
  simp [V,component,Basis.coord_apply,Finsupp.single_apply,basisVector,Pi.single_apply,eq_comm]

theorem cp (n) : component B (P B n) = 0 := by
  unfold P
  split
  · ext j
    simp [component,Basis.coord_apply,Finsupp.single_apply]
  · rw [map_zero]

theorem cz : component B (Z B) = 0 := by
  ext j
  simp [Z,component,Basis.coord_apply,Finsupp.single_apply]

def branch : Words e 3 → Words e 3 → Vec d
  | .inl a,.inl b => P B (a.val+b.val+1)
  | _,_ => 0

def chain : Law d := B.constr ℂ (fun a ↦ B.constr ℂ (branch B a))
theorem chain_basis (a b) : chain B (B a) (B b) = branch B a b := by
  simp only [chain,Basis.constr_basis]

theorem chain_comm (u v) : chain B u v = chain B v u := by
  have he : chain B = LinearMap.flip (chain B) := by
    apply B.ext
    intro a
    apply B.ext
    intro b
    change chain B (B a) (B b) = chain B (B b) (B a)
    rw [chain_basis,chain_basis]
    cases a <;> cases b <;> simp [branch,Nat.add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) v

theorem silent (a) : chain B (B (.inr a)) = 0 := by
  apply B.ext
  intro b
  rw [chain_basis]
  rfl

theorem chain_pp (i j : ℕ) : chain B (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [show P B i = _ from P_fin B ⟨i,hi⟩,show P B j = _ from P_fin B ⟨j,hj⟩,chain_basis];rfl
    rw [P_zero B (le_of_not_gt hj),map_zero,P_zero B (by omega : e ≤ i+j+1)]
  rw [P_zero B (le_of_not_gt hi),map_zero,LinearMap.zero_apply,P_zero B (by omega : e ≤ i+j+1)]

variable (c : Coeff)
def product : Law d := chain B + LinearMap.mk₂ ℂ
  (fun x y ↦ out B (Quad.pairing c (component B x) (component B y)))
  (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)

theorem formula (u v) :
    product B c u v = chain B u v + out B (Quad.pairing c (component B u) (component B v)) := rfl

theorem symm (u v) : product B c u v = product B c v u := by
  rw [formula,formula,chain_comm,Quad.pairing_comm]

theorem pp' (i j) : product B c (P B i) (P B j) = P B (i+j+1) := by
  simp [formula,cp,chain_pp]
theorem vp (a i) : product B c (V B a) (P B i) = 0 := by
  simp [formula,V,silent,cp]
theorem pv (i a) : product B c (P B i) (V B a) = 0 := by rw [symm,vp]
theorem zz' (v) : product B c (Z B) v = 0 := by
  rw [formula,cz,Z,silent]
  simp
theorem vv (a b) : product B c (V B a) (V B b) = out B (Quad.dir c s(a,b)) := by
  rw [formula,cv,cv,Quad.pairing_basis,V,V,silent,LinearMap.zero_apply,zero_add]

theorem zright (v) : product B c v (Z B) = 0 := by rw [symm,zz']
theorem xkill (v) : product B c (Xtop B) v = 0 := by
  suffices product B c (Xtop B) = 0 from by rw [this];rfl
  apply B.ext
  rintro (i|i|i)
  · rw [← P_fin,pp',P_zero B (by omega : e ≤ e-1+i.val+1)];rfl
  · exact pv B c _ i
  · exact zright B c _

theorem zero_out (u v) : product B c (out B u) v = 0 := by
  simp [output,xkill,zz']

theorem zero_out' (u v) : product B c v (out B u) = 0 := by rw [symm,zero_out]

theorem associative (u v w) :
    product B c (product B c u v) w = product B c u (product B c v w) := by
  let m := product B c
  have h₁ (i j : Words e 3) : m (m (B i) (B j)) = (m (B i)).comp (m (B j)) := by
    apply B.ext
    intro l
    change product B c (product B c (B i) (B j)) (B l) =
      product B c (B i) (product B c (B j) (B l))
    have hv (a) : B (.inr (.inl a)) = V B a := rfl
    rcases i with i|i|i <;> rcases j with j|j|j <;> rcases l with l|l|l <;>
      simp only [← P_fin,hv,← z_fin,pp',vp,pv,vv,zz',zright,zero_out,zero_out',
        map_zero,LinearMap.zero_apply]
    apply congrArg (P B)
    omega
  have h₂ (i : Words e 3) :
      (LinearMap.flip m w).comp (m (B i)) = (m (B i)).comp (LinearMap.flip m w) :=
    B.ext fun j ↦ DFunLike.congr_fun (h₁ i j) w
  have h₃ : (LinearMap.flip m w).comp (LinearMap.flip m v) = LinearMap.flip m (m v w) :=
    B.ext fun i ↦ DFunLike.congr_fun (h₂ i) v
  exact DFunLike.congr_fun h₃ u

theorem poly (a : LawIndex d) :
    PolyOn id (fun c ↦ lawCoordinates (product B c) a) := by
  let u := component B (basisVector a.1)
  let v := component B (basisVector a.2.1)
  exact (PolyOn.const id _).add
    (PolyOn.linear_apply (u := fun c : Coeff ↦ Quad.pairing c u v)
      (Quad.pairing_poly u v) (out B) a.2.2)
end HilbertModality.FlagPencil
