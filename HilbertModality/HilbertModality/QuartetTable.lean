import HilbertModality.QuartetWords

/-! Multiplication in the two chains in both leading cases. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {n : ℕ}
local notation (name := phiQTabDefs) "φ" => algebraMap ℂ A.carrier
variable {a b c l m h d f i j : ℂ} {s : Bool}
open Ternary.Ten
variable {r D : ℕ} (I : Index n ≃ Fin D) {u : ℂ}

def branch (s : Bool) (x y : A.carrier) (k : ℕ) :=
  if s then y^(k+1) else x^k*y

def xx (s : Bool) (k v : ℕ) : Vec D := if s then 0 else otherVec I (k+v+1)

def yy (s : Bool) (r : ℕ) (u : ℂ) (k v : ℕ) : Vec D :=
  if s then otherVec I (k+v+1) else u • pureVec I (k+v+r)

def xyRad (s : Bool) (i : ℂ) (k : ℕ) : Vec D :=
  if k = 0 then if s then i • otherVec I (n+2) else 0 else 0

def yRad (s : Bool) (d i : ℂ) (k : ℕ) : Vec D :=
  if k = 0 then d • pureVec I (n+2) + (if s then 0 else i • otherVec I (n+2)) else 0

def tip (a l : ℂ) : Vec D := a • pureVec I (n+2)+l • otherVec I (n+2)

def table (s : Bool) (r : ℕ) (u a b c l m h d f i j : ℂ) : Index n → Index n → Vec D
  | .inl k, .inl v => pureVec I (k.val+v.val+1)
  | .inl k, .inr (.inl v) | .inr (.inl v), .inl k => xx I s k.val v.val
  | .inr (.inl k), .inr (.inl v) => yy I s r u k.val v.val
  | .inl k, .inr (.inr p) | .inr (.inr p), .inl k => xyRad I s (if p then j else i) k.val
  | .inr (.inl k), .inr (.inr p) | .inr (.inr p), .inr (.inl k) =>
    yRad I s (if p then f else d) (if p then j else i) k.val
  | .inr (.inr p), .inr (.inr q) =>
    if p then if q then tip I c h else tip I b m else if q then tip I b m else tip I a l

theorem vanish (hn : maximal A^(n+3+1) = ⊥) (hx : x ∈ maximal A) :
    x^(n+4) = 0 := by
  have h := Ideal.pow_mem_pow hx (n+3+1)
  rw [hn] at h
  exact h

theorem vanishB (hn : maximal A^(n+3+1) = ⊥) (hx : x ∈ maximal A) (hy : y ∈ maximal A)
    (k : ℕ) (hk : n+3 ≤ k) : branch s x y k = 0 := by
  cases s
  · change x^k*y = 0
    have hv := Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hx k)
    exact top_zero hn hv hy
  exact pow_eq_zero_of_le (by omega : n+4 ≤ k+1) (vanish hn hy)

def eval (s : Bool) (x y z w : A.carrier) := readWords I x z w (branch s x y)

theorem eval_cross (g : Frame A s n x y z w)
    (hr : if s then x*y = 0 else y^2 = u • x^(r+1)) (k v : ℕ) :
    eval I s x y z w (xx I s k v) = x^(k+1)*branch s x y v := by
  cases s
  · change readWords _ _ _ _ _ (otherVec _ _) = _
    rw [read_other _ _ _ _ _ (vanishB g.cut g.gen.left g.gen.mid)]
    simp only [branch,Bool.false_eq_true,if_false,pow_add,pow_one]
    ring
  change x*y = 0 at hr
  change eval _ _ _ _ _ _ 0 = x^(k+1)*y^(v+1)
  rw [map_zero,pow_succ,pow_succ,mul_mul_mul_comm,hr,mul_zero]

theorem eval_yy (g : Frame A s n x y z w)
    (hr : if s then x*y = 0 else y^2 = u • x^(r+1)) (k v : ℕ) :
    eval I s x y z w (yy I s r u k v) = branch s x y k*branch s x y v := by
  unfold eval yy
  cases s
  · change readWords _ _ _ _ _ (u • pureVec _ _) = x^k*y*(x^v*y)
    change y^2 = u • x^(r+1) at hr
    rw [map_smul,read_pure _ _ _ _ _ (vanish g.cut g.gen.left),
      mul_mul_mul_comm,← pow_two,hr]
    simp only [Algebra.smul_def,pow_add,pow_one]
    ring
  simp only [if_true,read_other _ _ _ _ _ (vanishB g.cut g.gen.left g.gen.mid),
    branch,pow_add,pow_one]
  ring

theorem eval_tip (g : Frame A s n x y z w) :
    eval I s x y z w (tip I a l) = out (x^(n+3)) (top s n x y) a l := by
  unfold eval tip
  rw [map_add,map_smul,map_smul,read_pure _ _ _ _ _ (vanish g.cut g.gen.left),
    read_other _ _ _ _ _ (vanishB g.cut g.gen.left g.gen.mid)]
  rw [Algebra.smul_def,Algebra.smul_def]
  rfl

theorem eval_xz (g : Frame A s n x y z w) {p : A.carrier} (he : x*p = XZ s n x y i)
    (k : ℕ) : eval I s x y z w (xyRad I s i k) = x^(k+1)*p := by
  unfold eval xyRad
  cases k with
  | zero =>
    cases s <;> simp only [XZ,if_true,Bool.false_eq_true,if_false,pow_one,map_smul,map_zero,
      read_other _ _ _ _ _ (vanishB g.cut g.gen.left g.gen.mid),
      branch,Nat.zero_add] at he ⊢ <;> simpa only [Algebra.smul_def] using he.symm
  | succ k =>
    have hm : x*p ∈ maximal A^(n+3) := by
      rw [he,XZ]
      split
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.gen.mid _)
      exact Submodule.zero_mem _
    rw [if_neg (by omega),map_zero,pow_succ,mul_assoc,mul_comm _ (x*p)]
    exact (top_zero g.cut hm (Ideal.pow_le_self (by omega : k+1 ≠ 0)
      (Ideal.pow_mem_pow g.gen.left _))).symm

theorem eval_yz (g : Frame A s n x y z w) {p : A.carrier} (he : y*p = YZ s n x y d i)
    (k : ℕ) : eval I s x y z w (yRad I s d i k) = branch s x y k*p := by
  unfold eval yRad
  cases k with
  | zero =>
    rw [if_pos rfl,map_add,map_smul,read_pure _ _ _ _ _ (vanish g.cut g.gen.left)]
    cases s <;> simp only [YZ,out,if_true,Bool.false_eq_true,if_false,pow_zero,pow_one,one_mul,
      map_smul,map_zero,add_zero,read_other _ _ _ _ _ (vanishB g.cut g.gen.left g.gen.mid),
      branch,Nat.zero_add] at he ⊢ <;> simpa only [Algebra.smul_def] using he.symm
  | succ k =>
    have hm : y*p ∈ maximal A^(n+3) := by
      rw [he,YZ]
      split
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.gen.left _)
      exact out_mem (s := false) g.gen.left g.gen.mid
    rw [if_neg (by omega),map_zero]
    cases s
    · change 0 = x^(k+1)*y*p
      rw [mul_assoc,mul_comm _ (y*p)]
      exact (top_zero g.cut hm (Ideal.pow_le_self (by omega : k+1 ≠ 0)
        (Ideal.pow_mem_pow g.gen.left _))).symm
    change 0 = y^(k+1+1)*p
    rw [pow_succ,mul_assoc,mul_comm _ (y*p)]
    exact (top_zero g.cut hm (Ideal.pow_le_self (by omega : k+1 ≠ 0)
      (Ideal.pow_mem_pow g.gen.mid _))).symm

theorem product (H : Clean A s n x y z w a b c l m h d f i j)
    (hr : if s then x*y = 0 else y^2 = u • x^(r+1)) (v k : Index n) :
    eval I s x y z w (table I s r u a b c l m h d f i j v k) =
      words x z w (branch s x y) v * words x z w (branch s x y) k := by
  obtain ⟨g,h1,h2,h3,h4,h5,h6,h7⟩ := H
  rcases v with v|v|(_|_) <;> rcases k with k|k|(_|_) <;>
    simp only [table,words,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,if_true,
      eval_cross I g hr,eval_yy I g hr,eval_xz I g h4,eval_xz I g h5,eval_yz I g h6,
      eval_yz I g h7,eval_tip I g]
  · unfold eval
    rw [read_pure _ _ _ _ _ (vanish g.cut g.gen.left)]
    simp only [pow_add,pow_one]
    ring
  all_goals first | exact mul_comm _ _ | rw [← pow_two,h1] | rw [← pow_two,h3] |
    exact h2.symm | exact h2.symm.trans (mul_comm _ _)

theorem realize (H : Ready A s n r u a b c l m h d f i j) :
    ∃ F : Vec D →ₗ[ℂ] A.carrier, LinearMap.range F = powerSpace A 1 ∧
      ∀ v k, F (table I s r u a b c l m h d f i j (I.symm v) (I.symm k)) =
        F (basisVector v)*F (basisVector k) := by
  obtain ⟨x,y,z,w,H,hr⟩ := H
  have hg := H.1.gen
  have hb : branch s x y 0 = y := by cases s <;> simp [branch]
  have hm (k : ℕ) : branch s x y k ∈ maximal A := by
    cases s
    · exact Ideal.mul_mem_left _ _ hg.mid
    exact Ideal.pow_le_self (by omega : k+1 ≠ 0) (Ideal.pow_mem_pow hg.mid _)
  refine ⟨_,read_range I x z w (branch s x y) hg H.1.cut hb hm
    (fun k v ↦ ⟨_,product I H hr k v⟩),?_⟩
  intro v k
  obtain ⟨v,rfl⟩ := I.surjective v
  obtain ⟨k,rfl⟩ := I.surjective k
  rw [I.symm_apply_apply,I.symm_apply_apply,read_basis,read_basis]
  exact product I H hr v k
end HilbertModality.Quartet
