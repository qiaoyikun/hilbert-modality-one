import HilbertModality.Growth

/-! Macaulay raising and the addition of two blocks of monomials. -/

namespace HilbertModality.Lex
open Nat

theorem raise_zero (d : ℕ) : macaulay d 0 = 0 := by
  cases d <;> simp [macaulay]

theorem raise_full (d n : ℕ) :
    macaulay (d+1) (multichoose n (d+1)) = multichoose n (d+2) := by
  have he : base d (multichoose n (d+1)) = n := base_eq le_rfl
    (multi_strict d (Nat.lt_succ_self _))
  rw [raise_step, rem, he, Nat.sub_self, raise_zero, Nat.add_zero]

theorem raise_one (n : ℕ) : macaulay 1 n = multichoose n 2 := by
  simpa using raise_full 0 n

theorem decompose (d h : ℕ) : multichoose (base d h) (d+1) + rem d h = h :=
  Nat.add_sub_of_le (lower d h)

/-- A block expansion remains valid up to and including the next full block. -/
theorem raise_block {d n r : ℕ} (hr : r ≤ multichoose (n+1) (d+1)) :
    macaulay (d+2) (multichoose n (d+2) + r) =
      multichoose n (d+3) + macaulay (d+1) r := by
  rcases hr.eq_or_lt with he | ht
  · rw [he, ← multichoose_succ_succ, raise_full, raise_full]
    exact multichoose_succ_succ _ _
  · have he : base (d+1) (multichoose n (d+2) + r) = n := by
      refine base_eq (Nat.le_add_right _ _) ?_
      rw [multichoose_succ_succ]
      exact Nat.add_lt_add_left ht _
    rw [raise_step, rem, he, Nat.add_sub_cancel_left]

theorem raise_mono (d : ℕ) : Monotone (macaulay d) := by
  induction d with
  | zero => intro a b _; simp [macaulay]
  | succ d ih =>
    intro a b hab
    rcases (base_mono d hab).eq_or_lt with he | ht
    · rw [raise_step, raise_step d b, rem, rem, he]
      exact Nat.add_le_add_left (ih (Nat.sub_le_sub_right hab _)) _
    · have hp : 0 < base d b := Nat.zero_lt_of_lt ht
      have hlt := (upper d a).trans_le ((multi_strict d).monotone ht)
      exact (raise_lt hp hlt).le.trans (by rw [raise_step]; exact Nat.le_add_right _ _)

theorem raise_ge (d h : ℕ) : h ≤ macaulay (d+1) h := by
  induction d generalizing h with
  | zero =>
    rw [raise_one]
    exact (multi_strict 1).le_apply
  | succ d ih =>
    have hle : ∀ n, multichoose n (d+2) ≤ multichoose n (d+3) := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [multichoose_succ_succ n (d+2)]
        exact Nat.le_add_left _ _
    rw [raise_step]
    exact (decompose (d+1) h).symm.le.trans (Nat.add_le_add (hle _) (ih _))


/-- Move terms from the smaller summand into the larger, up to the block boundary. -/
private def Concentration (d : ℕ) : Prop :=
  ∀ n a b : ℕ, a ≤ multichoose n d → b ≤ multichoose n d →
    macaulay d a + macaulay d b ≤
      macaulay d (min (a+b) (multichoose n d)) + macaulay d (a+b - multichoose n d)

private def Transfer (d : ℕ) : Prop :=
  ∀ n a b : ℕ, a < multichoose n d → b ≤ a → 0 < b →
    ∃ x y : ℕ, x ≤ multichoose n d ∧ y < b ∧ x+y = a+b ∧
      macaulay d a + macaulay d b ≤ macaulay d x + macaulay d y

private theorem concentrate {d : ℕ} (ht : Transfer d) : Concentration d := by
  intro n a b ha hb
  wlog hab : b ≤ a generalizing a b
  · rw [Nat.add_comm (macaulay d a), Nat.add_comm a]
    exact this b a hb ha (by omega)
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases ha.eq_or_lt with rfl | hl
    · rw [min_eq_right (by omega), Nat.add_sub_cancel_left]
    by_cases hz : b = 0
    · subst b
      rw [Nat.add_zero, min_eq_left ha, Nat.sub_eq_zero_of_le ha]
    obtain ⟨x,y,hx,hy,e,hle⟩ := ht n a b hl hab (by omega)
    apply hle.trans
    rw [← e]
    exact ih y hy x hx (by omega) (by omega)

private theorem add_le {d : ℕ} (hc : Concentration (d+1)) (a b : ℕ) :
    macaulay (d+1) a + macaulay (d+1) b ≤ macaulay (d+1) (a+b) := by
  have h : a+b ≤ multichoose (a+b) (d+1) := (multi_strict d).le_apply
  have he := hc (a+b) a b (by omega) (by omega)
  rwa [min_eq_left h, Nat.sub_eq_zero_of_le h, raise_zero, Nat.add_zero] at he

private theorem transfer_one : Transfer 1 := by
  rintro n a (_|b) ha hab hb
  · omega
  refine ⟨a+1,b,ha,by omega,by omega,?_⟩
  have h (t : ℕ) : macaulay 1 (t+1) = macaulay 1 t + (t+1) := by
    rw [raise_one, raise_one, multichoose_succ_succ t 1, multichoose_one_right]
  rw [h a, h b]
  omega


private theorem transfer_succ {d : ℕ} (hc : Concentration (d+1)) : Transfer (d+2) := by
  intro n a b ha hab hb
  let i := base (d+1) a
  let j := base (d+1) (b-1)
  let u := rem (d+1) a
  let v := b - multichoose j (d+2)
  have hij : j ≤ i := base_mono _ (by omega)
  have hi : i < n := (multi_strict (d+1)).lt_iff_lt.mp ((lower _ a).trans_lt ha)
  have he : multichoose i (d+2) + u = a := decompose _ _
  have hu : u < multichoose (i+1) (d+1) := rem_lt _ _
  have hj : multichoose j (d+2) ≤ b-1 := lower _ _
  have hv0 : 0 < v := by unfold v; omega
  have hf : multichoose j (d+2) + v = b := by unfold v; omega
  have hv : v ≤ multichoose (j+1) (d+1) := by
    have h : b-1 < multichoose (j+1) (d+2) := upper _ _
    rw [multichoose_succ_succ] at h
    change b-1 < multichoose j (d+2) + multichoose (j+1) (d+1) at h
    omega
  let c := multichoose (i+1) (d+1)
  have hvc : v ≤ c := hv.trans ((multi_strict d).monotone (Nat.succ_le_succ hij))
  have hn : multichoose i (d+2) + c ≤ multichoose n (d+2) := by
    rw [show multichoose i (d+2) + c = multichoose (i+1) (d+2) from
      (multichoose_succ_succ i (d+1)).symm]
    exact (multi_strict (d+1)).monotone hi
  have hy : u+v-c < v := by omega
  refine ⟨multichoose i (d+2) + min (u+v) c, multichoose j (d+2) + (u+v-c),
    by omega, by omega, by omega, ?_⟩
  have eq1 := raise_block (n := i) hu.le
  have eq2 := raise_block (n := j) hv
  rw [he] at eq1
  rw [hf] at eq2
  rw [eq1, eq2, raise_block (n := i) (min_le_right _ c),
    raise_block (n := j) (hy.le.trans hv)]
  have h := hc (i+1) u v hu.le hvc
  unfold c
  omega

private theorem concentration (d : ℕ) : Concentration (d+1) := by
  induction d with
  | zero => exact concentrate transfer_one
  | succ d ih => exact concentrate (transfer_succ ih)

theorem raise_add (d a b : ℕ) :
    macaulay (d+1) a + macaulay (d+1) b ≤ macaulay (d+1) (a+b) :=
  add_le (concentration d) a b


private def Split (d : ℕ) : Prop :=
  ∀ a b, macaulay (d+2) a + min (a+b) (macaulay (d+1) b) ≤ macaulay (d+2) (a+b)

/-- Above the boundary, remove a complete block from the second summand.
If the excess fills its next block, the comparison saturates at u+v. -/
private theorem overflow (d n u v : ℕ) (hv : 0 < v)
    (hr : u+v < multichoose (n+1) (d+1)) (ih : ∀ e < d, Split e) :
    macaulay (d+1) u + min (multichoose n (d+2) + (u+v))
      (macaulay (d+1) (multichoose n (d+1) + v)) ≤
    multichoose n (d+2) + macaulay (d+1) (u+v) := by
  cases d with
  | zero =>
    simp only [Nat.zero_add]
    have hx : macaulay 1 u + (u+v) ≤ macaulay 1 (u+v) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
      rw [raise_one, raise_one, ← Nat.add_assoc u t 1, multichoose_succ_succ _ 1,
        multichoose_one_right]
      exact Nat.add_le_add_right ((multi_strict 1).monotone (Nat.le_add_right u t)) _
    omega
  | succ d =>
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at hr ⊢
    have hx := ih d (by omega) u v
    by_cases hh : v ≤ multichoose (n+1) (d+1)
    · rw [raise_block hh]
      omega
    have hle := raise_mono (d+1) (Nat.le_of_not_ge hh)
    rw [raise_full] at hle
    rw [min_eq_left (by omega)] at hx
    omega

/-- The numerical inequality for splitting a multiset family at one variable.
Write the combined size as a full block plus a remainder. If the first part
lies in the preceding block, concentrate the two remainders at its endpoint. -/
theorem raise_split (d a b : ℕ) :
    macaulay (d+2) a + min (a+b) (macaulay (d+1) b) ≤ macaulay (d+2) (a+b) := by
  suffices h : Split d from h a b
  clear a b
  induction d using Nat.strong_induction_on with
  | h d ih =>
  intro a b
  let n := base (d+1) (a+b)
  let r := rem (d+1) (a+b)
  have he : multichoose n (d+2) + r = a+b := decompose _ _
  have hr : r < multichoose (n+1) (d+1) := rem_lt _ _
  have eq := raise_block (n := n) hr.le
  rw [he] at eq
  rw [eq]
  by_cases ha : multichoose n (d+2) ≤ a
  · let u := a - multichoose n (d+2)
    have heu : multichoose n (d+2) + u = a := Nat.add_sub_of_le ha
    have hu : u + b = r := by omega
    have eqa := raise_block (n := n) (r := u) (by omega : u ≤ multichoose (n+1) (d+1))
    rw [heu] at eqa
    have hin := raise_add d u b
    rw [hu] at hin
    omega
  generalize n = k at he ha hr ⊢
  cases k with
  | zero => simp at ha
  | succ m =>
    have hpas : multichoose (m+1) (d+2) =
        multichoose m (d+2) + multichoose (m+1) (d+1) := multichoose_succ_succ _ _
    have hpas' : multichoose (m+1) (d+3) =
        multichoose m (d+3) + multichoose (m+1) (d+2) := multichoose_succ_succ _ _
    by_cases h : a ≤ multichoose m (d+2)
    · have hl := raise_mono (d+2) h
      rw [raise_full (d+1)] at hl
      change macaulay (d+2) a ≤ multichoose m (d+3) at hl
      have hle := raise_ge d r
      omega
    let u := a - multichoose m (d+2)
    have heu : multichoose m (d+2) + u = a := Nat.add_sub_of_le (by omega)
    have hu : u ≤ multichoose (m+1) (d+1) := by omega
    have eqa := raise_block (n := m) hu
    rw [heu] at eqa
    by_cases h' : u < r
    · let v := r - u
      have hev : u+v = r := by omega
      have heb : multichoose (m+1) (d+1) + v = b := by omega
      have hx := overflow d (m+1) u v (by omega) (by omega) ih
      rw [hev, heb, he] at hx
      omega
    have hc := concentration d (m+1) u b hu (by omega)
    rw [min_eq_right (by omega), show u+b - multichoose (m+1) (d+1) = r by omega,
      raise_full] at hc
    omega

end HilbertModality.Lex
