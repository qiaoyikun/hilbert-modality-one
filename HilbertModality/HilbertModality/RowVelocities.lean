import HilbertModality.InfinitesimalFamilies

/-! The Leibniz rule on the dual of a filtered presentation by words. -/
noncomputable section
namespace HilbertModality.Rows.Tangent
open Module Fibers TopLayer Infinitesimal
variable {H : HF} {k d : ℕ} {R : System} {f g : Row} {i j : ℕ} {D : ℂ →+ ℂ}

abbrev Change := ℕ → Row →ₗ[ℂ] ℂ

def part (a : W) (f : Row) : Row := fun b ↦ if b = 0 then 0 else f (a+b)

theorem part_shift (a : W) (f : Row) (i : ℕ) :
    part a (shift i f) = part (i ::ₘ a) f := by
  funext b
  by_cases hb : b = 0 <;> simp [part,hb,shift_eval,Multiset.cons_add]

theorem commute (i j : ℕ) (f : Row) : shift i (shift j f) = shift j (shift i f) := by
  funext a
  simp only [shift_eval,Multiset.cons_ne_zero,if_false,Multiset.cons_swap j i]

section
variable (A : Change)

/-- Apply one infinitesimal change of generator at a time in the word. -/
def insertions (a : W) : Row → ℂ :=
  Multiset.recOn (C := fun _ ↦ Row → ℂ) a (fun _ ↦ 0)
    (fun i b p f ↦ A i (part b f) + p (shift i f)) (by
      intro i j b p
      apply heq_of_eq
      funext f
      simp only [part_shift,commute i j]
      abel)

theorem empty (f : Row) : insertions A 0 f = 0 := rfl

theorem cons (i : ℕ) (a : W) (f : Row) :
    insertions A (i ::ₘ a) f = A i (part a f) + insertions A a (shift i f) := by
  simp only [insertions,Multiset.recOn_cons]

def rate (D : ℂ →+ ℂ) (f : Row) : Row := fun a ↦ D (f a) - insertions A a f

end

section
variable {B : Model H R}

def Represents (B : Model H R) (F : Row →ₗ[ℂ] ℂ) (v : Space H) :=
  ∀ L f, B.Records L f → F f = L v

theorem representation (B : Model H R) (v : Space H) : ∃ F, Represents B F v := by
  have h : v ∈ words B.val 0 := by rw [B.gen];trivial
  induction h using Submodule.span_induction with
  | mem v h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨LinearMap.proj a,fun _ _ hf ↦ (hf a ha).symm⟩
  | zero => exact ⟨0,fun _ _ _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,hF⟩ := hx
    obtain ⟨G,hG⟩ := hy
    exact ⟨F+G,fun L f hf ↦ by simp [hF L f hf,hG L f hf]⟩
  | smul c x _ hx =>
    obtain ⟨F,hF⟩ := hx
    exact ⟨c • F,fun L f hf ↦ by simp [hF L f hf]⟩

variable {A : Change} {v : Velocity B.law D}

theorem effect (h : ∀ i, Represents B (A i) (v.op (B.val {i}))) {a : W} (ha : 0 < a.card)
    {L} (hf : B.Records L f) : insertions A a f = L (v.op (B.val a)) := by
  induction a using Multiset.induction_on generalizing L f with
  | empty => simp at ha
  | cons i a ih =>
    rw [cons]
    by_cases hz : a = 0
    · subst a
      rw [empty,add_zero]
      apply h i L
      intro b hb
      simp [part,Multiset.card_pos.mp hb,hf b hb]
    have hp := Multiset.card_pos.mpr hz
    have hw : B.Records (L.comp (B.law (B.val a))) (part a f) := by
      intro b hb
      simp [part,Multiset.card_pos.mp hb,B.tab _ _ hp hb,hf (a+b) (by rw [Multiset.card_add];omega)]
    have hs : B.Records (L.comp (B.law (B.val {i}))) (shift i f) := by
      intro b hb
      simp [shift_eval,Multiset.card_pos.mp hb,B.tab {i} b (by simp) hb,Multiset.singleton_add,
        hf (i ::ₘ b) (by simp)]
    rw [h i _ _ hw,ih hp hs,LinearMap.comp_apply,LinearMap.comp_apply,← Multiset.singleton_add,
      ← B.tab {i} a (by simp) hp,v.product,map_add,B.tab.comm B.gen (B.val a)]

end

section
variable {A : Change}

def Moves (R : System) (A : Change) (D : ℂ →+ ℂ) :=
  ∀ f ∈ reads R, ∃ g ∈ reads R, ∀ a : W, 0 < a.card → rate A D f a = g a

theorem moves {B : Model H R} (hD : Leibniz D) (v : Velocity B.law D) :
    ∃ A, Moves R A D := by
  choose A hA using fun i ↦ representation B (v.op (B.val {i}))
  refine ⟨A,?_⟩
  intro f hf
  obtain ⟨L,hL⟩ := B.observer hf
  unfold Leibniz at hD
  let M : Space H →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ D (L x) - L (v.op x)
      map_add' := by intros;simp only [map_add];abel
      map_smul' := by
        intros
        simp only [map_smul,smul_eq_mul,hD,v.scalar,map_add,RingHom.id_apply]
        ring }
  obtain ⟨g,hg,hM⟩ := B.coords.complete M
  refine ⟨g,hg,fun a ha ↦ ?_⟩
  rw [← hM,rate,effect hA ha hL,← hL _ ha]
  rfl

theorem vanish (A : Change) {a : W} (hz : ∀ b : W, a.card ≤ b.card → f b = 0) :
    insertions A a f = 0 := by
  induction a using Multiset.induction_on generalizing f with
  | empty => rfl
  | cons i a ih =>
    have h : part a f = 0 := by
      funext b
      by_cases hb : b = 0
      · simp [part,hb]
      have := Multiset.card_pos.mpr hb
      simp [part,hb,hz (a+b) (by simp;omega)]
    rw [cons,h,map_zero,zero_add,ih]
    intro b hb
    simp [shift_eval,hz (i ::ₘ b) (by simpa using hb)]

theorem Moves.leading (h : Moves R A D) (hr : Valid H R) (hk : 0 < k)
    (hf : f ∈ reads R) (ht : ∀ a : W, k < a.card → f a = 0) :
    ∃ g ∈ hull R k, ∀ a : W, a.card = k → rate A D f a = g a := by
  obtain ⟨p,hp,he⟩ := h _ hf
  have hu := trim hr hp (k := k) (by
    intro a ha
    rw [← he a (by omega),rate,ht _ ha,map_zero,vanish _ (fun b hb ↦ ht b (by omega)),sub_zero])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [split_through,Submodule.mem_sup] at hu
  obtain ⟨u,hu,g,hg,rfl⟩ := hu
  exact ⟨g,hg,fun a ha ↦ by rw [he _ (by omega),Pi.add_apply,late hr hu _ (by omega),zero_add]⟩

theorem Moves.atLevel (h : Moves R A D) (hr : Valid H R) (hk : 0 < k) (hf : f ∈ R k) :
    ∃ g ∈ hull R k, ∀ a : W, a.card = k → rate A D f a = g a :=
  h.leading hr hk (read hk hf) (hr.support k hk f hf)

end

section
variable (A : Change)

theorem part_part (a b : W) (f : Row) : part a (part b f) = part (b+a) f := by
  funext c
  by_cases hc : c = 0 <;> simp [part,hc,add_assoc]

theorem shift_part (a : W) (f : Row) (i : ℕ) :
    shift i (part a f) = part a (shift i f) := by
  funext b
  by_cases hb : b = 0 <;> simp [part,hb,shift_eval]

theorem part_zero (f : Row) (a : W) (h : f 0 = 0) : part 0 f a = f a := by
  by_cases ha : a = 0 <;> simp [part,ha,h]

theorem same (a : W) (h : ∀ b : W, b ≠ 0 → f b = g b) :
    insertions A a f = insertions A a g := by
  induction a using Multiset.induction_on generalizing f g with
  | empty => rfl
  | cons i a ih =>
    have ht : part a f = part a g := by
      funext b
      by_cases hb : b = 0 <;> simp [part,hb,h]
    rw [cons,cons,ht,ih (f := shift i f) (g := shift i g)]
    intro b hb
    simp [shift_eval,hb,h]

theorem along (i n : ℕ) (a : W) (f : Row) :
    insertions A (pure i n + a) f =
      n * A i (part (pure i (n-1) + a) f) + insertions A a (part (pure i n) f) := by
  induction n generalizing f with
  | zero =>
    simp only [pure,Multiset.replicate_zero,zero_add,Nat.cast_zero,zero_mul]
    exact same _ _ (by intro b hb;simp [part,hb])
  | succ n ih =>
    rw [Nat.add_sub_cancel,pure,Multiset.replicate_succ,Multiset.cons_add,cons,ih,part_shift,
      part_shift]
    cases n
    · simp [pure]
    simp [pure,Multiset.replicate_succ]
    ring

end

def mon (i j k : ℕ) : W := pure 0 i + (pure 1 j + pure 2 k)

@[simp] theorem mon_card (i j k : ℕ) : (mon i j k).card = i+j+k := by
  simp [mon,add_assoc]

theorem xstep (i j k : ℕ) : mon i j k + {0} = mon (i+1) j k := by
  rw [add_comm,Multiset.singleton_add]
  simp [mon,pure,Multiset.replicate_succ]

theorem ystep (i j k : ℕ) : mon i j k + {1} = mon i (j+1) k := by
  rw [add_comm,Multiset.singleton_add]
  simp [mon,pure,Multiset.replicate_succ]

theorem zstep (i j k : ℕ) : mon i j k + {2} = mon i j (k+1) := by
  rw [add_comm,Multiset.singleton_add]
  simp [mon,pure,Multiset.replicate_succ]

variable (A : Change)

def lin (i j : ℕ) := A i (delta {j})

theorem formula (i j k : ℕ) (f : Row) :
    insertions A (mon i j k) f =
      i * A 0 (part (mon (i-1) j k) f) +
        (j * A 1 (part (mon i (j-1) k) f) + k * A 2 (part (mon i j (k-1)) f)) := by
  have he (n) (g : Row) : insertions A (pure 2 n) g =
      n * A 2 (part (pure 2 (n-1)) g) := by
    simpa only [add_zero,empty] using along A 2 n 0 g
  simp only [mon,along,he,part_part,add_assoc]

theorem entry (i : ℕ) (a : W) (h : ∀ b : W, 2 ≤ b.card → f (a+b) = 0)
    (hb : ∀ l, 3 ≤ l → f (a+{l}) = 0) :
    A i (part a f) =
      lin A i 0 * f (a+{0}) + lin A i 1 * f (a+{1}) + lin A i 2 * f (a+{2}) := by
  have he : part a f = f (a+{0}) • delta {0} + f (a+{1}) • delta {1} + f (a+{2}) • delta {2} := by
    funext b
    by_cases ht : b.card = 1
    · obtain ⟨l,rfl⟩ := Multiset.card_eq_one.mp ht
      rcases l with _|_|_|l <;> simp [part,delta,hb]
    have hx (i : ℕ) : b ≠ {i} := by intro e;apply ht;rw [e];rfl
    by_cases hu : b = 0
    · simp [part,hu,delta]
    have := Multiset.card_pos.mpr hu
    simp [part,hu,delta,hx,h b (by omega)]
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul,lin]
  ring

/-- A single extra observation of degree r is harmless on words with
at least two letters killed by its evaluation point. -/
theorem free_add (a : W) (f g : Row) :
    insertions A a (f+g) = insertions A a f + insertions A a g := by
  induction a using Multiset.induction_on generalizing f g with
  | empty => simp [empty]
  | cons i a ih =>
    have hp : part a (f+g) = part a f + part a g := by
      funext b;by_cases hb : b = 0 <;> simp [part,hb]
    rw [cons,cons,cons,hp,map_add,map_add,ih]
    abel

theorem blind {p : Point} (r : ℕ) (hu : 0 < i+j+k) (hx : 0 < i → ev p (mon (i-1) j k) = 0)
    (hy : 0 < j → ev p (mon i (j-1) k) = 0) (hz : 0 < k → ev p (mon i j (k-1)) = 0)
    (D : ℂ →+ ℂ) :
    rate A D (point p r) (mon i j k) = 0 := by
  have he {a : W} (h : ev p a = 0) : part a (point p r) = 0 := by
    funext b;simp [part,point,atDeg,ev_add,h]
  have hv : ev p (mon i j k) = 0 := by
    by_cases hi : 0 < i
    · rw [← Nat.sub_add_cancel hi,← xstep,ev_add,hx hi,zero_mul]
    by_cases hj : 0 < j
    · rw [← Nat.sub_add_cancel hj,← ystep,ev_add,hy hj,zero_mul]
    by_cases hk : 0 < k
    · rw [← Nat.sub_add_cancel hk,← zstep,ev_add,hz hk,zero_mul]
    omega
  have hs : point p r (mon i j k) = 0 := by simp [point,atDeg,hv]
  rw [rate,formula,hs,map_zero]
  have aux (l n : ℕ) (a : W) (ha : 0 < n → ev p a = 0) :
      (n:ℂ) * A l (part a (point p r)) = 0 := by
    by_cases hn : 0 < n
    · rw [he (ha hn),map_zero,mul_zero]
    simp [show n = 0 by omega]
  rw [aux 0 _ _ hx,aux 1 _ _ hy,aux 2 _ _ hz]
  simp

theorem rate_add (D : ℂ →+ ℂ) (a : W) (f g : Row) :
    rate A D (f+g) a = rate A D f a + rate A D g a := by
  simp only [rate,Pi.add_apply,map_add,free_add]
  abel

theorem blind_axis (D : ℂ →+ ℂ) (r : ℕ) (h : 2 ≤ j+k) :
    rate A D (point (axis 0) r) (mon i j k) = 0 := by
  apply blind _ _ (by omega)
  all_goals
    intro he
    simp (disch := omega) [mon,ev_add,axis,zero_pow]
    omega

theorem simple (h : Supported d f) (hb : Bounded 3 f)
    (m : ℕ) (a : W) (ha : a.card+1 = d) :
    A m (part a f) =
      lin A m 0 * f (a+{0}) + lin A m 1 * f (a+{1}) + lin A m 2 * f (a+{2}) := by
  apply entry
  · intro b hu;exact h _ (by rw [Multiset.card_add];omega)
  intro l hl
  exact hb _ fun hn ↦ (not_lt.mpr hl) (hn l (by simp))

def orbit (m i j k : ℕ) (f : Row) :=
  lin A m 0*f (mon (i+1) j k)+lin A m 1*f (mon i (j+1) k)+lin A m 2*f (mon i j (k+1))

theorem top (D : ℂ →+ ℂ) (h : Supported d f) (hb : Bounded 3 f) (hd : i+j+k = d) :
    rate A D f (mon i j k) = D (f (mon i j k)) -
      (i * orbit A 0 (i-1) j k f + (j * orbit A 1 i (j-1) k f + k * orbit A 2 i j (k-1) f)) := by
  have aux (l n a b c : ℕ) (ha : 0 < n → a+b+c+1 = d) :
      (n:ℂ)*A l (part (mon a b c) f) = n*orbit A l a b c f := by
    by_cases hn : 0 < n
    · rw [simple A h hb _ _ (by rw [mon_card,ha hn]),xstep,ystep,zstep];rfl
    simp [show n = 0 by omega]
  rw [rate,formula,aux 0 _ _ _ _ (by omega),aux 1 _ _ _ _ (by omega),
    aux 2 _ _ _ _ (by omega)]
end HilbertModality.Rows.Tangent
