import HilbertModality.RadialMarkers

/-! A quartic correction carried by the endpoint of a single long branch. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Panel.Solo
open Module Fibers TopLayer Infinitesimal Lex Curve
variable {H : HF} {k : ℕ} {R : System} {f g : Row} {i j : ℕ} {D : ℂ →+ ℂ} {A : Change}
variable {w : ℕ → ℂ} {T : Row}

def one (H : HF) (R : System) (j : ℕ) (T : Row) :=
  rays H R 3 (fun _ ↦ axis j) (fun _ ↦ T)

abbrev Path (H : HF) (R : System) (j : ℕ) (T : Row) :=
  Branch H R 3 1 (fun _ ↦ axis j) (fun _ ↦ T)

structure Close (j : ℕ) (T : Row) : Prop where
  late : ∀ w : W, 4 < w.card → T w = 0
  missing : T (pure j 4) = 0

theorem Close.z (h : Close j T) (hk : 3 < k) : T (pure j k) = 0 := by
  rcases (show 4 ≤ k from hk).eq_or_lt with rfl|he
  · exact h.missing
  exact h.late _ (by rw [pure_card];omega)

theorem make (ha : Admissible H) (hc : coeff H 4 = 1) (hb : Base H R 3)
    (hp : point (axis j) 3 ∈ through R 3)
    (ht : Close j T) (hs : ∀ i, shift i T ∈ through R 3) :
    Path H R j T := by
  refine ⟨ha,by decide,hc,by decide,hb,fun _ _ ↦ hp,fun _ _ ↦ hs,
    fun _ _ ↦ ht.late,?_⟩
  intro k hk _
  have hm := (tail ha (by decide : 0 < 4) (hc.trans_le (by decide)) hk).trans hc.le
  refine full_pivots (fun _ ↦ pure j k) (fun _ ↦ pure_card _ _) ?_
  intro l i
  have he : l = i := Fin.ext (by omega)
  simp only [tip,Pi.add_apply,point_axis,delta,if_true,he]
  split <;> simp [ht.z hk]

theorem read_tip (h : Path H R j T) (ht : Close j T) (hg : g ∈ reads (one H R j T))
    {w : W} (hw : w.card = 4) (hn : w ≠ pure j 4) :
    g w = g (pure j (height H 0))*T w := by
  have hl := h.level (by decide : 0 < 1)
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hf
    rw [one,rays] at hk
    split at hk
    · rename_i he
      have hu := h.base.support _ (Nat.succ_pos _) he _ hk
      rw [hu w (by omega),hu _ (by rw [pure_card];omega),zero_mul]
    obtain ⟨i,rfl⟩ := hk
    have hi := i.isLt.trans_le (h.bound (by omega : 3 < k+1))
    have hu : w ≠ pure j (k+1) := by
      intro h
      have : 4 = k+1 := hw.symm.trans ((congrArg Multiset.card h).trans (pure_card _ _))
      exact hn (by rwa [this])
    simp only [tip,Pi.add_apply,point_axis,delta,if_neg hu,show i.val = 0 by omega,zero_add]
    have eq : pure j (height H 0) = pure j (k+1) ↔ k+1 = height H 0 := by
      exact ⟨fun e ↦ by simpa using congrArg Multiset.card e.symm,fun e ↦ by rw [e]⟩
    simp only [eq]
    split <;> simp [ht.z hl]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy,add_mul]
  | smul c _ _ hx => simp [hx,mul_assoc]

theorem axis_rate (A : Change) (hD : Leibniz D) (j : ℕ) (hk : 0 < k) :
    rate A D (point (axis j) k) (pure j k) = -(k*lin A j j) := by
  have he : part (pure j (k-1)) (point (axis j) k) = delta {j} := by
    funext b
    have hu : pure j k = pure j (k-1) + {j} := by
      rw [add_comm,Multiset.singleton_add,← Multiset.replicate_succ,Nat.sub_add_cancel hk]
    by_cases hb : b = 0
    · simp [part,hb,delta]
    simp [part,point_axis,hb,delta,hu]
  have hi := along A j k 0 (point (axis j) k)
  rw [add_zero,add_zero,he,empty,add_zero] at hi
  rw [rate,hi,point_axis]
  simp [delta,hD.one,lin]

theorem test (h : Path H R j T) (ht : Close j T)
    (hD : Leibniz D) (hA : Moves (one H R j T) A D)
    (hz : rate A D T (pure j 4) = 0)
    {w : W} (hw : w.card = 4) (hn : w ≠ pure j 4)
    (hh : rate A D (point (axis j) (height H 0)) w = 0) :
    rate A D T w = -(height H 0 * lin A j j) * T w := by
  have hl := h.level (by decide : 0 < 1)
  obtain ⟨g,hg,he⟩ := hA _ (h.terminal (by decide : 0 < 1))
  have hi : rate A D T (pure j (height H 0)) = 0 := by
    by_cases h₀ : height H 0 = 4
    · rwa [h₀]
    rw [rate,ht.z hl,map_zero,vanish _ (by
      intro b hb;rw [pure_card] at hb;exact ht.late _ (by omega)),sub_zero]
  have hx := read_tip h ht hg hw hn
  rw [← he _ (by omega),← he _ (by rw [pure_card];omega),rate_add,rate_add,
    hh,zero_add,hi,add_zero,axis_rate A hD j (by omega)] at hx
  exact hx

theorem quiet (A : Change) (D : ℂ →+ ℂ) (hs : Supported 3 f) {w : W} (hw : w.card = 4) :
    rate A D f w = 0 := by
  rw [rate,hs _ (by omega),map_zero,vanish _ (fun b hb ↦ hs b (by omega)),sub_zero]

theorem withZ (hb : Bounded 2 f) (i j k : ℕ) : f (mon i j (k+1)) = 0 := by
  apply hb
  intro h
  rw [← zstep] at h
  exact lt_irrefl 2 (h _ (by simp))

theorem addZ (hr : Round A) (hs : Supported 4 f) (hb : Bounded 2 f)
    (h3 : Supported 3 g) (D : ℂ →+ ℂ) (hd : i+j = 4) :
    rate A D (f+g) (mon i j 0) = D ((f+g) (mon i j 0)) - 4*lin A 0 0*((f+g) (mon i j 0)) := by
  have he : Bounded 3 f :=
    fun _ hn ↦ hb _ (fun h ↦ hn (fun l hl ↦ (h l hl).trans (by decide)))
  rw [rate_add,quiet _ _ h3 (by rw [mon_card];omega),add_zero,
    top A D hs he (show i+j+0 = 4 by omega),Pi.add_apply,h3 _ (by rw [mon_card];omega),add_zero]
  have hx : (i:ℂ)*orbit A 0 (i-1) j 0 f =
      i*lin A 0 0*f (mon i j 0) := by
    by_cases hi : i = 0
    · simp [hi]
    simp [orbit,hr.xy,withZ hb,Nat.sub_add_cancel (by omega : 1 ≤ i),mul_assoc]
  have hy : (j:ℂ)*orbit A 1 i (j-1) 0 f =
      j*lin A 0 0*f (mon i j 0) := by
    by_cases hj : j = 0
    · simp [hj]
    simp [orbit,hr.yx,hr.yy,withZ hb,Nat.sub_add_cancel (by omega : 1 ≤ j),mul_assoc]
  have hc : (i:ℂ)+j = 4 := by exact_mod_cast hd
  rw [hx,hy,Nat.cast_zero,zero_mul,add_zero,← add_mul,← add_mul,hc]

theorem killZ (A : Change) (D : ℂ →+ ℂ) (hs : Supported 4 f) (hb : Bounded 2 f)
    (h3 : Supported 3 g) :
    rate A D (f+g) (pure 2 4) = 0 := by
  have he : Bounded 3 f :=
    fun _ hn ↦ hb _ (fun h ↦ hn (fun l hl ↦ (h l hl).trans (by decide)))
  rw [rate_add,quiet _ _ h3 (by decide),add_zero,
    show pure 2 4 = mon 0 0 4 by rfl,top A D hs he (show 0+0+4 = 4 by rfl)]
  norm_num [orbit,withZ hb]
end HilbertModality.Rows.Tangent.Strand.Panel.Solo
