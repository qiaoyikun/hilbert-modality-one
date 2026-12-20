import HilbertModality.SparseChanges
import HilbertModality.FrameRigid
import HilbertModality.FanParameters

/-! Two evaluation tails with a third mixed quadratic and six socle coefficients. -/
noncomputable section
namespace HilbertModality.Rows.Fork
open Module Fibers TopLayer Lex
variable {H : HF} {n d : ℕ} {i j : ℕ}

def slots : Finset W := {0 ::ₘ {0},1 ::ₘ {1},2 ::ₘ {3}}

def base : System := fun k ↦ if k = 2 then plain slots else plain (box 4 1)

structure Shape (H : HF) : Prop where
  adm : Admissible H
  first : embDim H = 4
  mid : coeff H 2 = 3
  end_dim : coeff H 3 = 2

theorem slot_degree {a : W} (ha : a ∈ slots) : a.card = 2 ∧ fits 4 a := by
  simp only [slots,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;> simp [fits]

theorem slot_out (hh : i ::ₘ {j} ∉ slots) (f) (hf : f ∈ base 2) : f (i ::ₘ {j}) = 0 := by
  obtain ⟨w,hw,rfl⟩ := plain_mem (s := slots) hf
  exact if_neg fun e : i ::ₘ {j} = w ↦ hh (e.symm ▸ hw)

theorem layer (h : Shape H) : Layered H 2 base where
  size k hk hu := by
    interval_cases k
    · change Sized 1 (embDim H) (plain (box 4 1))
      rw [h.first];exact box_size 4 1
    rw [h.mid,show (3 : ℕ) = slots.card by decide]
    exact plain_size fun _ hw ↦ (slot_degree hw).1
  homogeneous k hk hu _ hf := by
    interval_cases k
    · exact (box_mem (n := 4) hf).1
    have hh : plain slots ⊆ plain (box 4 2) := by
      intro f hf
      obtain ⟨w,hw,rfl⟩ := plain_mem hf
      exact delta_mem (mem_box.mpr (slot_degree hw))
    exact (box_mem (hh hf)).1
  step k hk hu f hf l := by
    obtain rfl : k = 1 := by omega
    obtain ⟨w,hw,rfl⟩ := plain_mem (s := slots) hf
    have hh := box_mem (delta_mem (mem_box.mpr (slot_degree hw)))
    exact in_box (R := base) (n := 4) (k := 1) le_rfl (hh.1.shifted l) (hh.2.shifted l)

theorem fan (h : Shape H) : Fan H base 2 2 2 axis := by
  refine ⟨h.adm,le_rfl,le_rfl,by decide,h.end_dim,by decide,h.end_dim.ge,layer h,?_,
    fun q _ ↦ Frame.diffAxis q⟩
  intro i hi
  apply Submodule.subset_span
  rw [point_axis]
  apply delta_mem (s := slots)
  interval_cases i <;> decide

abbrev Index := Fin 2 × Fin 3

def first (i : ℕ) (l : Fin 3) := if l.val < 2 then 2 + l.val else 1-i
def second (l : Fin 3) := if l.val < 2 then 2 + l.val else 2
def input (i : ℕ) (l : Fin 3) : W := first i l ::ₘ {second l}

theorem inj (hi : i < 2) : Function.Injective (input i) := by
  interval_cases i <;> intro l m h <;> fin_cases l <;> fin_cases m <;>
    first | rfl | exfalso; exact (by decide : _ ≠ _) h

theorem inp (hi : i < 2) (l) :
    input i l ∈ box 4 2 ∧ input i l ∉ slots ∧ i ≠ first i l ∧ 2 ≤ second l := by
  interval_cases i <;> fin_cases l <;>
    norm_num [mem_box,fits,input,first,second,slots,Stem.two_eq]

def row (x : Index → ℂ) (i : ℕ) : Row :=
  if hi : i < 2 then mix (input i) (fun l ↦ x (⟨i,hi⟩,l)) else 0

theorem edit (x : Index → ℂ) : Edit base 2 2 (row x) := by
  apply InBox.edit le_rfl (n := 4) le_rfl
  intro i hi
  rw [row,dif_pos hi]
  exact ⟨(mix_box _ (fun l ↦ (inp hi l).1)).1,(mix_box _ (fun l ↦ (inp hi l).1)).2⟩

theorem poly (i : ℕ) (a : W) : PolyOn id (fun x : Index → ℂ ↦ row x i a) := by
  by_cases hi : i < 2
  · simp only [row,dif_pos hi,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact PolyOn.sum (f := fun (x : Index → ℂ) l ↦ x (⟨i,hi⟩,l) * delta (input i l) a)
      (fun _ ↦ (PolyOn.coord _ _).mul (PolyOn.const _ _))
  simp only [row,dif_neg hi]
  exact PolyOn.const _ _

def sys (H : HF) (x : Index → ℂ) := rays H base 2 axis (row x)

theorem family (h : Shape H) : Motion.Family H Set.univ (sys H) 4 :=
  ⟨constructible_univ,fun _ _ ↦ (fan h).valid (edit _),
    (fan h).vary (fun _ _ ↦ edit _) poly,
    fun _ ↦ (fan h).first rfl _,fun _ B ↦ (fan h).letters (edit _) rfl B⟩

theorem rigid (h : Shape H) : Motion.Changes H Set.univ (sys H)
    (fun x y (A : Subst 4) ↦ Motion.Fix A 4 → x.val = y.val) := by
  intro x y B C u A hu hf
  funext ⟨i,l⟩
  obtain ⟨ha,hb,hc,hd⟩ := inp i.isLt l
  have he := (fan h).read_single (edit y) (edit x) i.isLt hu
    (c := 1) (by rw [hf _ (i.isLt.trans (by decide)),one_smul])
    (w := {second l}) (by simp)
    (fun j hj ↦ by simp [ev,axis,show second l ≠ j by omega,show j ≠ second l by omega])
    (first i l) (by simp [axis,hc,Ne.symm hc]) (fun _ ↦ slot_out hb)
  have hy : Bounded 4 (row y i.val) := by
    rw [row,dif_pos i.isLt]
    exact (mix_box _ (fun l ↦ (inp i.isLt l).1)).2
  have hx := hf.pull le_rfl (mem_box.mp ha).2 hy
  unfold input at hx
  rw [one_pow,one_mul,hx] at he
  change row x i.val (input i.val l) = row y i.val (input i.val l) at he
  simpa only [row,dif_pos i.isLt,mix_at (inj i.isLt)] using he
end HilbertModality.Rows.Fork
