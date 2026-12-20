import HilbertModality.RowGraph
import HilbertModality.AxisCount
import HilbertModality.Penultimate

noncomputable section
namespace HilbertModality.Rows
open TopLayer Lex

def Inside (P : ℕ → Prop) (a : W) := ∀ i ∈ a, P i

theorem pull_window {n : ℕ} {A F : Subst n} {P Q : ℕ → Prop} {a : W} {p : Row}
    (ha : Inside P a) (hp : ∀ b, ¬ Inside Q b → p b = 0)
    (he : ∀ i, P i → ∀ j : Fin n, Q j.val → A i j = F i j) :
    pull A a p = pull F a p := by
  induction a using Multiset.induction_on generalizing p with
  | empty => rfl
  | cons i a ih =>
    have hi := ha i (Multiset.mem_cons_self _ _)
    have hh : Inside P a := fun j hj ↦ ha _ (Multiset.mem_cons_of_mem hj)
    rw [pull_cons,pull_cons]
    apply Finset.sum_congr rfl
    intro j _
    have hp' : ∀ b, ¬ Inside Q b → p (j.val ::ₘ b) = 0 :=
      fun _ hz ↦ hp _ (fun h ↦ hz fun _ hu ↦ h _ (Multiset.mem_cons_of_mem hu))
    rw [ih hh hp']
    by_cases hj : Q j.val
    · rw [he i hi j hj]
    rw [pull_vanish F (f := fun b ↦ p (j.val ::ₘ b))
      (fun _ _ _ ↦ hp _ (fun h ↦ hj (h _ (Multiset.mem_cons_self _ _)))),smul_zero,smul_zero]

theorem plain_apply {k : ℕ} {s : Finset W} {R : System} (hs : plain s ⊆ R k) {p : Row}
    (hp : ∀ a ∉ s, p a = 0) : p ∈ hull R k := by
  have he : p = ∑ a ∈ s, p a • delta a := by
    funext a
    by_cases ha : a ∈ s <;> simp [Finset.sum_apply,delta,ha,hp]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (hs (delta_mem ha)))

def window (n k : ℕ) := (box n k).image (Multiset.map Nat.succ)

theorem win_mem {a : W} {n k : ℕ} :
    a ∈ window n k ↔ a.card = k ∧ Inside (fun i ↦ 1 ≤ i ∧ i ≤ n) a := by
  rw [window,Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hc,hm⟩ := mem_box.mp hb
    refine ⟨by simp [hc],?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    have := hm _ hj
    omega
  rintro ⟨hc,ha⟩
  refine ⟨a.map Nat.pred,mem_box.mpr ⟨by simp [hc],?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    have := ha _ hj
    rw [Nat.pred_eq_sub_one];omega
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl (g := id) (fun i hi ↦ by
    have := ha i hi
    change i.pred.succ = i
    rw [Nat.pred_eq_sub_one];omega)).trans (Multiset.map_id _)

theorem win_card (n k) : (window n k).card = monomialCount n k := by
  rw [window,Finset.card_image_of_injective _ (Multiset.map_injective Nat.succ_injective),
    box_card,Nat.multichoose_eq]
  rfl

end HilbertModality.Rows

namespace HilbertModality.Rows.Window
open TopLayer Lex AxisPatch
variable {H : HF} {n : ℕ}

theorem base (ha : Admissible H) (hn : 4 ≤ embDim H) (hm : 7 ≤ coeff H 2)
    (he : 3 < lastDegree H) (hq : coeff H 3 = 1) :
    ∃ R, Seed H 3 R ∧ plain (window 3 2) ⊆ R 2 := by
  let s := insert (pure 0 2) (window 3 2)
  have hb : s ⊆ box (embDim H) 2 := by
    intro a h
    rcases Finset.mem_insert.mp h with rfl|ht
    · exact axis_box _ (by omega)
    obtain ⟨hc,hf⟩ := win_mem.mp ht
    exact mem_box.mpr ⟨hc,fun i hi ↦ by have := hf i hi;omega⟩
  have hs := Finset.card_insert_le (pure 0 2) (window 3 2)
  rw [win_card] at hs
  have hu : coeff H 2 ≤ (box (embDim H) 2).card := by rw [box_card];exact ha.degree_bound 1
  obtain ⟨t,ht,ht',hc⟩ := Finset.exists_subsuperset_card_eq hb (hs.trans hm) hu
  let R := place (lex H) 2 (plain t)
  have h2 : R 2 = plain t := if_pos rfl
  have hl : Layered H 2 R := by
    refine lex_insert (n := embDim H) ha (by decide) (by simp [monomialCount,embDim]) ?_ ?_
    · rw [← hc]
      exact plain_size (fun _ hi ↦ (mem_box.mp (ht' hi)).1)
    intro p hp
    obtain ⟨a,hh,rfl⟩ := plain_mem hp
    exact box_mem (delta_mem (ht' hh))
  refine ⟨R,⟨ha,by decide,he,by omega,by omega,hl,?_,?_⟩,?_⟩
  · simp [R,place,lex_first]
  · intro i hi
    have hi' : i = 0 := by omega
    rw [hull,h2,hi',point_axis]
    exact Submodule.subset_span (delta_mem (ht (Finset.mem_insert_self _ _)))
  rw [h2]
  intro f hf
  obtain ⟨a,hh,rfl⟩ := plain_mem hf
  exact delta_mem (ht (Finset.mem_insert_of_mem hh))

abbrev Input := ↥(window 3 3)
def w (i : Input) := i.val
def form (x : Input → ℂ) := mix w x

theorem supp (x : Input → ℂ) (a) (ha : a ∉ window 3 3) : form x a = 0 :=
  mix_zero x fun i e ↦ ha (e.symm ▸ i.property)

theorem allowed {R : System} (hr : plain (window 3 2) ⊆ R 2) (x : Input → ℂ) :
    Allowed 3 R (form x) where
  supp := fun a h ↦ Window.supp x _ fun hh ↦ h (win_mem.mp hh).1
  step := by
    intro i
    apply plain_apply hr
    intro a ha
    rw [shift_eval]
    split
    · rfl
    apply Window.supp
    intro hi
    obtain ⟨hc,hf⟩ := win_mem.mp hi
    rw [Multiset.card_cons] at hc
    exact ha (win_mem.mpr ⟨by omega,fun j hj ↦ hf j (Multiset.mem_cons_of_mem hj)⟩)

theorem good (i : Input) : Good 1 3 (w i) := by
  obtain ⟨hc,hf⟩ := win_mem.mp i.property
  have hx : 0 < i.val.card := by omega
  obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp hx
  have hj' := hf _ hj
  obtain ⟨a,ha⟩ := Multiset.exists_cons_of_mem hj
  refine ⟨hc,?_,j,a,ha,by omega,?_⟩
  · intro hm
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hm
    have := Finset.mem_range.mp hl
    have heq := (Multiset.eq_replicate.mp (show i.val = pure l 3 from he.symm)).2 j hj
    omega
  rw [ha,Multiset.card_cons] at hc
  obtain ⟨l,hl⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < a.card)
  rw [ha] at hf
  have := hf l (Multiset.mem_cons_of_mem hl)
  exact ⟨l,hl,by omega⟩

abbrev P (i : ℕ) := 1 ≤ i ∧ i ≤ 3

def matrix (x : Mat 3 3) : Subst n := fun i j ↦
  if h : P i ∧ P j.val then x (⟨i-1,by unfold P at h;omega⟩,
    ⟨j.val-1,by unfold P at h;omega⟩) else 0

theorem poly (i) (j : Fin n) : PolyOn id (fun x ↦ matrix x i j) := by
  by_cases h : P i ∧ P j.val
  · simp only [matrix,dif_pos h];exact PolyOn.coord id _
  simp only [matrix,dif_neg h];exact PolyOn.const id _

def idx (hn : 4 ≤ n) (i : Fin 3) : Fin n := ⟨i.val+1,by omega⟩
def compress (hn : 4 ≤ n) (A : Subst n) (c : ℂ) : Mat 3 3 :=
  fun p ↦ c * A (p.1.val+1) (idx hn p.2)

theorem evaluate (hn : 4 ≤ n) (A : Subst n) (c : ℂ) (y : Input → ℂ) (i : Input) :
    pull (matrix (n := n) (compress hn A c)) (w i) (form y) =
      c^3 * pull A (w i) (form y) := by
  obtain ⟨hc,hf⟩ := win_mem.mp i.property
  change (w i).card = 3 at hc
  rw [← hc,← smul_eq_mul,← pull_smul]
  apply pull_window (P := P) (Q := P) hf
  · exact fun a ha ↦ supp y a fun h ↦ ha (win_mem.mp h).2
  intro k hk j hj
  rw [matrix,dif_pos ⟨hk,hj⟩,compress,Pi.smul_apply,smul_eq_mul]
  unfold P at hk hj
  rw [Nat.sub_add_cancel hk.1,show idx hn ⟨j.val-1,by omega⟩ = j from
    Fin.ext (Nat.sub_add_cancel hj.1)]

theorem lower (ha : Admissible H) (hn : 4 ≤ embDim H) (hm : 7 ≤ coeff H 2)
    (he : 3 < lastDegree H) (hq : coeff H 3 = 1) : ModalityAtLeast H 1 := by
  obtain ⟨R,h,hr⟩ := base ha hn hm he hq
  refine polynomial_count (κ := Fin 3 × Fin 3) Set.univ
    (fun x ↦ system H 3 R (form x)) (fun x _ ↦ valid h (allowed hr x)) ?_ ?_
  · rw [Extra.univ_dim,natDim_le_natDim,Fintype.card_prod,Fintype.card_fin]
    change 3*3+1 ≤ Fintype.card ↥(window 3 3)
    rw [Fintype.card_coe,win_card]
    decide
  intro y _ C
  refine ⟨fun a i ↦ pull (matrix (n := embDim H) a) (w i) (form y),
    fun _ ↦ pull_poly poly _ _,?_⟩
  intro x _ B u
  obtain ⟨A,hA⟩ := u.matrix (letters h (allowed hr _) B) (letters h (allowed hr _) C)
  obtain ⟨c,hc⟩ := invariant h (allowed hr x) (allowed hr y) hA
  refine ⟨compress hn (sub A) c,?_⟩
  funext i
  dsimp only
  rw [evaluate,← hc _ (by rw [hq];exact good i)]
  exact mix_at Subtype.val_injective x i
end HilbertModality.Rows.Window
