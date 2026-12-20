import HilbertModality.TerminalRays
import HilbertModality.ConicParameters

/-! Binary point evaluations and their tangent equations at the ends of arbitrary tails. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand
open Module Fibers TopLayer Infinitesimal
variable {H : HF} {r k d : ℕ} {R : System} {f g : Row} {i j : ℕ} {D : ℂ →+ ℂ}
variable {F : ℕ → Row} {b : ℕ} {A : Change} {x : ℕ → ℂ}

def dot (s : ℂ) : Point := fun i ↦ if i < 2 then s^i else 0

theorem active (s) : Active 2 (dot s) := fun _ h ↦ if_neg h.not_gt

theorem binary (s : ℂ) (k j : ℕ) : ev (dot s) (binaryWord k j) = s^j := by
  simp only [binaryWord,ev_add,Multiset.replicate_zero,← show ∀ n i,
    pure i n = Multiset.replicate n i from fun _ _ ↦ rfl,ev_pure]
  simp [dot]

theorem hom (s : ℂ) (k : ℕ) (hk : 0 < k) :
    shift 1 (point (dot s) k) = s • shift 0 (point (dot s) k) := by
  rcases k with _|_|k
  · omega
  · rw [(point_support _ _).first,(point_support _ _).first,smul_zero]
  simp [point_shift _ (Nat.succ_pos k),dot]

theorem smul (A : Change) (c : ℂ) (w : W) (f : Row) :
    insertions A w (c • f) = c * insertions A w f := by
  induction w using Multiset.induction_on generalizing f with
  | empty => simp [empty]
  | cons i w ih =>
    have he : part w (c • f) = c • part w f := by
      funext b
      by_cases hb : b = 0 <;> simp [part,hb]
    rw [cons,cons,he,map_smul,map_smul,ih,smul_eq_mul,mul_add]

theorem strip (s : ℂ) (d k j : ℕ) (hj : j ≤ k) :
    part (binaryWord k j) (point (dot s) d) =
      s^j • part (pure 0 k) (point (dot s) d) := by
  funext b
  by_cases hb : b = 0
  · simp [part,hb]
  simp only [part,if_neg hb,point,atDeg,Multiset.card_add,binary_card hj,pure_card,
    ev_add,binary,ev_pure,Pi.smul_apply,smul_eq_mul]
  simp [dot]

def slope (A : Change) (D : ℂ →+ ℂ) (s : ℂ) (d k : ℕ) :=
  (if k+1 = d then D s else 0) -
    (A 1 (part (pure 0 k) (point (dot s) d)) - s*A 0 (part (pure 0 k) (point (dot s) d)))

theorem recurrence (A : Change) (hD : Leibniz D) (s : ℂ) (hd : 0 < d) (hj : j ≤ k) :
    rate A D (point (dot s) d) (binaryWord (k+1) (j+1)) -
      s*rate A D (point (dot s) d) (binaryWord (k+1) j) = slope A D s d k * s^j := by
  have he : binaryWord (k+1) (j+1) = 1 ::ₘ binaryWord k j := by
    simp [binaryWord,Multiset.replicate_succ]
  have hf : binaryWord (k+1) j = 0 ::ₘ binaryWord k j := by
    simp [binaryWord,show k+1-j = k-j+1 by omega,Multiset.replicate_succ]
  rw [rate,rate,he,hf,cons,cons,hom _ d hd,smul,strip _ d k j hj,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,slope]
  simp only [point,atDeg,Multiset.card_cons,binary_card hj,ev_cons,binary]
  by_cases ht : k+1 = d
  · simp only [if_pos ht,dot,show 0 < 2 by decide,show 1 < 2 by decide,if_true,
      pow_zero,pow_one,one_mul,hD s (s^j)]
    ring
  simp only [if_neg ht,map_zero]
  ring

def normal (A : Change) (D : ℂ →+ ℂ) (s : ℂ) :=
  D s - ((lin A 1 0+s*lin A 1 1)-s*(lin A 0 0+s*lin A 0 1))

theorem lead (A : Change) (D : ℂ →+ ℂ) (s : ℂ) (k : ℕ) :
    slope A D s (k+1) k = normal A D s := by
  have h := active s |>.mono (by decide : 2 ≤ 3)
  have ht (i) : A i (part (pure 0 k) (point (dot s) (k+1))) = lin A i 0 + s*lin A i 1 := by
    rw [simple A (point_support _ _) (h.bound _) _ _ (by simp)]
    simp only [point,atDeg,Multiset.card_add,pure_card,Multiset.card_singleton,ev_add,ev_pure,
      if_true]
    simp [dot,ev]
    ring
  rw [slope,normal,if_pos rfl,ht,ht]

theorem coefficient (A : Change) (hD : Leibniz D) (s : ℂ) (k : ℕ) :
    rate A D (point (dot s) (k+1)) (binaryWord (k+1) 0) =
      -((k+1:ℂ)*(lin A 0 0 + s*lin A 0 1)) := by
  have h := active s |>.mono (by decide : 2 ≤ 3)
  rw [show binaryWord (k+1) 0 = mon (k+1) 0 0 by simp [mon,binaryWord,pure],
    top (i:=k+1) (j:=0) (k:=0) A D (point_support _ _) (h.bound _) rfl]
  simp only [orbit,point,atDeg,mon_card,mon,ev_add,ev_pure,Multiset.card_add,pure_card]
  simp [dot,hD.one]
  ring_nf
  simp

def Away (r : ℕ) (b : ℕ) (F : ℕ → Row) :=
  ∀ i, i < b → ∀ k, r < k → ∀ j, j ≤ k → F i (binaryWord k j) = 0

theorem atWord (s : ℂ) (d : ℕ) (hj : j ≤ k) :
    point (dot s) d (binaryWord k j) = if k = d then s^j else 0 := by
  simp [point,atDeg,binary_card hj,binary]

theorem axis_zero (s : ℂ) (hk : r < k) {w : W} (hw : w.card ≤ r ∨ 2 ∈ w) :
    point (dot s) k w = 0 := by
  rcases hw with he|he
  · exact point_support _ _ _ (by omega)
  exact (active _).bound _ _ fun h ↦ (Nat.lt_irrefl 2) (h _ he)

theorem split (h : Branch H R r b (dot ∘ x) F) (hf : Away r b F)
    (hg : g ∈ reads (rays H R r (dot ∘ x) F)) :
    ∃ c : ℕ → Vec b, ∃ u ∈ through R r,
      (∀ k, r < k → ∀ j, j ≤ k → g (binaryWord k j) = ∑ i, c k i * x i.val ^ j) ∧
      ∀ w : W, w.card ≤ r ∨ 2 ∈ w →
        g w = u w + ∑ i : Fin b, c (height H i.val) i * F i.val w := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hg
    rw [rays] at hk
    split at hk
    · rename_i he
      refine ⟨0,g,incl (Nat.succ_pos _) he (Submodule.subset_span hk),?_,by simp⟩
      intro l hl j hj
      simp [h.base.support _ (Nat.succ_pos _) he _ hk _ (by rw [binary_card hj];omega)]
    obtain ⟨i,rfl⟩ := hk
    have he := i.isLt.trans_le (h.bound (by omega : r < k+1))
    let l : Fin b := ⟨i,he⟩
    refine ⟨fun d j ↦ if d = k+1 ∧ j = l then 1 else 0,0,Submodule.zero_mem _,?_,?_⟩
    · intro m hm t ht
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
      · simp only [tip,Function.comp_apply,Pi.add_apply,atWord _ _ ht,and_true,l]
        split_ifs <;> simp [hf i he m hm t ht]
      intro j _ hn
      simp [hn]
    intro w hw
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · simp only [tip,Function.comp_apply,Pi.add_apply,axis_zero _ (show r < k+1 by omega) hw,
        Pi.zero_apply,zero_add,l,and_true]
      simp only [show height H i.val = k+1 ↔ k+1 = height H i.val from eq_comm]
      split <;> simp
    intro j _ hn; simp [hn]
  | zero => exact ⟨0,0,Submodule.zero_mem _,by simp,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨c,u,hu,hc,he⟩ := hx
    obtain ⟨d,v,hv,hd,hf'⟩ := hy
    refine ⟨c+d,u+v,Submodule.add_mem _ hu hv,?_,?_⟩
    · intro k hk j hj
      simp [hc k hk j hj,hd k hk j hj,add_mul,Finset.sum_add_distrib]
    intro w hw
    simp [he w hw,hf' w hw,add_mul,Finset.sum_add_distrib]
    ring
  | smul z _ _ hx =>
    obtain ⟨c,u,hu,hc,he⟩ := hx
    refine ⟨z • c,z • u,Submodule.smul_mem _ _ hu,?_,?_⟩
    · intro k hk j hj
      simp [hc k hk j hj,mul_assoc,Finset.mul_sum]
    intro w hw
    simp [he w hw,mul_add,mul_assoc,Finset.mul_sum]

theorem identify (hD : Leibniz D) (hx : Function.Injective (fun i : Fin b ↦ x i.val))
    (hk : b ≤ k+1) (hd : 0 < d) (i : Fin b) (c : Vec b)
    (he : ∀ t, t ≤ k+1 → rate A D (point (dot (x i)) d) (binaryWord (k+1) t) =
      ∑ j, c j*x j.val^t) :
    (∀ j, j ≠ i → c j = 0) ∧
    (k+1 = d → normal A D (x i) = 0 ∧
      c i = -((d:ℂ)*(lin A 0 0+x i * lin A 0 1))) := by
  let v := fun j : Fin b ↦ c j * (x j - x i) - if i = j then slope A D (x i) d k else 0
  have hv (j) : v j = 0 := by
    apply Curve.separate_powers hx (s := Finset.univ) (k := k) (by simpa) v _ j (Finset.mem_univ j)
    intro t ht
    have hu := recurrence A hD (x i) hd ht
    rw [he (t+1) (by omega),he t (by omega),Finset.mul_sum,← Finset.sum_sub_distrib] at hu
    simp only [v,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    rw [sub_eq_zero,← hu]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ];ring
  have hz (j) (hj : j ≠ i) : c j = 0 := by
    have h : c j * (x j - x i) = 0 := by simpa [v,Ne.symm hj] using hv j
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hx.ne hj))
  refine ⟨hz,?_⟩
  rintro rfl
  refine ⟨by simpa [v,lead] using hv i,?_⟩
  have ht := he 0 (Nat.zero_le _)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ by rw [hz j hj,zero_mul]),coefficient A hD] at ht
  simpa using ht.symm

theorem full (hx : Function.Injective (fun i : Fin b ↦ x i.val))
    (hf : Away r b F) (hk : r < k) (hm : coeff H k ≤ b) (hb : b ≤ k+1) :
    Full k (fun i : Fin (coeff H k) ↦ tip H (dot ∘ x) F k i.val) := by
  refine full_of_coeff ?_
  intro c h i
  have hu : Function.Injective (fun i : Fin (coeff H k) ↦ x i.val) :=
    hx.comp (Fin.castLE_injective hm)
  apply Curve.separate_powers hu (s := Finset.univ) (k := k) (by simp;omega)
    c _ i (Finset.mem_univ _)
  intro t ht
  rw [← h (binaryWord k t) (binary_card ht)]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [tip,Function.comp_apply,Pi.add_apply,atWord _ _ ht,if_true]
  split <;> simp [hf j (j.isLt.trans_le hm) _ hk _ ht]

def weight (H : HF) (A : Change) (x : ℕ → ℂ) (i : ℕ) :=
  -((height H i:ℂ)*(lin A 0 0+x i*lin A 0 1))

theorem end_test (h : Branch H R r b (dot ∘ x) F) (hf : Away r b F)
    (hx : Function.Injective (fun i : Fin b ↦ x i.val))
    (hD : Leibniz D) (hA : Moves (rays H R r (dot ∘ x) F) A D)
    (hi : i < b)
    (hs : ∀ k, r < k → ∀ t, t ≤ k → rate A D (F i) (binaryWord k t) = 0) :
    normal A D (x i) = 0 ∧ ∃ u ∈ through R r, ∀ w : W, 0 < w.card →
      w.card ≤ r ∨ 2 ∈ w →
        rate A D (point (dot (x i)) (height H i) + F i) w =
          u w + weight H A x i * F i w := by
  obtain ⟨g,hg,hg'⟩ := hA _ (h.terminal hi)
  obtain ⟨c,u,hu,hc,he⟩ := split h hf hg
  let l : Fin b := ⟨i,hi⟩
  have hd := h.level hi
  have key (k) (hk : r < k) :
      (∀ j, j ≠ l → c k j = 0) ∧ (k = height H i → normal A D (x i) = 0 ∧
        c k l = weight H A x i) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    apply identify hD hx (h.small.trans hk) (by omega)
    intro t ht
    have := hg' (binaryWord (k+1) t) (by rw [binary_card ht];omega)
    rwa [rate_add,hs _ hk _ ht,add_zero,hc _ hk _ ht] at this
  obtain ⟨hn,hl⟩ := (key _ hd).2 rfl
  refine ⟨hn,u,hu,?_⟩
  intro w hw hwr
  change rate A D (point ((dot ∘ x) i) _ + F i) w = _
  rw [hg' _ hw,he _ hwr,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · change _ + c (height H i) l * _ = _
    rw [hl]
  intro j _ hj
  rw [(key _ (h.level j.isLt)).1 j hj,zero_mul]

theorem short (A : Change) (D : ℂ →+ ℂ) (hs : ∀ w : W, r < w.card → f w = 0)
    (hk : r < k) (ht : j ≤ k) : rate A D f (binaryWord k j) = 0 := by
  have he : r < (binaryWord k j).card := by rwa [binary_card ht]
  rw [rate,hs _ he,map_zero,vanish _ (fun b hb ↦ hs _ (by omega)),sub_zero]
end HilbertModality.Rows.Tangent.Strand
