import HilbertModality.FrameRigid

noncomputable section
namespace HilbertModality.Rows.Frame
open TopLayer Lex
variable {H : HF} {R : System} {k n b i j s : ℕ}

def sample (k : ℕ) : W := 0 ::ₘ 1 ::ₘ pure 0 (k-2)

theorem sample_card (hk : 2 ≤ k) : (sample k).card = k := by simp [sample];omega

theorem sample_mixed (hn : 2 ≤ n) (k) : Mixed n (sample k) :=
  pair (by omega) (by omega) (by decide) (mem_box.mp (axis_box _ (by omega))).2

theorem oneActive (n) : Active n (one n) := last n ▸ active n n

def row (n b k s i : ℕ) : Row :=
  point (axis i) k + (if i+1 = b then (s:ℂ) else 0) • point (one n) k

theorem row_sample (hn : 2 ≤ n) (hk : 2 ≤ k) (b s i) :
    row n b k s i (sample k) = if i+1 = b then (s:ℂ) else 0 := by
  rw [row,Pi.add_apply,Pi.smul_apply,point_at _ (sample_card hk),point_at _ (sample_card hk),
    ev_one (sample_mixed hn _).1,(sample_mixed hn _).2,smul_eq_mul,mul_one,zero_add]

theorem row_diff (hn : 2 ≤ n) (hk : 2 ≤ k) (b s i) (hj : j < n) :
    row n b k s i (pure j k) - row n b k s i (sample k) = if i = j then 1 else 0 := by
  rw [row_sample hn hk,row,Pi.add_apply,Pi.smul_apply,point_at _ (pure_card _ _),
    point_at _ (pure_card _ _),ev_one (mem_box.mp (axis_box _ hj)).2,smul_eq_mul,mul_one,
    add_sub_cancel_right,ev_pure]
  by_cases he : i = j
  · simp [he,axis]
  simp [axis,he,Ne.symm he,show k ≠ 0 by omega]

theorem row_hom (n b k s i) : Supported k (row n b k s i) :=
  (point_support _ _).add ((point_support _ _).smul _)

theorem row_bd (b k s) (hi : i < n) : Bounded n (row n b k s i) := by
  intro a ha
  rw [row,Pi.add_apply,Pi.smul_apply,(axis_active hi).bound _ _ ha,
    (oneActive _).bound _ _ ha,smul_zero,add_zero]

theorem row_full (hn : 2 ≤ n) (hk : 2 ≤ k) (hb : b ≤ n) (s) :
    Full k (fun i : Fin b ↦ row n b k s i.val) := by
  apply full_of_coeff
  intro c hc j
  have hj := j.isLt.trans_le hb
  have he := congrArg₂ (· - ·) (hc (pure j.val k) (by simp)) (hc (sample k) (sample_card hk))
  dsimp only at he
  rw [← Finset.sum_sub_distrib,sub_zero] at he
  simp only [← mul_sub,row_diff hn hk _ _ _ hj,Fin.val_inj] at he
  simpa using he

def replace (R : System) (n k b s : ℕ) :=
  place R (k+1) (Set.range fun i : Fin b ↦ row n b (k+1) s i.val)

def drop (H : HF) (R : System) (n k b s : ℕ) := extend H (replace R n k b s) (k+1) axis

section
variable (h : Setup H R n k b)
include h

theorem index (hi : i < n) : point (axis i) k ∈ hull R k := by
  rw [hull,h.top]
  exact Submodule.subset_span ⟨⟨i,by omega⟩,by dsimp only;rw [ax hi]⟩

theorem finalPoint : point (one n) k ∈ hull R k := by
  rw [hull,h.top]
  exact Submodule.subset_span ⟨⟨n,by omega⟩,by dsimp only;rw [last]⟩

theorem atMost : k+1 ≤ lastDegree H := by
  by_contra! he
  have hp := h.pos
  have hq := h.count
  rw [beyond he] at hq
  omega

theorem before (s l) (hl : l ≤ k) : drop H R n k b s l = R l := by
  rw [drop,initial (atMost h) (by omega),replace,place,if_neg (by omega)]

theorem exactRows (s) : drop H R n k b s (k+1) =
    Set.range fun i : Fin b ↦ row n b (k+1) s i.val := by
  rw [drop,initial (atMost h) le_rfl,replace,place,if_pos rfl]

theorem graded (hd : coeff H (k+2) < b) (s) :
    Layered H (lastDegree H) (join H (replace R n k b s) (k+1) axis) := by
  have hb := h.small;have hk := h.deg
  change coeff H (k+1+1) < b at hd
  apply join_layered h.adm (by omega) (by omega) _ _ _ (fun _ _ hx _ ↦ axes_size (by omega) _)
  · apply h.base.insert
    · rw [h.count]
      exact ⟨_,rfl,row_full h.dim (by omega) h.size s⟩
    · rintro _ ⟨i,rfl⟩;exact row_hom _ _ _ _ _
    rintro _ ⟨i,rfl⟩ j
    dsimp only
    rw [row,map_add,map_smul,point_shift _ (by omega),point_shift _ (by omega)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (index h (i.isLt.trans_le h.size)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (finalPoint h)))
  intro i hi
  rw [hull,replace,place,if_pos rfl]
  refine Submodule.subset_span ⟨⟨i,by omega⟩,?_⟩
  simp [row,show i+1 ≠ b by omega]

end

variable (h : Setup H R n k b)
include h

theorem relation {v : Row} (hv : v ∈ hull (drop H R n k b s) (k+1)) :
    v (sample (k+1)) = s * (v (pure (b-1) (k+1)) - v (sample (k+1))) := by
  rw [hull,exactRows h] at hv
  induction hv using Submodule.span_induction with
  | mem v hm =>
    obtain ⟨i,rfl⟩ := hm
    dsimp only
    have := h.pos;have := h.size;have := h.deg
    rw [row_diff h.dim (by omega) _ _ _ (by omega),row_sample h.dim (by omega)]
    split_ifs <;> first | ring1 | omega
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    linear_combination hx + hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * hx

theorem shallow (hd : coeff H (k+2) < b) : ModalityAtLeast H 1 := by
  have := h.deg;have := h.pos;have := h.size
  have hv (s) : Valid H (drop H R n k b s) := (graded h hd s).valid h.adm.wellFormed
  refine mark h (drop H R n k b) hv (before h)
    (fun s B ↦ (graded h hd s).letters ((before h _ _ (by omega)).trans h.low) B) ?_
  intro s t B C u A hu c hc ha
  let f := row n b (k+1) t (b-1)
  have hm : f ∈ drop H R n k b t (k+1) := by rw [exactRows h];exact ⟨⟨b-1,by omega⟩,rfl⟩
  obtain ⟨v,hv',he⟩ := u.transport hu (hv s) (by omega : 0 < k+1)
    (read (by omega) hm) ((hv t).support _ (by omega) _ hm)
  have hrel := relation h hv'
  have hh (a : W) (hl : a.card = k+1) (hf : fits n a) : v a = c ^ (k+1) * f a := by
    rw [← he _ hl,scalar_pull le_rfl ha hf (row_bd _ _ _ (by omega)),hl]
  have hj : b-1 < n := by omega
  rw [hh _ (sample_card (by omega)) (sample_mixed h.dim _).1,
    hh _ (by simp) (mem_box.mp (axis_box _ hj)).2,← mul_sub] at hrel
  unfold f at hrel
  rw [row_diff h.dim (by omega) _ _ _ hj,row_sample h.dim (by omega),if_pos rfl,
    if_pos (by omega),mul_one,mul_comm (s:ℂ)] at hrel
  exact_mod_cast (mul_left_cancel₀ (pow_ne_zero _ hc) hrel).symm
end HilbertModality.Rows.Frame
