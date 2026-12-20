import HilbertModality.RowLayers

noncomputable section
namespace HilbertModality.Rows
section
open Lex
variable {H : HF} {R : System} {d k n : ℕ}

theorem in_box {f : Row} (hs : plain (box n k) ⊆ R k)
    (ht : Supported k f) (hb : Bounded n f) : f ∈ hull R k := by
  have hf (a) (ha : a ∉ box n k) : f a = 0 := by
    by_cases he : a.card = k
    · exact hb a (fun h ↦ ha (mem_box.mpr ⟨he,h⟩))
    exact ht a he
  have he : f = ∑ a ∈ box n k, f a • delta a := by
    funext a
    by_cases ha : a ∈ box n k <;> simp [Finset.sum_apply,delta,ha,hf]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (hs (delta_mem ha)))

def points (p : ℕ → Point) (k q : ℕ) : Set Row :=
  Set.range fun i : Fin q ↦ point (p i.val) k

def join (H : HF) (R : System) (d : ℕ) (p : ℕ → Point) (k : ℕ) :=
  if k ≤ d then R k else points p k (coeff H k)

def extend (H : HF) (R : System) (d : ℕ) (p : ℕ → Point) :=
  stop H (join H R d p)

theorem initial {p : ℕ → Point} (hd : d ≤ lastDegree H) (hk : k ≤ d) :
    extend H R d p k = R k := by simp [extend,stop,join,hk,hk.trans hd]

theorem later {p : ℕ → Point} (he : k ≤ lastDegree H) (hk : d < k) :
    extend H R d p k = points p k (coeff H k) := by
  simp [extend,stop,join,he,hk.not_ge]

theorem join_layered (h : Admissible H) (hd : 0 < d) (ho : coeff H (d+1) ≤ d+1)
    (hr : Layered H d R) (p : ℕ → Point)
    (hs : ∀ i, i < coeff H (d+1) → point (p i) d ∈ hull R d)
    (hf : ∀ k q, d < k → q ≤ coeff H (d+1) → Sized k q (points p k q)) :
    Layered H (lastDegree H) (join H R d p) := by
  constructor
  · intro k hk _
    rw [join];split
    · exact hr.size k hk (by assumption)
    exact hf _ _ (by omega) (tail h (by omega) ho (by omega))
  · intro k hk _
    rw [join];split
    · exact hr.homogeneous k hk (by assumption)
    rintro _ ⟨i,rfl⟩
    exact point_support _ _
  intro k hk _ f hh i
  rw [join] at hh
  rw [hull,join]
  split at hh
  · rw [if_pos (by omega)]
    exact hr.step k hk (by assumption) f hh i
  obtain ⟨j,rfl⟩ := hh
  rw [point_shift _ hk]
  apply Submodule.smul_mem
  split
  · have : k = d := by omega
    subst k;exact hs _ j.isLt
  have ht := tail h (by omega) ho (show d+1 ≤ k by omega)
  have hj := down h (k := k) hk (by omega)
  exact Submodule.subset_span ⟨⟨j.val,j.isLt.trans_le hj⟩,rfl⟩

theorem axes_size (hk : 0 < k) (q : ℕ) : Sized k q (points axis k q) := by
  refine ⟨fun j ↦ point (axis j.val) k,rfl,full_pivots (fun i ↦ pure i.val k) (by simp) ?_⟩
  intro i j
  rw [point_axis,delta]
  by_cases hh : i = j
  · simp [hh]
  rw [if_neg (pure_ne hk (fun h ↦ hh (Fin.ext h))),if_neg hh]

theorem axes (h : Admissible H) (hd : 0 < d) (ho : coeff H (d+1) ≤ d+1)
    (hr : Layered H d R)
    (hs : ∀ i, i < coeff H (d+1) → point (axis i) d ∈ hull R d) :
    Valid H (extend H R d axis) :=
  (join_layered h hd ho hr axis hs (fun _ _ hk _ ↦ axes_size (by omega) _)).valid h.wellFormed

theorem lex_insert {T : Set Row} (ha : Admissible H) (hd : 2 ≤ d)
    (hm : monomialCount n (d-1) ≤ coeff H (d-1))
    (hs : Sized d (coeff H d) T)
    (ht : ∀ f ∈ T, Supported d f ∧ Bounded n f) :
    Layered H d (place (lex H) d T) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  apply (lex_layered ha k).insert hs (fun f hf ↦ (ht f hf).1)
  intro f hf i
  exact in_box (lex_cover (k := k) (by omega) hm) ((ht _ hf).1.shifted i)
    ((ht _ hf).2.shifted i)

end

open TopLayer

variable {H : HF} {R S : System} {d k n m : ℕ}
variable {B : Model H R} {C : Model H S} {A : Subst n} {u : Arrow B C}

theorem pull_sum {ι : Type} [Fintype ι] (A : Subst n) (a : W) (f : ι → Row) (c : ι → ℂ) :
    pull A a (∑ i, c i • f i) = ∑ i, c i * pull A a (f i) := by
  induction a using Multiset.induction_on generalizing f with
  | empty => simp [Finset.sum_apply]
  | cons j a ih =>
    rw [pull_cons]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pull_cons,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro l _
    have he := ih (fun i b ↦ f i (l.val ::ₘ b))
    have hh : (fun b ↦ ∑ i, c i * f i (l.val ::ₘ b)) =
        ∑ i, c i • fun b ↦ f i (l.val ::ₘ b) := by
      funext b; simp [Finset.sum_apply]
    rw [hh,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem Arrow.recover (hu : u.Has A) (hs : Valid H S) (hk : 0 < k)
    {f : Row} (hf : f ∈ reads R) (hz : ∀ a : W, k < a.card → f a = 0) :
    ∃ p ∈ hull S k, ∀ a : W, a.card = k → f a = pull A a p := by
  obtain ⟨L,hL⟩ := B.observer hf
  let N := L.comp u.g.symm.toLinearMap
  obtain ⟨g,hg,he⟩ := C.coords.complete N
  have h0 (x) (hx : x ∈ powerFromOne C.law k) : N x = 0 :=
    B.kills (L := L) (fun a ha ↦ (hL _ (by omega)).trans (hz a ha)) (u.inv.mem hx)
  have ht := trim (k := k) hs hg fun a ha ↦ (he a).symm.trans (h0 _ (C.positive ha))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [split_through,Submodule.mem_sup] at ht
  obtain ⟨b,hb,p,hp,rfl⟩ := ht
  refine ⟨p,hp,fun a ha ↦ ?_⟩
  have hm := u.leading hu (show 0 < a.card by omega)
  rw [ha] at hm
  have hl := h0 _ hm
  rw [map_sub,sub_eq_zero,pull_map] at hl
  have hq : N (u.g (B.val a)) = f a := by
    simpa [N] using hL a (by omega)
  rw [← hq,hl]
  apply pull_congr
  intro c hc _
  rw [he,Pi.add_apply,late hs hb c (by omega),zero_add]

theorem Arrow.coefficients {ι : Type} [Fintype ι] {g : ι → Row}
    (hu : u.Has A) (hs : Valid H S) (hk : 0 < k) (hg : S k = Set.range g)
    {f : Row} (hf : f ∈ reads R) (hz : Supported k f) :
    ∃ c : ι → ℂ, ∀ a : W, a.card = k → f a = ∑ i, c i * pull A a (g i) := by
  obtain ⟨p,hp,he⟩ := u.recover hu hs hk hf (fun a ha ↦ hz a (by omega))
  rw [hull,hg,Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c,rfl⟩ := hp
  exact ⟨c,fun a ha ↦ (he a ha).trans (pull_sum _ _ _ _)⟩

theorem restrict_pull (A : Mat n n) (hn : m ≤ n)
    (a : W) (ha : fits m a) (f : Row) (hf : Bounded m f) :
    pull (sub A) a f =
      pull (sub (fun p : Fin m × Fin m ↦ A (Fin.castLE hn p.1,Fin.castLE hn p.2))) a f := by
  induction a using Multiset.induction_on generalizing f with
  | empty => rfl
  | @cons i a ih =>
    have hi := ha _ (Multiset.mem_cons_self _ _)
    have hm : fits m a := fun j h ↦ ha _ (Multiset.mem_cons_of_mem h)
    rw [pull_cons,pull_cons]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
    · intro j hj
      have hle : m ≤ j.val := by
        by_contra! h
        exact hj ⟨⟨j.val,h⟩,rfl⟩
      have he : (fun b ↦ f (j.val ::ₘ b)) = 0 :=
        funext fun b ↦ hf _ fun hb ↦ hle.not_gt (hb _ (Multiset.mem_cons_self _ _))
      rw [he]
      have hz : pull (sub A) a (0 : Row) = 0 := by
        simpa using (pull_map (sub A) (0 : Row) (0 : ℂ →ₗ[ℂ] ℂ) a).symm
      rw [hz,smul_zero]
    intro j
    have hh : Bounded m (fun b ↦ f (j.val ::ₘ b)) := by
      intro b hb
      exact hf _ fun ht ↦ hb fun l hl ↦ ht l (Multiset.mem_cons_of_mem hl)
    simp only [Fin.coe_castLE,sub,dif_pos hi,dif_pos (hi.trans_le hn)]
    exact congrArg (_ • ·) (ih hm _ hh).symm
end HilbertModality.Rows
