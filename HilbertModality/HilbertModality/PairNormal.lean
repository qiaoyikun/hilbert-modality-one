import HilbertModality.WindowLower
import HilbertModality.VaryLower
import HilbertModality.RowAction

/-! The reducible quadric x(y-z). In a word containing x we replace each z
by y. The remaining words are the binary words on y,z. -/
noncomputable section
namespace HilbertModality.Rows.Pair
open Lex TopLayer
variable {k : ℕ} {a : W} {f : Row}

def cut (i : ℕ) := min i 1
def norm (a : W) := if 0 ∈ a then a.map cut else a
def chart (k : ℕ) := window 2 k ∪ (box 2 (k-1)).image (Multiset.cons 0)

theorem count (hk : 0 < k) : (chart k).card = 2*k+1 := by
  have h : Disjoint (window 2 k) ((box 2 (k-1)).image (Multiset.cons 0)) := by
    rw [Finset.disjoint_left]
    intro a ha ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    have hh := (win_mem.mp ha).2 0 (Multiset.mem_cons_self _ _)
    omega
  rw [chart,Finset.card_union_of_disjoint h,win_card,
    Finset.card_image_of_injective _ (fun _ _ he ↦ (Multiset.cons_inj_right _).mp he),
    binary_monomials,box_card,Nat.multichoose_eq]
  change _ + monomialCount 2 (k-1) = _
  rw [binary_monomials]
  omega

theorem small {a : W} (h : fits 2 a) : a.map cut = a :=
  (Multiset.map_congr rfl (g := id) fun i hi ↦ min_eq_left (by
    change i ≤ 1;have := h i hi;omega)).trans (Multiset.map_id _)

theorem info (hk : 0 < k) (h : a ∈ chart k) : a ∈ box 3 k ∧ norm a = a := by
  rcases Finset.mem_union.mp h with hh|hh
  · obtain ⟨hc,hf⟩ := win_mem.mp hh
    exact ⟨mem_box.mpr ⟨hc,fun i hi ↦ by have := hf i hi;omega⟩,
      if_neg fun hi ↦ by have := hf 0 hi;omega⟩
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hc,hf⟩ := mem_box.mp hb
  have hm : fits 2 (0 ::ₘ b) := by simpa [fits] using hf
  exact ⟨mem_box.mpr ⟨by rw [Multiset.card_cons];omega,fun i hi ↦ (hm i hi).trans (by decide)⟩,
    (if_pos (Multiset.mem_cons_self _ _)).trans (small hm)⟩

@[simp] theorem card (a : W) : (norm a).card = a.card := by
  unfold norm;split <;> simp

theorem normalized (hk : 0 < k) (ha : a ∈ box 3 k) : norm a ∈ chart k := by
  obtain ⟨hc,hf⟩ := mem_box.mp ha
  rw [norm,chart,Finset.mem_union]
  split
  · rename_i hm
    obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.card_cons] at hc
    right
    refine Finset.mem_image.mpr ⟨b.map cut,mem_box.mpr ⟨by simp;omega,?_⟩,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
      unfold cut;omega
    rw [Multiset.map_cons];rfl
  rename_i hm
  left
  refine win_mem.mpr ⟨hc,fun i hi ↦ ?_⟩
  have hn : i ≠ 0 := fun he ↦ hm (he ▸ hi)
  have := hf i hi
  omega

theorem norm_cons (i : ℕ) (a : W) : norm (i ::ₘ norm a) = norm (i ::ₘ a) := by
  by_cases ha : 0 ∈ a
  · have h : 0 ∈ a.map cut := Multiset.mem_map.mpr ⟨0,ha,rfl⟩
    have hh : (fun x ↦ cut (cut x)) = cut := funext fun j ↦ by simp [cut]
    simp [norm,ha,h,Multiset.map_map,hh]
  rw [show norm a = a from if_neg ha]

structure Normal (k : ℕ) (f : Row) : Prop where
  supp : Supported k f
  bound : Bounded 3 f
  normed : ∀ a ∈ box 3 k, f a = f (norm a)

theorem Normal.step (hf : Normal (k+1) f) (hk : 0 < k) (i : ℕ) : Normal k (shift i f) := by
  refine ⟨hf.supp.shifted _,hf.bound.shifted _,?_⟩
  intro a ha
  obtain ⟨hc,hb⟩ := mem_box.mp ha
  rw [shift_eval,shift_eval,if_neg (Multiset.card_pos.mp (by omega)),
    if_neg (Multiset.card_pos.mp (by rw [card];omega))]
  by_cases hi : i < 3
  · have ht := (mem_box.mp (info hk (normalized hk ha)).1).2
    have ha' : i ::ₘ a ∈ box 3 (k+1) :=
      mem_box.mpr ⟨by simp [hc],by simpa using And.intro hi hb⟩
    have hn' : i ::ₘ norm a ∈ box 3 (k+1) :=
      mem_box.mpr ⟨by simp [hc],by simpa using And.intro hi ht⟩
    rw [hf.normed _ ha',hf.normed _ hn',norm_cons]
  rw [hf.bound _ (fun h ↦ hi (h i (Multiset.mem_cons_self _ _))),
    hf.bound _ (fun h ↦ hi (h i (Multiset.mem_cons_self _ _)))]

theorem Normal.axis {p : Point} (hp : Active 3 p) (h : p 0 = 0 ∨ p 1 = p 2) (k) :
    Normal k (point p k) := by
  refine ⟨point_support _ _,hp.bound _,fun a ha ↦ ?_⟩
  obtain ⟨hc,hb⟩ := mem_box.mp ha
  rw [point_at _ hc,point_at _ (by rw [card,hc]),norm]
  split
  · rename_i hi
    rcases h with h|h
    · have h' : 0 ∈ a.map cut := Multiset.mem_map.mpr ⟨0,hi,rfl⟩
      exact (not_ne_iff.mp fun he ↦ ev_ne he hi h).trans
        (not_ne_iff.mp fun he ↦ ev_ne he h' h).symm
    rw [ev,ev,Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl (fun i hi ↦ by
      have := hb i hi;interval_cases i
      · rfl
      · rfl
      exact h.symm))
  rfl

abbrev Slot (k : ℕ) := ↥(chart k)
def elem (k : ℕ) (x : Slot k → ℂ) : Row :=
  fun a ↦ if ha : a ∈ box 3 k then x ⟨norm a,by
    have hc := (mem_box.mp ha).1
    by_cases hk : 0 < k
    · exact normalized hk ha
    have he : a = 0 := Multiset.card_eq_zero.mp (by omega)
    subst a
    exact Finset.mem_union.mpr (.inl (win_mem.mpr ⟨by simp;omega,by simp [norm,Inside]⟩))⟩ else 0

theorem elem_normal (hk : 0 < k) (x : Slot k → ℂ) : Normal k (elem k x) := by
  refine ⟨fun a ha ↦ dif_neg fun h ↦ ha (mem_box.mp h).1,
    fun a ha ↦ dif_neg fun h ↦ ha (mem_box.mp h).2,?_⟩
  intro a ha
  obtain ⟨hb,hn⟩ := info hk (normalized hk ha)
  rw [elem,dif_pos ha,elem,dif_pos hb]
  exact congrArg x (Subtype.ext hn.symm)

theorem elem_at (hk : 0 < k) (x : Slot k → ℂ) (i : Slot k) :
    elem k x i.val = x i := by
  obtain ⟨hb,hn⟩ := info hk i.property
  rw [elem,dif_pos hb];exact congrArg x (Subtype.ext hn)

def base (k : ℕ) := Set.range fun i : Slot k ↦ elem k (fun j ↦ if j = i then 1 else 0)
end HilbertModality.Rows.Pair
