import HilbertModality.QuarticRows

/-! Block restrictions forced by the cubic terms of the leading system and a nonzero correction. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {n : ℕ} {b t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

section
variable {A : Subst n} {i : ℕ} {y : Row}

theorem only_z (hn : 3 ≤ n) (hc : Motion.Closed A 2) (hi : 2 ≤ i)
    (hy : Bounded 3 y) (a) :
    pull A (i ::ₘ a) y = A i ⟨2,hn⟩ * pull A a (fun b ↦ y (2 ::ₘ b)) := by
  rw [pull_cons,Finset.sum_eq_single_of_mem (⟨2,hn⟩ : Fin n) (Finset.mem_univ _)]
  · rfl
  intro j _ hj
  by_cases hh : j.val < 2
  · rw [hc i hi j hh,zero_smul]
  have h' : j.val ≠ 2 := fun e ↦ hj (Fin.ext e)
  rw [pull_vanish A (f := fun x ↦ y (j.val ::ₘ x)) (fun b _ _ ↦ hy _
    (fun hf ↦ by have := hf _ (Multiset.mem_cons_self _ _);omega)),smul_zero]

theorem z_cube (hn : 3 ≤ n) (hc : Motion.Closed A 2) (hi : 2 ≤ i) (hy : Bounded 3 y) :
    pull A (i ::ₘ i ::ₘ {i}) y = A i ⟨2,hn⟩ ^ 3 * y (2 ::ₘ 2 ::ₘ {2}) := by
  have hz := Motion.boundCons hy 2
  rw [show ({i} : W) = i ::ₘ 0 from rfl,only_z hn hc hi hy,
    only_z hn hc hi hz,only_z hn hc hi (Motion.boundCons hz 2),pull_zero]
  change _ = _ * y (2 ::ₘ 2 ::ₘ 2 ::ₘ 0)
  ring

end

variable {w : Fin t → W} {f' : Fin 5 → Row} {g' : Fin t → Row} {A : Subst (embDim H)}
variable {B : Model H (sys H w f g)} {C : Model H (sys H w f' g')} {u : Arrow B C}
variable (h : Shape H) (hw : Pack H w) (hs : Slots H f g) (ht : Slots H f' g')
variable (hu : u.Has A)
include h hw hs ht hu

theorem closed : Motion.Closed A 2 := by
  intro i hi j hj
  exact (bend h hw hs).axis_zero (bend h hw ht) hu (by decide : 0 < 3)
    (zero h hi) (axis_in h hj)

theorem full_closed (hn : ∃ j, f' j (pure 2 3) ≠ 0) : Motion.Closed A 3 := by
  intro i hi j hj
  have hc := closed h hw hs ht hu
  by_cases hj' : j.val < 2
  · exact hc _ (by omega) j hj'
  obtain rfl : j = (⟨2,h.n⟩ : Fin (embDim H)) := Fin.ext (by change j.val = 2;omega)
  obtain ⟨k,hk⟩ := hn
  have hz : ∃ a : Bin, edit f' g' (.inl a) (pure 2 3) ≠ 0 := by
    by_contra! hm
    apply hk
    rw [← read_binary hw.fail f' g' _ k]
    apply Finset.sum_eq_zero
    rintro (a|l) _
    · rw [hm,zero_mul]
    have hh : BinRow k (word w (.inr l)) = 0 := (Line.active 0 k).bound 4 _ (hw.fail l)
    rw [hh,mul_zero]
  obtain ⟨a,ha⟩ := hz
  have hp : delta a.val ∈ data H 4 := by
    rw [data,initial (len h) le_rfl]
    exact lex_cover (H := H) (n := 2) (by decide : 0 < 4) h.quart (delta_mem a.property)
  have h0 (l) : edit f g l (pure i 3) = 0 :=
    (in_cell hs.left hs.right l).bound _ (fun hf ↦ not_lt.mpr hi
      (hf i (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩)))
  have he := (bend h hw hs).compare_box (bend h hw ht) hu hp
    (box_mem (delta_mem a.property)).2 (i := i) (a := i ::ₘ {i}) (by simp)
    (zero h (by omega)) (hc _ (by omega)) ⟨i,by simp,hc _ (by omega)⟩
  have h1 (l) : edit f g l (i ::ₘ i ::ₘ {i}) = 0 := h0 l
  have h2 (l) : delta a.val (w l) = 0 := (box_mem (delta_mem a.property)).2 _ (hw.fail l)
  simp only [h1,zero_mul,Finset.sum_const_zero,Fintype.sum_sum_type,word,Sum.elim_inl,
    Sum.elim_inr,h2,mul_zero,add_zero] at he
  have h3 (z : Bin) : delta a.val z.val = if z = a then 1 else 0 := by
    simp [delta,Subtype.val_inj]
  simp only [h3,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at he
  rw [z_cube h.n hc (by omega) (in_cell ht.left ht.right _).bound] at he
  exact not_ne_iff.mp fun hg ↦ mul_ne_zero (pow_ne_zero _ hg) ha he
end HilbertModality.Rows.QuarticTail
