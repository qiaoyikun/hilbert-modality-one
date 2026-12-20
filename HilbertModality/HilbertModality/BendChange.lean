import HilbertModality.RowBend

noncomputable section
namespace HilbertModality.Rows
open TopLayer
variable {H : HF} {R : System} {n d r : ℕ} {ι : Type} [Fintype ι] {w : ι → W} {c : ι → Row}

namespace Bend
variable (h : Bend H R d r w c)
include h

def vector (B : Model H (changed R w c)) (a : W) :=
  ∑ i, c i a • B.val (w i)

def correction (d r : ℕ) (B : Model H (changed R w c)) (a : W) :=
  ((r:ℂ) - d) • vector B a

variable (B : Model H (changed R w c))

theorem high_vector (a : W) : vector B a ∈ powerFromOne B.law (r-1) := by
  have := h.jump
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (B.positive (a := w i) (by rw [h.card];omega))

theorem eval {L} {p} (hl : B.Records L (bend w c p)) (a : W) :
    L (vector B a) = ∑ i, p (w i) * c i a := by
  have := h.jump
  rw [vector,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hl _ (by rw [h.card];omega),h.high _ (by rw [h.card];omega),smul_eq_mul,mul_comm]

theorem socle_vector (a : W) (y) : B.law (vector B a) y = 0 := by
  have ht := h.jump
  suffices B.law (vector B a) = 0 from DFunLike.congr_fun this y
  apply on_words B.gen
  intro b hb
  rw [LinearMap.zero_apply,B.mem.2.1]
  apply B.test
  rintro k hk _ ⟨p,hp,rfl⟩ L hl
  rw [map_zero,vector,map_sum,map_sum]
  have hz : ∑ i, p (b+w i) * c i a = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun (h.annihilate hk hp b hb) a
  rw [← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,B.tab _ _ hb (by rw [h.card];omega),
    hl _ (by rw [Multiset.card_add];omega),h.high _ (by rw [Multiset.card_add,h.card];omega),
    smul_eq_mul,mul_comm]

theorem change : Change B d r (correction d r B) := by
  have hd := h.depth
  have ht := h.jump
  refine ⟨ht,?_,fun a ↦ Submodule.smul_mem _ _ (h.high_vector B a),?_,?_⟩
  · intro a ha
    simp [correction,vector,fun i ↦ h.supp i a ha]
  · intro a y
    rw [correction,map_smul,LinearMap.smul_apply,h.socle_vector B,smul_zero]
  rintro k hk _ ⟨p,hp,rfl⟩ L hl a ha
  rw [correction,map_smul,h.eval B hl,smul_eq_mul]
  have hs := h.hom _ hk _ hp
  by_cases hr : k = r
  · subst k
    by_cases he : a.card = d
    · rw [bend_at,hs _ (by omega),zero_add,he]
    rw [h.high _ he]
    have hz (i) := h.supp i a he
    by_cases he' : a.card = r
    · simp [hz,he']
    simp [hz,hs _ he']
  rw [h.off hs hr]
  have hz (i) := hs (w i) (by rw [h.card];omega)
  by_cases he : a.card = k
  · simp [hz,he]
  simp [hz,hs _ he]

end Bend

theorem pull_add (A : Subst n) (a : W) (u v : Row) :
    pull A a (u+v) = pull A a u + pull A a v := by
  induction a using Multiset.induction_on generalizing u v with
  | empty => rfl
  | cons i a ih =>
    simp only [pull_cons,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_add,← ih]
    rfl

theorem pull_coeff (A : Subst n) (a : W) (t : ℂ) (u : Row) :
    pull A a (t • u) = t * pull A a u := by
  exact (pull_map A u (t • LinearMap.id) a).symm

namespace Bend
variable (h : Bend H R d r w c)
include h

variable {B : Model H (changed R w c)} {κ : Type} [Fintype κ] {v : κ → W} {b : κ → Row}
variable {C : Model H (changed R v b)} {u : Arrow B C} {A : Subst n}
variable (g : Bend H R d r v b)

theorem rel (B : Model H (changed R w c)) {a : W} (ha : a.card = d)
    (hx : ∀ p ∈ R d, p a = 0) : B.val a = vector B a := by
  have hd := h.depth
  apply B.test
  rintro k hk _ ⟨p,hp,rfl⟩ L hl
  rw [hl _ (by omega),bend_at,h.eval B hl]
  by_cases h' : k = d
  · subst k;rw [hx p hp,zero_add]
  rw [h.hom _ hk _ hp _ (by omega),zero_add]

include g in
theorem leading_rel (hu : u.Has A) {a : W} (ha : a.card = d)
    (hx : ∀ p ∈ R d, p a = 0) :
    pull A a C.val = ∑ j, pull A a (b j) • C.val (v j) := by
  have hd := h.depth
  have ht := h.jump
  apply C.test
  rintro k hk _ ⟨p,hp,rfl⟩ L hl
  have hz : L (pull A a C.val) = pull A a (bend v b p) :=
    Model.record_pull hl A (by omega)
  rw [map_sum]
  have he (j) : L (pull A a (b j) • C.val (v j)) = p (v j) * pull A a (b j) := by
    rw [map_smul,hl _ (by rw [g.card];omega),g.high _ (by rw [g.card];omega),
      smul_eq_mul,mul_comm]
  simp_rw [he]
  have hm : pull A a p = 0 := by
    by_cases h' : k = d
    · subst k
      rw [g.off (g.hom _ hk _ hp) ht.ne] at hl
      have ht' := u.leading hu (show 0 < a.card by omega)
      rw [ha] at ht'
      have hz' (a : W) (ha : d < a.card) : L (C.val a) = 0 :=
        (hl _ (by omega)).trans (g.hom _ hk _ hp _ ha.ne')
      rw [← Model.record_pull hl A (by omega : 0 < a.card),← C.component hz' ht',
        h.rel B ha hx]
      apply C.kills hz' (u.mem _)
      rw [B.powers]
      have hm := h.high_vector B a
      rw [B.powers] at hm
      exact less _ (by omega) hm
    exact pull_vanish _ fun _ hb _ ↦ g.hom k hk _ hp _ (by omega)
  rw [hz,← pull_sum]
  change pull A a (p + ∑ i, p (v i) • b i) = _
  rw [pull_add,hm,zero_add]

end Bend
end HilbertModality.Rows
