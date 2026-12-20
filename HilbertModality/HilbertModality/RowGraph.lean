import HilbertModality.RowWeight
import HilbertModality.RowSparse

/-! Adding a lower-order row to each last coordinate leaves the Hilbert function
unchanged whenever all of its contractions were already present. -/
noncomputable section
namespace HilbertModality.Rows
section
open Module

variable {H : HF} {R : System} {d k n : ℕ}

theorem Full.congr {ι : Type} {f g : ι → Row} (h : Full k f)
    (he : ∀ i (a : W), a.card = k → g i a = f i a) : Full k g := by
  have hx : ((fun a j ↦ g j a) '' {a : W | a.card = k}) =
      ((fun a j ↦ f j a) '' {a : W | a.card = k}) :=
    Set.image_congr (fun a ha ↦ funext fun i ↦ he i a ha)
  unfold Full
  rwa [hx]

def patch (e : ℕ) (R : System) {ι : Type} (f g : ι → Row) :=
  place R e (Set.range fun i ↦ f i + g i)

theorem patch_valid {ι : Type} [Fintype ι] {f g : ι → Row}
    (h : Layered H (lastDegree H) R) (hw : wellFormed H)
    (hd : 2 ≤ d) (he : d < lastDegree H)
    (hf : R (lastDegree H) = Set.range f)
    (hc : Fintype.card ι = coeff H (lastDegree H)) (hfull : Full (lastDegree H) f)
    (hg : ∀ i, Supported d (g i))
    (hs : ∀ i j, shift j (g i) ∈ hull R (d-1)) :
    Valid H (stop H (patch (lastDegree H) R f g)) := by
  let e := lastDegree H
  let S := stop H (patch e R f g)
  have hlow (k) (hk : k < e) : S k = R k := by
    simp [S,stop,patch,place,hk.le,hk.ne,show k ≤ lastDegree H from hk.le]
  have htop : S e = Set.range fun i ↦ f i + g i := by simp [S,stop,e,patch,place]
  have hmem (i) : f i ∈ R e := hf.symm ▸ Set.mem_range_self i
  have hread (j) (hj : 0 < j) (hk : j < e) : hull R j ≤ reads S := by
    rw [hull,← hlow _ hk];exact hull_read hj
  change d < e at he
  have hp : 0 < e := by omega
  change Valid H S
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro k hk hk'
    change k ≤ e at hk'
    rcases hk'.eq_or_lt with rfl|hh
    · rw [show S e = _ from htop]
      exact sized _ hc (hfull.congr (fun i a ha ↦ by
        simp [hg i a (show a.card ≠ d by omega)]))
    rw [hlow _ hh]
    exact h.size k hk hh.le
  · intro k _ hk
    exact if_neg hk.not_ge
  · intro k hk u hu a ha
    change u ∈ S k at hu
    rcases lt_trichotomy k e with hh|rfl|hh
    · rw [hlow _ hh] at hu
      exact h.homogeneous _ hk hh.le _ hu a ha.ne'
    · rw [htop] at hu
      obtain ⟨i,rfl⟩ := hu
      change (f i + g i) a = 0
      rw [Pi.add_apply,h.homogeneous _ hp le_rfl _ (hmem _) _ ha.ne',hg _ a (by omega),zero_add]
    simp [S,stop,show ¬ k ≤ lastDegree H from hh.not_ge] at hu
  intro k hk u hu j
  change u ∈ S k at hu
  rcases lt_trichotomy k e with hh|rfl|hh
  · rw [hlow _ hh] at hu
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hl : l = 0
    · subst l;rw [(h.homogeneous _ hk hh.le _ hu).first];simp
    exact hread l (by omega) (by omega) (h.step _ (by omega) hh.le _ hu j)
  · rw [htop] at hu
    obtain ⟨i,rfl⟩ := hu
    rw [map_add]
    apply Submodule.add_mem
    · apply hread (e-1) (by omega) (by omega)
      have hm : f i ∈ R (e-1+1) := by rw [Nat.sub_add_cancel hp];exact hmem i
      exact h.step _ (by omega) (by rw [Nat.sub_add_cancel hp]) _ hm j
    exact hread (d-1) (by omega) (by omega) (hs i j)
  simp [S,stop,show ¬ k ≤ lastDegree H from hh.not_ge] at hu

end

variable {H : HF} {R S : System} {k n : ℕ} {B : Model H R} {C : Model H S}
variable {A : Subst n} {u : Arrow B C}

theorem Model.detect (h : Valid H S) {x : Space H} (hx : x ≠ 0)
    (hp : x ∈ powerFromOne C.law (lastDegree H-1)) :
    ∃ f ∈ S (lastDegree H), ∃ L, C.Records L f ∧ L x ≠ 0 := by
  by_contra! hn
  apply hx
  apply C.test
  intro k hk f hf L hL
  rw [map_zero]
  rcases lt_trichotomy k (lastDegree H) with he|rfl|he
  · exact C.kills (fun a ha ↦ (hL _ (by omega)).trans (h.support _ hk _ hf _ (by omega))) hp
  · exact hn f hf L hL
  rw [h.cut k hk he] at hf
  contradiction

theorem Model.record_pull {L} {f : Row} (hl : C.Records L f) (A : Subst n)
    {a : W} (ha : 0 < a.card) : L (pull A a C.val) = pull A a f := by
  rw [pull_map]
  exact pull_congr _ _ fun _ he _ ↦ hl _ (by omega)

theorem Arrow.high (hu : u.Has A) {a : W} (ha : a.card = lastDegree H)
    (hp : 0 < a.card) : u.g (B.val a) = pull A a C.val := by
  have hm := u.leading hu hp
  rwa [ha,C.mem.2.2.2.1,Submodule.mem_bot,sub_eq_zero] at hm

theorem pull_vanish {E : Type} [AddCommGroup E] [Module ℂ E] (A : Subst n)
    {f : W → E} {a : W} (h : ∀ b : W, b.card = a.card → fits n b → f b = 0) :
    pull A a f = 0 := by
  have hh : pull A a (fun _ ↦ (0 : E)) = 0 := by
    clear h
    induction a using Multiset.induction_on with
    | empty => rfl
    | cons i a ih => simp [pull_cons,ih]
  exact (pull_congr _ _ h).trans hh

theorem ev_ne {p : Point} {a : W} (h : ev p a ≠ 0) {i} (hi : i ∈ a) : p i ≠ 0 := by
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [ev_cons] at h
  exact left_ne_zero_of_mul h

theorem pull_one (C : Model H S) (A : Subst n) (i : ℕ) :
    pull A {i} C.val = C.lin (A i) := by
  change pull A (i ::ₘ 0) C.val = _
  rw [pull_cons]
  rfl

theorem invisible_point {p : Point} {f : Row} {L} {j d : ℕ}
    (hl : C.Records L f) (he : ∀ b : W, d < b.card → f b = point p k b)
    (A : Subst n) {a : W} (ha : 0 < a.card) (hd : d ≤ j + a.card)
    (hz : ev (act A p) a = 0) : Invisible C L (pull A a C.val) j := by
  apply invisible
  intro b hb
  rw [C.mem.2.1,← LinearMap.comp_apply,pull_map]
  by_cases ht : a.card + b.card = k
  · have h : pull A a (fun c ↦ (L.comp (C.law (C.val b))) (C.val c)) =
        (ev p b • LinearMap.id (R := ℂ) (M := ℂ)) (pull A a (ev p)) := by
      rw [pull_map]
      apply pull_congr
      intro c hc _
      rw [LinearMap.comp_apply,C.tab _ _ (by omega) (by omega),hl _ (by simp;omega),
        he _ (by rw [Multiset.card_add];omega),point_at _ (by rw [Multiset.card_add];omega),
        ev_add]
      rfl
    rw [h,pull_ev,hz,map_zero]
  apply pull_vanish
  intro c hc _
  rw [LinearMap.comp_apply,C.tab _ _ (by omega) (by omega),hl _ (by simp;omega),
    he _ (by rw [Multiset.card_add];omega),point_support _ _ _ (by rw [Multiset.card_add];omega)]
end HilbertModality.Rows
