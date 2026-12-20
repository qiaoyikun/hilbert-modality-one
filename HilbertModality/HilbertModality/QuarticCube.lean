import HilbertModality.QuarticGrowthBounds

/-! Reading the correction of a cube when the test quartic contains just one transverse factor. -/
noncomputable section
namespace HilbertModality.Rows.QuarticTail
open Module Fibers TopLayer Lex LineFlag
variable {H : HF} {n : ℕ} {t : ℕ} {f : Fin 5 → Row} {g : Fin t → Row}

section
variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C}
variable {A : Subst n} {i : ℕ} {L : Space H →ₗ[ℂ] ℂ} {y : Row}
variable (hn : 3 ≤ n) (hu : u.Has A) (hc : Motion.Closed A 2) (hi : 2 ≤ i)
include hn hu hc hi

theorem peel (hl : C.Records L y) (hy : Bounded 3 y) {a : W}
    (ha : 0 < a.card) (he : ∀ b : W, a.card+2 < b.card → y b = 0)
    (hz : ∀ b : W, 1 < b.card → pull A a (fun x ↦ y (b+x)) = 0) :
    L (u.g (B.val (i ::ₘ a))) = A i ⟨2,hn⟩ * L (C.law (C.val {2}) (u.g (B.val a))) := by
  let Z := u.g (B.val a)
  let M := L.comp (C.law Z)
  let q := fun b ↦ L (C.law Z (C.val b))
  have hM : C.Records M q := fun _ _ ↦ rfl
  have hq := Motion.times_bounded hl hy Z
  have ht (b : W) (hb : 1 < b.card) : M (C.val b) = 0 := by
    let N := L.comp (C.law (C.val b))
    have hN : C.Records N (fun x ↦ y (b+x)) := by
      intro x hx
      rw [LinearMap.comp_apply,C.tab _ _ (by omega) hx,hl _ (by simp;omega)]
    rw [show M (C.val b) = N (u.g (B.val a)) by exact congrArg L (C.mem.2.1 _ _)]
    rw [C.component (L := N) (t := a.card) (fun x hx ↦ by
        rw [hN x (by omega)];exact he _ (by simp;omega)) (u.leading hu ha),
      Model.record_pull hN A ha,hz b hb]
  rw [← Multiset.singleton_add,← B.tab _ _ (by simp) ha,u.mult,
    C.mem.2.1 _ (u.g (B.val a)),C.mem.2.1 (C.val {2})]
  change M (u.g (B.val {i})) = _ * q {2}
  rw [C.component ht (hu i),← pull_one C A i,Model.record_pull hM A (by simp)]
  exact (only_z hn hc hi hq 0).trans (by rw [pull_zero];rfl)

end

section
variable {R S : System} {B : Model H R} {C : Model H S} {u : Arrow B C}
variable {A : Subst n} {i : ℕ} {L : Space H →ₗ[ℂ] ℂ} {y : Row}
variable (hn : 3 ≤ n) (hu : u.Has A) (hc : Motion.Closed A 2) (hi : 2 ≤ i)
include hn hu hc hi

omit hn hu hc hi in
theorem bound_plus (hy : Bounded 3 y) (b) : Bounded 3 (fun a ↦ y (b+a)) :=
  fun _ h ↦ hy _ fun hf ↦ h fun _ hx ↦ hf _ (Multiset.mem_add.mpr (.inr hx))

theorem cube (hl : C.Records L y) (hy : Bounded 3 y)
    (he : ∀ b : W, 4 < b.card → y b = 0)
    (hz : ∀ b : W, 1 < b.card → y (2 ::ₘ 2 ::ₘ b) = 0) :
    L (u.g (B.val (pure i 3))) = A i ⟨2,hn⟩ ^ 3 * y (pure 2 3) := by
  have hl' := Motion.next hl 2
  have hy' := Motion.boundCons hy 2
  have hl'' := Motion.next hl' 2
  have hy'' := Motion.boundCons hy' 2
  have he' : ∀ b : W, 3 < b.card → y (2 ::ₘ b) = 0 :=
    fun b hb ↦ he _ (by simp;omega)
  have h1 := peel hn hu hc hi hl hy (a := i ::ₘ {i}) (by simp) (by simpa using he)
    (fun b hb ↦ by
      have hv := bound_plus hy b
      rw [only_z hn hc hi hv,show ({i} : W) = i ::ₘ 0 from rfl,
        only_z hn hc hi (Motion.boundCons hv 2),pull_zero]
      simp [add_comm b,hz _ hb])
  have h2 := peel hn hu hc hi hl' hy' (a := {i}) (by simp) (by simpa using he')
    (fun b hb ↦ by
      rw [show ({i} : W) = i ::ₘ 0 from rfl,only_z hn hc hi (bound_plus hy' b),pull_zero]
      simp [add_comm b,hz _ hb])
  have h3 : (L.comp (C.law (C.val {2}))).comp (C.law (C.val {2})) (u.g (B.val {i})) =
      A i ⟨2,hn⟩ * y (pure 2 3) := by
    rw [C.component (L := (L.comp (C.law (C.val {2}))).comp (C.law (C.val {2})))
      (t := 1) (fun b hb ↦ (hl'' b (by omega)).trans (hz b hb)) (hu i),
      ← pull_one C A i,Model.record_pull hl'' A (by simp)]
    exact (only_z hn hc hi hy'' 0).trans (by rw [pull_zero];rfl)
  simp only [LinearMap.comp_apply] at h2 h3
  change L (u.g (B.val (i ::ₘ i ::ₘ {i}))) = _
  rw [h1,h2,h3];ring

end

variable {w : Fin t → W} {f' : Fin 5 → Row} {g' : Fin t → Row} {A : Subst (embDim H)}
variable {B : Model H (sys H w f g)} {C : Model H (sys H w f' g')} {u : Arrow B C}
variable (h : Shape H) (hw : Pack H w) (hs : Slots H f g) (ht : Slots H f' g')
variable (hu : u.Has A)
include h hw hs ht hu

theorem cube_relation {i} (hi : 2 ≤ i) (k : Fin t) :
    ∑ l, edit f g l (pure i 3) * pull A (word w l) (delta (w k)) =
      A i ⟨2,h.n⟩ ^ 3 * g' k (pure 2 3) := by
  have hz := bend h hw ht
  have ha := mixed h hw k
  let v := delta (w k)
  obtain ⟨L,hl⟩ := Bend.reader (by decide : 0 < 4) ha C
  have he (b : W) (hb : 4 < b.card) : Rows.bend (word w) (edit f' g') (delta (w k)) b = 0 := by
    rw [hz.high _ (by omega),hz.hom _ (by decide) _ ha _ hb.ne']
  have hm : Bounded 3 (Rows.bend (word w) (edit f' g') (delta (w k))) := by
    intro b hb
    simp [bend_at,in_four h ha _ hb,fun j ↦ (in_cell ht.left ht.right j).bound b hb]
  have hd (b : W) (hb : 1 < b.card) :
      Rows.bend (word w) (edit f' g') (delta (w k)) (2 ::ₘ 2 ::ₘ b) = 0 := by
    rw [hz.high _ (by simp;omega)]
    obtain ⟨a,hh,hk⟩ := hw.leading k
    rw [hk,delta,if_neg]
    intro ha
    have ht : 2 ∈ a := (Multiset.cons_inj_right _).mp ha ▸ Multiset.mem_cons_self _ _
    exact lt_irrefl 2 ((mem_box.mp hh).2 _ ht)
  have hx := cube h.n hu (closed h hw hs ht hu) hi hl hm he hd
  have hy (l) : L (u.g (B.val (word w l))) = pull A (word w l) v := by
    have hh := (mem_box.mp (hw.boxes l)).1
    have hh' : 0 < (word w l).card := by omega
    rw [C.component (L := L) (t := (word w l).card)
      (fun b hb ↦ (hl _ (by omega)).trans (he _ (by omega))) (u.leading hu hh'),
      Model.record_pull hl _ hh']
    exact pull_congr _ _ fun _ ht _ ↦ hz.high _ (by omega)
  have hv : Rows.bend (word w) (edit f' g') (delta (w k)) (pure 2 3) = g' k (pure 2 3) := by
    rw [bend_at,hz.hom _ (by decide) _ ha _ (by simp),zero_add,
      ← read_mixed hw.fail hw.inj f' g' _ k]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [(bend h hw hs).rel B (pure_card i 3) (zero h hi),hv] at hx
  simpa only [Bend.vector,map_sum,map_smul,smul_eq_mul,hy] using hx
end HilbertModality.Rows.QuarticTail
