import HilbertModality.HigherModalityBounds

/-! A pair spanning the square layer and two transverse generators. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {x y z w : A.carrier} {e : ℕ}
local notation (name := phiQGen) "φ" => algebraMap ℂ A.carrier

structure Gen (A : LocalModel) (x y z w : A.carrier) : Prop where
  left : x ∈ maximal A
  mid : y ∈ maximal A
  right : z ∈ maximal A
  last : w ∈ maximal A
  write : ∀ u ∈ maximal A, ∃ a b c d : A.carrier, a*x + b*y + c*z + d*w = u

theorem generators {L : HF} (ha : HasHilbert A (1::4::L)) :
    ∃ x y z w, Gen A x y z w := by
  obtain ⟨f,_,_,hf⟩ := ha.exists_trunc_projection
  let p : Fin 4 → A.carrier := fun i ↦ f (truncVar (1::4::L) i)
  have he : maximal A = Ideal.span ({p 0,p 1,p 2,p 3} : Set A.carrier) := by
    rw [← hf,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    change Set.range p = _
    ext a
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  refine ⟨p 0,p 1,p 2,p 3,?_,?_,?_,?_,?_⟩
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  · rw [he];exact Ideal.subset_span (by simp)
  intro u hu
  rw [he] at hu
  obtain ⟨a,w,hw,rfl⟩ := Ideal.mem_span_insert.mp hu
  obtain ⟨b,v,hv,rfl⟩ := Ideal.mem_span_insert.mp hw
  obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hv
  exact ⟨a,b,c,d,by ring⟩

theorem Gen.swap (h : Gen A x y z w) : Gen A y x z w := by
  refine ⟨h.mid,h.left,h.right,h.last,?_⟩
  intro v hv
  obtain ⟨a,b,c,d,rfl⟩ := h.write _ hv
  exact ⟨b,a,c,d,by ring⟩

theorem Gen.flip (h : Gen A x y z w) : Gen A x z y w := by
  refine ⟨h.left,h.right,h.mid,h.last,?_⟩
  intro v hv
  obtain ⟨a,b,c,d,rfl⟩ := h.write _ hv
  exact ⟨a,c,b,d,by ring⟩

theorem Gen.rev (h : Gen A x y z w) : Gen A x y w z := by
  refine ⟨h.left,h.mid,h.last,h.right,?_⟩
  intro v hv
  obtain ⟨a,b,c,d,rfl⟩ := h.write _ hv
  exact ⟨a,b,d,c,by ring⟩

theorem Gen.add (h : Gen A x y z w) (t : A.carrier) : Gen A (x+t*y) y z w := by
  refine ⟨(maximal A).add_mem h.left (Ideal.mul_mem_left _ _ h.mid),h.mid,h.right,h.last,?_⟩
  intro v hv
  obtain ⟨a,b,c,d,rfl⟩ := h.write _ hv
  exact ⟨a,b-a*t,c,d,by ring⟩

theorem Gen.scale (h : Gen A x y z w) {t : A.carrier} (ht : IsUnit t) :
    Gen A (t*x) y z w := by
  obtain ⟨u,hu⟩ := ht.exists_right_inv
  refine ⟨Ideal.mul_mem_left _ _ h.left,h.mid,h.right,h.last,?_⟩
  intro v hv
  obtain ⟨a,b,c,d,rfl⟩ := h.write _ hv
  exact ⟨a*u,b,c,d,by linear_combination a*x*hu⟩

theorem Gen.mix (h : Gen A x y z w) (t : A.carrier) : Gen A x (y+t*z) z w :=
  (h.swap.flip.add t).flip.swap

theorem Gen.plus (h : Gen A x y z w) (t : A.carrier) : Gen A x y (z+t*w) w :=
  (h.flip.rev.mix t).rev.flip

theorem Gen.insert (h : Gen A x y z w) {a b c d p : A.carrier}
    (ha : IsUnit a) (he : a*x+b*y+c*z+d*w = p) : Gen A p y z w := by
  subst p
  exact (((((h.scale ha).add b).flip.add c).flip.rev.flip.add d).flip.rev)

theorem Gen.first (h : Gen A x y z w) {p} (hp : p ∈ maximal A)
    (hn : p ∉ maximal A^2) : ∃ y z w, Gen A p y z w := by
  obtain ⟨a,b,c,d,he⟩ := h.write p hp
  by_cases ha : IsUnit a
  · exact ⟨_,_,_,h.insert ha he⟩
  by_cases hb : IsUnit b
  · exact ⟨_,_,_,h.swap.insert (b := a) (c := c) (d := d) hb (by rw [← he];ring)⟩
  by_cases hc : IsUnit c
  · exact ⟨_,_,_,h.flip.swap.insert (b := a) (c := b) (d := d) hc (by rw [← he];ring)⟩
  by_cases hd : IsUnit d
  · exact ⟨_,_,_,h.rev.flip.swap.insert (b := a) (c := b) (d := c) hd (by rw [← he];ring)⟩
  exfalso
  apply hn
  rw [← he,pow_two]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_mul (show a ∈ maximal A from ha) h.left)
    (Ideal.mul_mem_mul (show b ∈ maximal A from hb) h.mid))
    (Ideal.mul_mem_mul (show c ∈ maximal A from hc) h.right))
    (Ideal.mul_mem_mul (show d ∈ maximal A from hd) h.last)

theorem Gen.second (h : Gen A x y z w) {q} (hq : q ∈ maximal A)
    (hn : ∀ u : ℂ, q-φ u*x ∉ maximal A^2) : ∃ z w, Gen A x q z w := by
  obtain ⟨a,b,c,d,he⟩ := h.write q hq
  by_cases hb : IsUnit b
  · exact ⟨_,_,(h.swap.insert (b := a) (c := c) (d := d) hb (by rw [← he];ring)).swap⟩
  by_cases hc : IsUnit c
  · exact ⟨_,_,(h.flip.swap.insert (b := a) (c := b) (d := d) hc (by rw [← he];ring)).swap⟩
  by_cases hd : IsUnit d
  · exact ⟨_,_,(h.rev.flip.swap.insert (b := a) (c := b) (d := c) hd (by rw [← he];ring)).swap⟩
  obtain ⟨u,hu⟩ := A.sub_scalar_mem a
  exfalso
  apply hn u
  rw [← he,pow_two]
  convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_mul hu h.left)
    (Ideal.mul_mem_mul (show b ∈ maximal A from hb) h.mid))
    (Ideal.mul_mem_mul (show c ∈ maximal A from hc) h.right))
    (Ideal.mul_mem_mul (show d ∈ maximal A from hd) h.last) using 1
  ring

theorem bySquares (J : Ideal A.carrier) (h : ∀ x ∈ maximal A, x^2 ∈ J) :
    maximal A^2 ≤ J := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  obtain ⟨u,hu⟩ := (Binary.unit_two A).exists_right_inv
  convert Ideal.mul_mem_left _ u (J.sub_mem (J.sub_mem
    (h _ ((maximal A).add_mem hx hy)) (h _ hx)) (h _ hy)) using 1
  linear_combination -x*y*hu

theorem point (hr : layerRank A 2 = 2) :
    ∃ x ∈ maximal A, ∃ y ∈ maximal A, x^2 ∉ maximal A^3 ∧
      ∀ a : ℂ, x*y-φ a*x^2 ∉ maximal A^3 := by
  by_contra! ho
  obtain ⟨x,hx,h2⟩ : ∃ x ∈ maximal A, x^2 ∉ maximal A^3 := by
    by_contra! hall
    exact Ternary.not_line hr (Submodule.zero_mem _) ((bySquares _ hall).trans le_sup_right)
  apply Ternary.not_line hr (Ideal.pow_mem_pow hx 2)
  let J := Ideal.span {x^2} ⊔ maximal A^3
  have incl : maximal A^3 ≤ J := le_sup_right
  have hxx : x^2 ∈ J := (show Ideal.span {x^2} ≤ J from le_sup_left)
    (Ideal.subset_span (Set.mem_singleton _))
  have prod {p} (hp : p ∈ maximal A) : x*p ∈ J := by
    obtain ⟨a,ha⟩ := ho x hx p hp h2
    simpa using J.add_mem (incl ha) (Ideal.mul_mem_left _ (φ a) hxx)
  apply bySquares
  intro y hy
  obtain ⟨u,hu⟩ := ho x hx y hy h2
  let v := y-φ u*x
  have hv := (maximal A).sub_mem hy (Ideal.mul_mem_left _ (φ u) hx)
  have he : x*v ∈ maximal A^3 := by convert hu using 1;unfold v;ring
  have hh : (x+v)^2 ∈ J := by
    by_cases hk : (x+v)^2 ∈ maximal A^3
    · exact incl hk
    obtain ⟨a,ha⟩ := ho _ ((maximal A).add_mem hx hv) x hx hk
    have ht : IsUnit (φ a) := by
      by_contra hz
      have hm : φ a*(x+v)^2 ∈ maximal A^3 := by
        rw [pow_succ' _ 2]
        exact Ideal.mul_mem_mul (show φ a ∈ maximal A from hz)
          (Ideal.pow_mem_pow ((maximal A).add_mem hx hv) _)
      apply h2
      convert Submodule.sub_mem _ (Submodule.add_mem _ ha hm) he using 1
      ring
    obtain ⟨s,hs⟩ := ht.exists_right_inv
    convert Ideal.mul_mem_left _ s (J.sub_mem (prod ((maximal A).add_mem hx hv))
      (incl ha)) using 1
    linear_combination -(x+v)^2*hs
  convert J.sub_mem (J.sub_mem hh (Ideal.mul_mem_left _ ((1-φ u)^2) hxx))
    (Ideal.mul_mem_left _ (2*(1-φ u)) (prod hy)) using 1
  unfold v
  ring

theorem pivot (h : Gen A x y z w) (hn : maximal A^(e+1) = ⊥)
    (hr : layerRank A 2 = 2) :
    ∃ x y z w, Gen A x y z w ∧ Binary.Direction A x ∧ x*z = 0 ∧ x*w = 0 := by
  obtain ⟨p,hp,q,hq,hnp,hi⟩ := point hr
  obtain ⟨_,_,_,g⟩ := h.first hp (by
    intro hu
    apply hnp
    rw [pow_two,pow_succ _ 2]
    exact Ideal.mul_mem_mul hu hp)
  obtain ⟨r,s,g⟩ := g.second hq (by
    intro u hu
    apply hi u
    rw [pow_succ' _ 2]
    convert Ideal.mul_mem_mul hp hu using 1
    ring)
  have prod : p*q ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul hp hq
  have span {u} (hu : u ∈ maximal A^2) :=
    Middle.plane hr (Ideal.pow_mem_pow hp 2) prod hnp hi hu
  have dir : Binary.Direction A p := by
    refine le_antisymm (Binary.Scalar.lift_le hn 2 _ ?_) ?_
    · intro v hv
      obtain ⟨a,b,he⟩ := span hv
      refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_mul.mpr
        ⟨φ a*q+φ b*p,Submodule.add_mem _ (Ideal.mul_mem_left _ _ hq)
          (Ideal.mul_mem_left _ _ hp),rfl⟩,_,he,by ring⟩
    · rw [pow_two]
      exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)) le_rfl
  have kill {v t} (g : Gen A p q v t) : ∃ v, Gen A p q v t ∧ p*v = 0 := by
    obtain ⟨a,b,he⟩ := span (show p*v ∈ maximal A^2 by
      rw [pow_two];exact Ideal.mul_mem_mul hp g.right)
    rw [dir.step 1] at he
    obtain ⟨l,hl,he⟩ := Ideal.mem_span_singleton_mul.mp he
    have hw : l ∈ maximal A^2 := hl
    obtain ⟨u,_,eq⟩ := Ideal.mem_span_singleton_mul.mp ((show maximal A^2 = _ from dir).le hw)
    refine ⟨_,((g.flip.mix (-φ a)).swap.add (-(φ b+u))).swap.flip,?_⟩
    rw [← eq] at he
    linear_combination -he
  obtain ⟨_,g,h1⟩ := kill g
  obtain ⟨_,g,h2⟩ := kill g.rev
  exact ⟨_,_,_,_,g.rev,dir,h1,h2⟩
end HilbertModality.Quartet
