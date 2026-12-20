import HilbertModality.TwoWeights
import HilbertModality.BinaryPowers

/-! A direction generating the square ideal, when its first layer has rank two. -/
noncomputable section
namespace HilbertModality.Ternary
open Module Middle
variable {A : LocalModel} {x y z : A.carrier} {e : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

theorem not_line (hr : layerRank A 2 = 2) {u : A.carrier} (hu : u ∈ maximal A^2) :
    ¬ maximal A^2 ≤ Ideal.span {u} ⊔ maximal A^3 := by
  intro hl
  let U := powerSpace A 2
  let K := (powerSpace A 3).comap U.subtype
  let p : U := ⟨u,hu⟩
  have he : finrank ℂ (U ⧸ K) ≤ 1 := by
    apply finrank_le_one_iff.mpr
    refine ⟨K.mkQ p,?_⟩
    intro w
    obtain ⟨v,rfl⟩ := K.mkQ_surjective w
    obtain ⟨a,ha,b,hb,hh⟩ := Submodule.mem_sup.mp (hl v.property)
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨c,hc⟩ := A.sub_scalar_mem t
    refine ⟨c,?_⟩
    rw [← map_smul,eq_comm]
    apply (Submodule.Quotient.eq K).mpr
    change v.val - c • u ∈ maximal A^3
    rw [Algebra.smul_def,← hh,show u*t+b-φ c*u = u*(t-φ c)+b by ring]
    exact Submodule.add_mem _ (Ideal.mul_mem_mul hu hc) hb
  rw [show finrank ℂ (U ⧸ K) = 2 from hr] at he
  omega

theorem squares_le (h : Gen A x y z) (J : Ideal A.carrier)
    (hs : ∀ p q r, Gen A p q r → p^2 ∈ J) : maximal A^2 ≤ J := by
  have mix {p q r} (hg : Gen A p q r) : p*q ∈ J := by
    have hm := hs _ _ _ (hg.add 1)
    rw [one_mul] at hm
    obtain ⟨u,hu⟩ := (Binary.unit_two A).exists_right_inv
    convert Ideal.mul_mem_left _ u (J.sub_mem (J.sub_mem hm (hs _ _ _ hg))
      (hs _ _ _ hg.swap)) using 1
    linear_combination -p*q*hu
  have mul {p q r} (hg : Gen A p q r) {v} (hv : v ∈ maximal A) : p*v ∈ J := by
    obtain ⟨a,b,c,rfl⟩ := hg.write _ hv
    rw [show p*(a*p+b*q+c*r) = a*p^2+b*(p*q)+c*(p*r) by ring]
    exact J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ (hs _ _ _ hg))
      (Ideal.mul_mem_left _ _ (mix hg))) (Ideal.mul_mem_left _ _ (mix hg.flip))
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro u hu v hv
  obtain ⟨a,b,c,rfl⟩ := h.write _ hu
  rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  exact J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ (mul h hv))
    (Ideal.mul_mem_left _ _ (mul h.swap hv))) (Ideal.mul_mem_left _ _ (mul h.flip.swap hv))

set_option maxHeartbeats 900000 in
theorem direction (h : Gen A x y z) (hn : maximal A^(e+1) = ⊥)
    (hr : layerRank A 2 = 2) :
    ∃ x y z, Gen A x y z ∧ Binary.Direction A x ∧ x*z = 0 := by
  have hex : ∃ x y z, Gen A x y z ∧ x^2 ∉ maximal A^3 := by
    by_contra! ho
    exact not_line hr (Submodule.zero_mem _) ((squares_le h _ ho).trans le_sup_right)
  obtain ⟨x,y,z,hg,hx⟩ := hex
  have aux : ∃ x y z, Gen A x y z ∧ x^2 ∉ maximal A^3 ∧
      ∀ a : ℂ, x*y-φ a*x^2 ∉ maximal A^3 := by
    by_contra! h0
    obtain ⟨a,ha⟩ := h0 _ _ _ hg hx
    obtain ⟨b,hb⟩ := h0 _ _ _ hg.flip hx
    let J := Ideal.span {x^2} ⊔ maximal A^3
    have incl : maximal A^3 ≤ J := le_sup_right
    have hxx : x^2 ∈ J := (show Ideal.span {x^2} ≤ J from le_sup_left)
      (Ideal.subset_span (Set.mem_singleton _))
    have hxy : x*y ∈ J := by
      simpa using J.add_mem (incl ha) (Ideal.mul_mem_left _ (φ a) hxx)
    have hxz : x*z ∈ J := by
      simpa using J.add_mem (incl hb) (Ideal.mul_mem_left _ (φ b) hxx)
    have prod {p} (hp : p ∈ maximal A) : x*p ∈ J := by
      obtain ⟨i,j,k,rfl⟩ := hg.write _ hp
      rw [show x*(i*x+j*y+k*z) = i*x^2+j*(x*y)+k*(x*z) by ring]
      exact J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ hxx) (Ideal.mul_mem_left _ _ hxy))
        (Ideal.mul_mem_left _ _ hxz)
    have line {p q r} (hp : Gen A p q r) (hs : p^2 ∉ maximal A^3) :
        ∃ t : A.carrier, p*x-t*p^2 ∈ maximal A^3 := by
      obtain ⟨i,j,k,hij⟩ := hp.write _ hg.left
      obtain ⟨u,hu⟩ := h0 _ _ _ hp hs
      obtain ⟨v,hv⟩ := h0 _ _ _ hp.flip hs
      refine ⟨i+j*φ u+k*φ v,?_⟩
      convert Submodule.add_mem _ (Ideal.mul_mem_left _ j hu)
        (Ideal.mul_mem_left _ k hv) using 1
      linear_combination -p*hij
    apply not_line hr (Ideal.pow_mem_pow hg.left 2)
    have test {p q} (h : Gen A x p q) : p^2 ∈ J := by
      obtain ⟨u,hu⟩ := h0 _ _ _ h hx
      let v := p+ -φ u*x
      have hv : Gen A x v q := (h.swap.add (-φ u)).swap
      have he : x*v ∈ maximal A^3 := by convert hu using 1;unfold v;ring
      have hh : (x+v)^2 ∈ J := by
        by_cases hk : (x+v)^2 ∈ maximal A^3
        · exact incl hk
        have ht : Gen A (x+v) v q := by simpa using hv.add 1
        obtain ⟨t,ht⟩ := line ht hk
        have hu : IsUnit t := by
          by_contra hz
          have hm : t*(x+v)^2 ∈ maximal A^3 := by
            rw [pow_succ' _ 2]
            exact Ideal.mul_mem_mul (show t ∈ maximal A from hz)
              (Ideal.pow_mem_pow (show x+v ∈ maximal A from
                Submodule.add_mem _ h.left hv.mid) _)
          apply hx
          convert Submodule.sub_mem _ (Submodule.add_mem _ ht hm) he using 1
          ring
        obtain ⟨s,hs⟩ := hu.exists_right_inv
        convert Ideal.mul_mem_left _ s (J.sub_mem (prod (Submodule.add_mem _ h.left hv.mid))
          (incl ht)) using 1
        linear_combination -(x+v)^2*hs
      convert J.sub_mem (J.sub_mem hh (Ideal.mul_mem_left _ ((1-φ u)^2) hxx))
        (Ideal.mul_mem_left _ (2*(1-φ u)) (prod h.mid)) using 1
      unfold v
      ring
    have sq {p q r} (ht : Gen A p q r) : p^2 ∈ J := by
      obtain ⟨i,j,k,hi⟩ := hg.write _ ht.left
      have ht' : Gen A x (y+z) z := by simpa using hg.mix 1
      rw [← hi]
      convert J.add_mem (J.add_mem (J.add_mem (J.add_mem (J.add_mem
        (Ideal.mul_mem_left _ (i^2) hxx) (Ideal.mul_mem_left _ (2*i*j) hxy))
        (Ideal.mul_mem_left _ (2*i*k) hxz)) (Ideal.mul_mem_left _ (j^2-j*k) (test hg)))
        (Ideal.mul_mem_left _ (k^2-j*k) (test hg.flip)))
        (Ideal.mul_mem_left _ (j*k) (test ht')) using 1
      ring
    exact squares_le hg J (fun _ _ _ ↦ sq)
  obtain ⟨p,q,r,g,hnp,hi⟩ := aux
  have prod : p*q ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul g.left g.mid
  have span {u} (hu : u ∈ maximal A^2) := plane hr (Ideal.pow_mem_pow g.left 2) prod hnp hi hu
  have dir : Binary.Direction A p := by
    refine le_antisymm (Binary.Scalar.lift_le hn 2 _ ?_) ?_
    · intro v hv
      obtain ⟨a,b,he⟩ := span hv
      refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton_mul.mpr
        ⟨φ a*q+φ b*p,Submodule.add_mem _ (Ideal.mul_mem_left _ _ g.mid)
          (Ideal.mul_mem_left _ _ g.left),rfl⟩,_,he,by ring⟩
    · rw [pow_two]
      exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr g.left)) le_rfl
  obtain ⟨a,b,he⟩ := span (show p*r ∈ maximal A^2 by
    rw [pow_two];exact Ideal.mul_mem_mul g.left g.right)
  rw [dir.step 1] at he
  obtain ⟨v,hv,he⟩ := Ideal.mem_span_singleton_mul.mp he
  have hw : v ∈ maximal A^2 := hv
  obtain ⟨u,hu,eq⟩ := Ideal.mem_span_singleton_mul.mp ((show maximal A^2 = _ from dir).le hw)
  refine ⟨p,q,_,((g.flip.mix (-φ a)).swap.add (-(φ b+u))).swap.flip,dir,?_⟩
  rw [← eq] at he
  linear_combination -he

end HilbertModality.Ternary
