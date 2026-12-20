import HilbertModality.NarrowClassification
import HilbertModality.PencilFourUpper

/-! A basis adapted to the scalar tail and to the remaining quadratic generator. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {n e : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUFChoose) "φ" => algebraMap ℂ A.carrier

theorem choose (h : Gen A x y z v) (hn : maximal A^(e+1) = ⊥)
    (he : maximal A^e ≠ ⊥) (hl : 3 ≤ e) (h2 : layerRank A 2 = 2) (h3 : layerRank A 3 = 1) :
    ∃ x y z v, Gen A x y z v ∧ maximal A^3 = Ideal.span {x^3} := by
  obtain ⟨x,y,z,v,h,dir,hz,huv⟩ := pivot h hn h2
  by_contra! h0
  have kill {a b c d} (g : Gen A a b c d) : a^3 ∈ maximal A^4 :=
    Classical.byContradiction (fun ho ↦ h0 _ _ _ _ g (Binary.Scalar.principal (d := 2)
      g.left hn h3 ho))
  let J := maximal A^4
  have hp : (x+y)^3 ∈ J := by simpa using kill (h.add 1)
  have hm : (x-y)^3 ∈ J := by simpa [sub_eq_add_neg] using kill (h.add (-1))
  have hy := Binary.Scalar.mixed_cube_mem hp hm (kill h.swap)
  have hh : maximal A^3 ≤ J := by
    rw [dir.powers 2]
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    obtain ⟨a,b,c,d,rfl⟩ := h.write _ hu
    convert J.add_mem (Ideal.mul_mem_left _ a (kill h)) (Ideal.mul_mem_left _ b hy) using 1
    linear_combination c*x*hz + d*x*huv
  have hb := Binary.Scalar.lift_le hn 3 ⊥ (by rw [bot_sup_eq];exact hh)
  exact he (bot_unique ((Ideal.pow_le_pow_right hl).trans hb))

theorem adapt (h : Gen A x y z v) (hp : maximal A^3 = Ideal.span {x^3}) :
    ∃ y z v, Gen A x y z v ∧ x^2*y = 0 ∧ x^2*z = 0 ∧ x^2*v = 0 := by
  obtain ⟨a,ha⟩ := Binary.Scalar.adjust (d := 2) h.left hp h.mid
  obtain ⟨b,hb⟩ := Binary.Scalar.adjust (d := 2) h.left hp h.right
  obtain ⟨c,hc⟩ := Binary.Scalar.adjust (d := 2) h.left hp h.last
  have h' := ((h.swap.add a).swap.flip.swap.add b).swap.flip
  exact ⟨_,_,_,(h'.rev.flip.swap.add c).swap.flip.rev,ha,hb,hc⟩

theorem powers (h : Gen A x y z v) (hp : maximal A^3 = Ideal.span {x^3}) :
    (hy : x^2*y = 0) → (hz : x^2*z = 0) → (hv : x^2*v = 0) →
    (i : ℕ) → (hi : 3 ≤ i) → maximal A^i = Ideal.span {x^i} :=
  fun _ _ _ ↦ Binary.Scalar.principal_powers (d := 2) h.left hp

structure Stem (A : LocalModel) (e : ℕ) (x y z v w : A.carrier) : Prop where
  gen : Gen A x y z v
  cut : maximal A^(e+1) = ⊥
  len : 3 ≤ e
  nz : x^e ≠ 0
  wm : w ∈ maximal A^2
  xw : x*w = 0
  xy : x^2*y = 0
  xz : x^2*z = 0
  xv : x^2*v = 0
  line : ∀ v ∈ maximal A^3, x*v = 0 → ∃ a : ℂ, v = algebraMap ℂ A.carrier a*x^e
  pair : ∀ v ∈ maximal A^2, x*v = 0 →
    ∃ a b : ℂ, v = algebraMap ℂ A.carrier a*w+algebraMap ℂ A.carrier b*x^e

theorem stem (h : Gen A x y z v) (hn : maximal A^(e+1) = ⊥) (he : maximal A^e ≠ ⊥)
    (hl : 3 ≤ e) (h2 : layerRank A 2 = 2) (h3 : layerRank A 3 = 1)
    (ht : finrank ℂ (powerSpace A e) = 1) : ∃ x y z v w, Stem A e x y z v w := by
  obtain ⟨x,y,z,v,h,hp⟩ := choose h hn he hl h2 h3
  obtain ⟨y,z,v,h,hy,hz,htv⟩ := adapt h hp
  obtain ⟨w,hw,hx,hxw,line,pair⟩ := Ternary.Nine.kernel_plane h.left hp hn he hl h2 ht
  exact ⟨x,y,z,v,w,h,hn,hl,hx,hw,hxw,hy,hz,htv,line,pair⟩

theorem Stem.flip (h : Stem A e x y z v w) : Stem A e x z y v w :=
  ⟨h.gen.flip,h.cut,h.len,h.nz,h.wm,h.xw,h.xz,h.xy,h.xv,h.line,h.pair⟩

theorem Stem.rev (h : Stem A e x y z v w) : Stem A e x y v z w :=
  ⟨h.gen.rev,h.cut,h.len,h.nz,h.wm,h.xw,h.xy,h.xv,h.xz,h.line,h.pair⟩

theorem Stem.last (h : Stem A e x y z v w) : ∃ p : ℂ, y*w = φ p*x^e := by
  apply h.line
  · rw [pow_succ' _ 2]
    exact Ideal.mul_mem_mul h.gen.mid h.wm
  linear_combination y*h.xw

theorem Stem.axes (h : Stem A e x y z v w) :
    ∃ y z v w, Stem A e x y z v w ∧ z*w = 0 ∧ v*w = 0 ∧ (y*w = 0 ∨ y*w = x^e) := by
  have aux {y z v} (h : Stem A e x y z v w) {p : ℂ} (hp : p ≠ 0) (he : y*w = φ p*x^e) :
      ∃ y z v w, Stem A e x y z v w ∧ z*w = 0 ∧ v*w = 0 ∧ (y*w = 0 ∨ y*w = x^e) := by
    obtain ⟨q,hq⟩ := h.flip.last
    obtain ⟨u,hu⟩ := h.rev.flip.last
    let r := -u/p
    have hr : φ r*φ p = -φ u := by rw [← map_mul,div_mul_cancel₀ _ hp,map_neg]
    let t := -q/p
    have ht : φ t*φ p = -φ q := by rw [← map_mul,div_mul_cancel₀ _ hp,map_neg]
    have hi : φ (p⁻¹)*φ p = 1 := by rw [← map_mul,inv_mul_cancel₀ hp,map_one]
    have hg := (h.gen.flip.mix (φ t)).flip
    have hg' := (hg.rev.flip.mix (φ r)).flip.rev
    have hw' : (v+φ r*y)*w = 0 := by linear_combination hu + φ r*he + x^e*hr
    have hw : (z+φ t*y)*w = 0 := by linear_combination hq + φ t*he + x^e*ht
    refine ⟨y,z+φ t*y,v+φ r*y,φ (p⁻¹)*w,⟨hg',h.cut,h.len,h.nz,Ideal.mul_mem_left _ _ h.wm,
      by linear_combination φ (p⁻¹)*h.xw,h.xy,by linear_combination h.xz + φ t*h.xy,
      by linear_combination h.xv + φ r*h.xy,h.line,?_⟩,by linear_combination φ (p⁻¹)*hw,
      by linear_combination φ (p⁻¹)*hw',.inr ?_⟩
    · intro v hv hh
      obtain ⟨a,b,ha⟩ := h.pair v hv hh
      refine ⟨a*p,b,?_⟩
      rw [map_mul]
      linear_combination ha - φ a*w*hi
    · linear_combination φ (p⁻¹)*he + x^e*hi
  obtain ⟨p,hp⟩ := h.last
  obtain ⟨q,hq⟩ := h.flip.last
  by_cases hu : p = 0
  · by_cases hv : q = 0
    · obtain ⟨u,he⟩ := h.rev.flip.last
      by_cases hw : u = 0
      · exact ⟨_,_,_,_,h,by simpa [hv] using hq,by simpa [hw] using he,
          .inl (by simpa [hu] using hp)⟩
      exact aux h.rev.flip hw he
    exact aux h.flip hv hq
  exact aux h hu hp

theorem Stem.ann (h : Stem A e x y z v w) : w^2 = 0 :=
  Ternary.Nine.kernel_square h.gen.left h.cut h.wm h.xw h.line

theorem Stem.fix (h : Stem A e x y z v w) :
    ∃ y' a, Stem A e x y' z v w ∧ x*y' = φ a*w ∧ y'*w = y*w := by
  obtain ⟨a,b,ha⟩ := h.pair (x*y)
    (by rw [pow_two];exact Ideal.mul_mem_mul h.gen.left h.gen.mid) (by linear_combination h.xy)
  have hl := h.len
  let r := -φ b*x^(e-2)
  have hr : r*x*x = -φ b*x^e := by
    unfold r
    rw [mul_assoc,mul_assoc,← mul_assoc (x^(e-2)),← pow_succ,← pow_succ,show e-2+1+1 = e by omega]
  have hx : x*(y+r*x) = φ a*w := by linear_combination ha + hr
  exact ⟨y+r*x,a,⟨(h.gen.swap.add r).swap,h.cut,hl,h.nz,h.wm,h.xw,
    by linear_combination x*hx+φ a*h.xw,h.xz,h.xv,h.line,h.pair⟩,
    hx,by linear_combination r*h.xw⟩

theorem Stem.ready (h : Stem A e x y z v w) :
    ∃ y z v w a b c, Stem A e x y z v w ∧ z*w = 0 ∧ v*w = 0 ∧ (y*w = 0 ∨ y*w = x^e) ∧
      x*y = φ a*w ∧ x*z = φ b*w ∧ x*v = φ c*w := by
  obtain ⟨y,z,v,w,h,hz,hv,hy⟩ := h.axes
  obtain ⟨y,a,h,h1,h2⟩ := h.fix
  obtain ⟨z,b,h,h3,h4⟩ := h.flip.fix
  obtain ⟨v,c,h,h5,h6⟩ := h.flip.rev.flip.fix
  exact ⟨_,_,_,_,a,b,c,h.flip.rev,h4.trans hz,h6.trans hv,by rwa [h2],h1,h3,h5⟩
end HilbertModality.Quartet.Tail
