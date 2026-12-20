import HilbertModality.FourScalarWeights

/-! The active extra generator forces all but one transverse direction to be passive. -/
noncomputable section
namespace HilbertModality.Quartet.Tail
open Module Middle Infinitesimal
variable {A : LocalModel} {x y z v w : A.carrier} {e : ℕ}
local notation (name := phiUFActive) "φ" => algebraMap ℂ A.carrier

variable {a c : ℂ}

theorem Stem.active {b : ℂ} (h : Stem A e x y z v w)
    (hd : finrank ℂ A.carrier = e+1+4) (hy : y*w = x^e) (hz : z*w = 0) (hv : v*w = 0)
    (h1 : x*y = φ a*w) (h2 : x*z = φ b*w) (h3 : x*v = φ c*w) : OneDirection A := by
  have hl := h.len
  have hp := Ideal.pow_le_pow_right (by omega : 2 ≤ e-1) (Ideal.pow_mem_pow h.gen.left (e-1))
  obtain ⟨q,d,hq⟩ := h.pair _ (Submodule.sub_mem _ (Ideal.pow_mem_pow h.gen.mid 2)
    (Ideal.mul_mem_left _ (φ a) hp)) (by
      rw [mul_sub,mul_left_comm x (φ a),← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]
      linear_combination y*h1 + φ a*hy)
  have kill {u} {t : ℂ} (hu : u*w = 0) (ht : x*u = φ t*w) : x*u = 0 := by
    have hh : φ t*x^e = 0 := by linear_combination u*h1 - y*ht + φ a*hu - φ t*hy
    by_cases hn : t = 0
    · simpa [hn] using ht
    exact (h.nz (((isUnit_iff_ne_zero.mpr hn).map φ).mul_right_eq_zero.mp hh)).elim
  have xz := kill hz h2
  have xv := kill hv h3
  have top {u} (hu : u ∈ maximal A) : x^e*u = 0 :=
    Ternary.Ten.top_zero h.cut (Ideal.pow_mem_pow h.gen.left _) hu
  have pair {u t} (hu : u ∈ maximal A) (ht : t ∈ maximal A) (hx : x*u = 0)
      (he : y*(u*t) = 0) : ∃ j : ℂ, u*t = φ j*x^e := by
    obtain ⟨l,j,hj⟩ := h.pair _ (by rw [sq];exact Ideal.mul_mem_mul hu ht)
      (by rw [← mul_assoc,hx,zero_mul])
    have hh : φ l*x^e = 0 := by
      linear_combination he - y*hj - φ l*hy - φ j*top h.gen.mid
    by_cases hn : l = 0
    · exact ⟨j,by simpa [hn] using hj⟩
    exact (h.nz (((isUnit_iff_ne_zero.mpr hn).map φ).mul_right_eq_zero.mp hh)).elim
  have side {u} (hu : u ∈ maximal A) (hx : x*u = 0) (hw : u*w = 0) :
      ∃ j : ℂ, u*y = φ j*x^e := by
    apply pair hu h.gen.mid hx
    have hs := Narrow.Drop.pow_shift hx (by omega : 1 ≤ e-1)
    linear_combination u*hq + φ a*hs + φ q*hw + φ d*top hu
  obtain ⟨i,hi⟩ := side h.gen.right xz hz
  obtain ⟨j,hj⟩ := side h.gen.last xv hv
  obtain ⟨l,hl⟩ := pair h.gen.right h.gen.right xz
    (by linear_combination z*hi + φ i*top h.gen.right)
  obtain ⟨m,hm⟩ := pair h.gen.right h.gen.last xz
    (by linear_combination v*hi + φ i*top h.gen.last)
  obtain ⟨r,hr⟩ := pair h.gen.last h.gen.last xv
    (by linear_combination v*hj + φ j*top h.gen.last)
  refine Small.finish (e := e) (p := 1) (a := a) (c := q) (l := l) (m := m) (r := r)
    ⟨x,y,z,v,w,d,i,j,⟨h.gen,hd,h.cut,h.len,h.xw⟩,.inl rfl,h.ann,h1,xz,xv,by simpa,
      hz,hv,by rw [one_mul];linear_combination hq,by rw [mul_comm,hi],
      by rw [mul_comm,hj],by rw [sq,hl],hm,by rw [sq,hr]⟩

end HilbertModality.Quartet.Tail
