import HilbertModality.NetPerfect

/-! Reduce a net with a scalar tail to its cubic data or a radical direction. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z : A.carrier} {e s : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGCube) "φ" => algebraMap ℂ A.carrier

theorem triple_le (h : Gen A x y z) (J : Ideal A.carrier) (hx : x^3 ∈ J)
    (hy : x^2*y ∈ J) (hz : x^2*z ∈ J) (ha : y^3 ∈ J) (hb : y^2*z ∈ J)
    (hc : y*z^2 ∈ J) (hd : z^3 ∈ J) (hu : x*y^2 ∈ J)
    (hv : x*y*z ∈ J) (hw : x*z^2 ∈ J) : maximal A^3 ≤ J := by
  have aux {p} (hp : p*x ∈ J) (hq : p*y ∈ J) (hr : p*z ∈ J) (u) (hu : u ∈ maximal A) :
      p*u ∈ J := by
    obtain ⟨a,b,c,rfl⟩ := h.write _ hu
    rw [show p*(a*x+b*y+c*z) = a*(p*x)+b*(p*y)+c*(p*z) by ring]
    exact J.add_mem (J.add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hq))
      (Ideal.mul_mem_left _ _ hr)
  rw [pow_succ _ 2,pow_two]
  apply Ideal.mul_le.mpr
  intro u hm t ht
  refine Submodule.mul_induction_on (C := fun a ↦ a*t ∈ J) hm ?_
    (fun a b ha hb ↦ by dsimp only;rw [add_mul];exact J.add_mem ha hb)
  intro a ha' b hb'
  rw [show a*b*t = t*b*a by ring]
  have xx : x*t*x ∈ J := by
    rw [mul_right_comm,← sq];apply aux _ hy hz _ ht;simpa [← pow_succ] using hx
  have xy : x*t*y ∈ J := by
    rw [mul_right_comm]
    apply aux _ _ hv _ ht
    · convert hy using 1;ring
    convert hu using 1;ring
  have xz : x*t*z ∈ J := by
    rw [mul_right_comm]
    apply aux _ _ _ _ ht
    · convert hz using 1;ring
    · convert hv using 1;ring
    convert hw using 1;ring
  have yy : y*t*y ∈ J := by
    rw [mul_right_comm,← sq];apply aux _ _ hb _ ht
    · rwa [mul_comm]
    rwa [← pow_succ]
  have yz : y*t*z ∈ J := by
    rw [mul_right_comm]
    apply aux _ _ _ _ ht
    · convert hv using 1;ring
    · convert hb using 1;ring
    convert hc using 1;ring
  have zz : z*t*z ∈ J := by
    rw [mul_right_comm,← sq];apply aux _ _ _ _ ht
    · rwa [mul_comm]
    · rwa [mul_comm]
    rwa [← pow_succ]
  apply aux _ _ _ a ha' <;> rw [mul_right_comm,mul_comm t]
  · exact aux xx xy xz b hb'
  · exact aux (by rwa [show y*t*x = x*t*y by ring]) yy yz b hb'
  exact aux (by rwa [show z*t*x = x*t*z by ring]) (by rwa [show z*t*y = y*t*z by ring])
    zz b hb'

structure Info (A : LocalModel) (e : ℕ) : Prop where
  cut : maximal A^(e+1) = ⊥
  len : 3 ≤ e
  nz : maximal A^e ≠ ⊥
  dim : finrank ℂ A.carrier = e+5
  rank : layerRank A 2 = 3
  last : finrank ℂ (powerSpace A e) = 1

theorem info (ha : HasHilbert A ([1,3,3] ++ block 1 (s+1))) : Info A (s+3) := by
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree ([1,3,3] ++ block 1 (s+1)) = s+3 := by simp [block,lastDegree]
  rw [hd] at hn he
  refine ⟨hn,by omega,he,?_,by rw [ha.2.2.2];rfl,?_⟩
  · rw [size_of_hilbert ha];simp [block,List.sum_replicate];omega
  rw [ha.power_rank]
  change (List.drop (s+3) ([1,3,3] ++ List.replicate (s+1) 1)).sum = 1
  rw [show s+3 = ([1,3,3] : HF).length+s by simp;omega,List.drop_append]
  simp [List.drop_replicate,List.sum_replicate]

theorem Info.base (h : Info A e) {a b c d i j l : ℂ} (g : Table A e x y z a b c d i j l) :
    Base A e x y z := by
  let J := Ideal.span {x^3}
  have h₁ : x^3 ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have h₂ : x^e ∈ J := Ideal.pow_mem_of_pow_mem J h₁ h.len
  have ht : maximal A^3 = J := by
    refine le_antisymm ?_ (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow g.gen.left _)))
    apply triple_le g.gen _ h₁ (by rw [g.xy];exact J.zero_mem) (by rw [g.xz];exact J.zero_mem)
    all_goals simp only [g.yyy,g.yyz,g.yzz,g.zzz,g.xyy,g.xyz,g.xzz]
    all_goals exact Ideal.mul_mem_left _ _ h₂
  refine ⟨g.gen,h.cut,h.len,?_,h.dim,h.rank,h.last,ht,g.xy,g.xz⟩
  intro hn
  exact h.nz (by rw [powers g.gen ht g.xy g.xz _ h.len,hn,Ideal.span_singleton_eq_bot.mpr rfl])

def Controlled (A : LocalModel) (e : ℕ) : Prop :=
  ∃ x y z a b c d i j l t, Table A e x y z a b c d i j l ∧
    ∀ D : ℂ →+ ℂ, Leibniz D → D t = 0 →
      D a = 0 ∧ D b = 0 ∧ D c = 0 ∧ D d = 0 ∧ D i = 0 ∧ D j = 0 ∧ D l = 0

theorem bit_zero (hD : Leibniz D) {a : ℂ} (ha : Bit a) : D a = 0 := by
  rcases ha with rfl|rfl <;> simp [hD.one]

theorem long (ha : HasHilbert A ([1,3,3] ++ block 1 (s+2))) : Controlled A (s+4) := by
  have hi : Info A (s+4) := info (s := s+1) ha
  have h3 : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,hg,hp⟩ := choose_cube h h3 hi.cut hi.nz (by omega)
  obtain ⟨y,z,hg,hy,hz⟩ := adapt hg hp
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := start hg hp hy hz hi.len hi.nz hi.last
  obtain ⟨a,c,i,j,l,ha,hc,hi',hj,hl,x,y,z,m⟩ := normalize hi.cut (by omega) hh.reduce
  exact ⟨_,_,_,_,_,_,_,_,_,_,0,m,fun D hD _ ↦
    ⟨bit_zero hD ha,map_zero D,bit_zero hD hc,map_zero D,bit_zero hD hi',
      bit_zero hD hj,bit_zero hD hl⟩⟩

theorem Perfect.flip (h : Perfect A e x y z) : Perfect A e x z y := by
  obtain ⟨w,v,k,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨v,w,k.flip,h₄,h₃,h₂,h₁⟩

theorem Controlled.finish (h : Controlled A e) (hi : Info A e)
    (other : ∀ x y z, Base A e x y z → Silent A z → OneDirection A) :
    OneDirection A := by
  obtain ⟨x,y,z,a,b,c,d,i,j,l,t,m,f⟩ := h
  have hh := hi.base m
  by_cases hy : Silent A y
  · exact other _ _ _ hh.flip hy
  rcases hh.split hy with hp|⟨z,k,hz⟩
  · apply oneParameter t
    intro D hD ht
    obtain ⟨ha,hb,hc,hd,hi,hj,hl⟩ := f _ hD ht
    exact hh.perfect m hp hD ha hb hc hd hi hj hl
  exact other _ _ _ k hz
end HilbertModality.Ternary.Net
