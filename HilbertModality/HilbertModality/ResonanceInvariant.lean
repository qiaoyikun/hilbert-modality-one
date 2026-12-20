import HilbertModality.ResonanceLaw

/-! A leading part is recorded by a congruence modulo strictly greater weight. -/
noncomputable section
namespace HilbertModality.Resonance

variable {e d r i j : ℕ} {B : Frame e d} {u v U V : Vec d}

def Lead (B : Frame e d) (r i : ℕ) (u U : Vec d) : Prop :=
  u ∈ F B r i ∧ u-U ∈ F B r (i+1)

theorem Lead.mul (p : Lead B r i u U) (q : Lead B r j v V) (c : ℂ) (h : Fits e r) :
    Lead B r (i+j) (law B r c u v) (law B r c U V) := by
  have hU : U ∈ F B r i := by
    simpa using Submodule.sub_mem _ p.1 (anti B (Nat.le_succ _) p.2)
  refine ⟨Resonance.mul B c h le_rfl p.1 q.1,?_⟩
  have ha := Resonance.mul B c h le_rfl p.2 q.1
  have hb := Resonance.mul B c h le_rfl hU q.2
  rw [show i+1+j=i+j+1 by omega,map_sub,LinearMap.sub_apply] at ha
  rw [show i+(j+1)=i+j+1 by omega,map_sub] at hb
  simpa using Submodule.add_mem _ ha hb

theorem Lead.add (p : Lead B r i u U) (q : Lead B r i v V) :
    Lead B r i (u+v) (U+V) := by
  refine ⟨Submodule.add_mem _ p.1 q.1,?_⟩
  rw [show u+v-(U+V) = (u-U)+(v-V) by abel]
  exact Submodule.add_mem _ p.2 q.2

theorem Lead.scale (p : Lead B r i u U) (a : ℂ) :
    Lead B r i (a • u) (a • U) :=
  ⟨Submodule.smul_mem _ a p.1, by rw [← smul_sub];exact Submodule.smul_mem _ a p.2⟩

theorem Lead.zero (p : Lead B r i 0 U) : U ∈ F B r (i+1) := by
  simpa using p.2

theorem Lead.eq_zero (p : Lead B r i u 0) : u ∈ F B r (i+1) := by
  simpa using p.2

theorem peel (hu : u ∈ F B r (i+1)) :
    ∃ a b c : ℂ, (i+1 < r → b = 0) ∧ (i+1 < 2*r-1 → c = 0) ∧
      Lead B r (i+1) u (a • P B i + b • M B (i+1-r) + c • Z B) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨j,hj⟩,rfl⟩ := hy
    by_cases hj' : i+1 < wt r j
    · exact ⟨0,0,0,fun _ ↦ rfl,fun _ ↦ rfl,basic B hj,
        by simpa using basic B (show i+1+1 ≤ wt r j from hj')⟩
    have hmem := basic B hj
    rcases j with j | j | j <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hj hj'
    · exact ⟨1,0,0,fun _ ↦ rfl,fun _ ↦ rfl,hmem,by simp [show i = j.val by omega]⟩
    · exact ⟨0,1,0,fun h ↦ by omega,fun _ ↦ rfl,hmem,by
        rw [show i+1-r = j.val by omega,M_fin];simp⟩
    · exact ⟨0,0,1,fun _ ↦ rfl,fun h ↦ by omega,hmem,by cases j; simp [Z]⟩
  | zero => exact ⟨0,0,0,fun _ ↦ rfl,fun _ ↦ rfl,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a,b,c,hb,hc,p⟩ := h
    obtain ⟨d,f,g,hf,hg,q⟩ := h'
    refine ⟨a+d,b+f,c+g,fun h ↦ by rw [hb h,hf h,add_zero],
      fun h ↦ by rw [hc h,hg h,add_zero],?_⟩
    simp only [add_smul]
    convert p.add q using 1
    abel
  | smul a _ _ h =>
    obtain ⟨b,c,d,hc,hd,p⟩ := h
    refine ⟨a*b,a*c,a*d,fun h ↦ by rw [hc h,mul_zero],fun h ↦ by rw [hd h,mul_zero],?_⟩
    rw [mul_smul,mul_smul,mul_smul,← smul_add,← smul_add]
    exact p.scale a

end HilbertModality.Resonance

/-! Leading terms of images of the two long-chain generators. -/
namespace HilbertModality.Resonance
open Module
variable {e d r : ℕ} {B : Frame e d} {c c' : ℂ} {g : Vec d ≃ₗ[ℂ] Vec d}

theorem P_nonzero (B : Frame e d) {i : ℕ} (hi : i < e) : P B i ≠ 0 := by
  rw [show P B i = _ from P_fin B ⟨i,hi⟩]
  exact B.ne_zero _

theorem Lead.coeff {i : ℕ} {u v w : Vec d} (p : Lead B r i u v) (q : Lead B r i u w)
    {j : Words e} (hj : wt r j ≤ i) : B.repr v j = B.repr w j := by
  have h1 := entry B p.2 (show wt r j < i+1 by omega)
  have h2 := entry B q.2 (show wt r j < i+1 by omega)
  simp only [map_sub,Finsupp.sub_apply,sub_eq_zero] at h1 h2
  exact h1.symm.trans h2

variable (h : Fits e r)
  (hg : ∀ u v, g (law B r c u v) = law B r c' (g u) (g v))
include h hg

theorem pure_change :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i) := by
  have hr := h.lo
  have he := h.degree
  have hu : g (P B 0) ∈ F B r (0+1) := by rw [first B (by omega)];trivial
  obtain ⟨a,u,v,hu',hv',hp⟩ := peel hu
  rw [hu' (by omega),hv' (by omega),zero_smul,zero_smul,add_zero,add_zero] at hp
  have pow (i : ℕ) : Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i) := by
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      have h1 := ih.mul hp c' h
      rw [← hg] at h1
      simp only [pp,Nat.add_zero,map_smul,LinearMap.smul_apply,smul_smul] at h1
      rw [pow_succ' a (i+1)]
      exact h1
  refine ⟨a,?_,pow⟩
  intro ha
  rw [ha,zero_smul] at hp
  have high (i : ℕ) : g (P B i) ∈ F B r (2*(i+1)) := by
    induction i with
    | zero => exact hp.eq_zero
    | succ i ih =>
      have h1 := mul B c' h le_rfl ih hp.eq_zero
      rw [← hg,pp,Nat.add_zero,show 2*(i+1)+(0+1+1) = 2*(i+1+1) by omega] at h1
      exact h1
  have hz := high (e-1)
  rw [last B (by omega) (by omega) (by omega),Submodule.mem_bot] at hz
  exact P_nonzero B (by omega : e-1 < e) (g.injective (by rw [hz,map_zero]))

theorem mixed_change {a : ℂ}
    (hp : ∀ i, Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i)) :
    ∃ u b : ℂ, Lead B r r (g (M B 0)) (u • P B (r-1) + b • M B 0) := by
  have := h.lo
  have := h.degree
  have high (i : ℕ) (hi : i+1 ≤ r) : g (M B 0) ∈ F B r (i+1) := by
    induction i with
    | zero => rw [first B (by omega)];trivial
    | succ i ih =>
      obtain ⟨u,b,s,hb,hs,hq⟩ := peel (ih (by omega))
      rw [hb (by omega),hs (by omega),zero_smul,zero_smul,add_zero,add_zero] at hq
      have hh := hq.mul hq c' h
      rw [← hg,mm] at hh
      simp only [Nat.zero_add,map_smul,LinearMap.smul_apply,pp,smul_smul] at hh
      have ht : Lead B r (i+1+(i+1)) (g (P B (2*r-1))) 0 :=
        ⟨anti B (by omega) (hp (2*r-1)).1,by rw [sub_zero];exact anti B (by omega) (hp (2*r-1)).1⟩
      have he := hh.coeff ht (j := .inl ⟨i+i+1,by omega⟩) (by simp [wt];omega)
      rw [show P B (i+i+1) = _ from P_fin B ⟨_,by omega⟩] at he
      have hu : u = 0 := by simpa using he
      rw [hu,zero_smul] at hq
      exact hq.eq_zero
  obtain ⟨u,b,s,_,hs,hq⟩ := peel (high (r-1) (by omega))
  rw [hs (by omega),zero_smul,add_zero,show r-1+1 = r by omega,Nat.sub_self] at hq
  exact ⟨u,b,hq⟩

end HilbertModality.Resonance

/-! The kernel of multiplication by x has no other terms of weight ≤ 2r−1. -/
namespace HilbertModality.Resonance
variable {e d r : ℕ} {B : Frame e d} {c c' : ℂ} {g : Vec d ≃ₗ[ℂ] Vec d}

theorem third_change (h : Fits e r)
    (hg : ∀ u v, g (law B r c u v) = law B r c' (g u) (g v))
    {a : ℂ} (ha : a ≠ 0) (hp : Lead B r 1 (g (P B 0)) (a • P B 0)) :
    ∃ z : ℂ, Lead B r (2*r-1) (g (Z B)) (z • Z B) := by
  have := h.lo
  have := h.degree
  have step (i : ℕ) (hi : i+1 ≤ 2*r-1) (hu : g (Z B) ∈ F B r (i+1)) :
      ∃ z : ℂ, (i+1 < 2*r-1 → z = 0) ∧ Lead B r (i+1) (g (Z B)) (z • Z B) := by
    obtain ⟨u,b,z,hb,hz,hq⟩ := peel hu
    have hh := hp.mul hq c' h
    rw [← hg,pz,map_zero] at hh
    simp only [map_add,map_smul,LinearMap.smul_apply,pp,pm,pz,Nat.zero_add,smul_zero,
      add_zero,smul_add,smul_smul] at hh
    have ht : Lead B r (1+(i+1)) 0 0 := ⟨Submodule.zero_mem _,by simp⟩
    have h1 : i+1 < e := by omega
    have h2 : i+1-r+1 < e := by omega
    have he := hh.coeff ht (j := .inl ⟨i+1,h1⟩) (by simp [wt];omega)
    rw [show P B (i+1) = _ from P_fin B ⟨_,h1⟩,show M B (i+1-r+1) = _ from M_fin B ⟨_,h2⟩] at he
    have hu0 : u = 0 := by simpa [ha] using he
    have hb0 : b = 0 := by
      by_cases hi' : i+1 < r
      · exact hb hi'
      have he := hh.coeff ht (j := .inr (.inl ⟨i+1-r+1,h2⟩))
        (by simp only [wt,Sum.elim_inl,Sum.elim_inr];omega)
      rw [show P B (i+1) = _ from P_fin B ⟨_,h1⟩,show M B (i+1-r+1) = _ from M_fin B ⟨_,h2⟩] at he
      simpa [ha] using he
    rw [hu0,hb0,zero_smul,zero_smul,zero_add,zero_add] at hq
    exact ⟨z,hz,hq⟩
  have high (i : ℕ) (hi : i+1 ≤ 2*r-1) : g (Z B) ∈ F B r (i+1) := by
    induction i with
    | zero => rw [first B (by omega)];trivial
    | succ i ih =>
      obtain ⟨z,hz,hl⟩ := step i (by omega) (ih (by omega))
      rw [hz (by omega),zero_smul] at hl
      exact hl.eq_zero
  obtain ⟨z,_,hl⟩ := step (2*r-2) (by omega) (high _ (by omega))
  rw [show 2*r-2+1=2*r-1 by omega] at hl
  exact ⟨z,hl⟩

end HilbertModality.Resonance

/-! Compare yz with x^e, then y² with x^(2r). -/
namespace HilbertModality.Resonance
variable {e d r : ℕ} {B : Frame e d} {c c' : ℂ} {g : Vec d ≃ₗ[ℂ] Vec d}
variable (h : Fits e r) (hg : ∀ u v, g (law B r c u v) = law B r c' (g u) (g v))
  {a b u z : ℂ} (hp : ∀ i, Lead B r (i+1) (g (P B i)) (a^(i+1) • P B i))
  (hy : Lead B r r (g (M B 0)) (u • P B (r-1) + b • M B 0))
include h hg hp hy

theorem cross (hz : Lead B r (2*r-1) (g (Z B)) (z • Z B)) :
    b*z = a^e := by
  have := h.lo
  have := h.degree
  have h1 := hy.mul hz c' h
  rw [← hg,mz] at h1
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,pz,mz,
    Nat.zero_add,smul_zero,zero_add,smul_smul,show r+(2*r-1)=e by omega] at h1
  have h2 := hp (e-1)
  rw [show e-1+1=e by omega] at h2
  have hi : e-1 < e := by omega
  have he := h1.coeff h2 (j := .inl ⟨e-1,hi⟩) (by simp [wt];omega)
  rw [show P B (e-1) = _ from P_fin B ⟨_,hi⟩] at he
  simpa [mul_comm] using he

theorem square (hb : b ≠ 0) : u = 0 ∧ b*b = a^(2*r) := by
  have := h.lo
  have := h.degree
  have h1 := hy.mul hy c' h
  rw [← hg,mm] at h1
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,pp,pm,mp,mm,
    Nat.zero_add,Nat.add_zero,smul_add,smul_smul,show r-1+1=r by omega,
    show r-1+(r-1)+1=2*r-1 by omega,← two_mul r] at h1
  have h2 := hp (2*r-1)
  rw [show 2*r-1+1=2*r by omega] at h2
  have hi : 2*r-1 < e := by omega
  have hj : r < e := by omega
  have he := h1.coeff h2 (j := .inl ⟨2*r-1,hi⟩) (by simp [wt];omega)
  have hf := h1.coeff h2 (j := .inr (.inl ⟨r,hj⟩)) (by simp [wt];omega)
  rw [show P B (2*r-1) = _ from P_fin B ⟨_,hi⟩,show M B r = _ from M_fin B ⟨_,hj⟩] at he hf
  simp at he hf
  have hu : u = 0 := by
    apply (mul_eq_zero.mp (show b*u = 0 by linear_combination hf/2)).resolve_left hb
  exact ⟨hu,by simpa [hu] using he⟩

end HilbertModality.Resonance

/-! The only ambiguity in the coefficient of z² is a sign. -/
namespace HilbertModality.Resonance
variable {e d r : ℕ} {B : Frame e d} {c c' : ℂ}

theorem invariant (h : Fits e r) (ho : law B r c' ∈ lawOrbit (law B r c)) :
    c^2 = c'^2 := by
  obtain ⟨g,hg⟩ := ho
  obtain ⟨a,ha,hp⟩ := pure_change h hg
  obtain ⟨u,b,hy⟩ := mixed_change h hg hp
  obtain ⟨z,hz⟩ := third_change h hg ha (by simpa using hp 0)
  have hx := cross h hg hp hy hz
  have hb : b ≠ 0 := fun h0 ↦ pow_ne_zero e ha (by rw [← hx,h0,zero_mul])
  obtain ⟨hu,hs⟩ := square h hg hp hy hb
  rw [hu,zero_smul,zero_add] at hy
  have := h.lo
  have := h.degree
  have hm := (hp (e-2)).mul hy c' h
  rw [← hg,pm] at hm
  simp only [map_smul,LinearMap.smul_apply,pm,smul_smul,Nat.add_zero,
    show e-2+1=e-1 by omega] at hm
  have h1 := hz.mul hz c' h
  rw [← hg,zz] at h1
  simp only [map_smul,LinearMap.smul_apply,zz,smul_smul,
    show 2*r-1+(2*r-1)=e-1+r by omega] at h1
  have hi : e-1 < e := by omega
  have he := h1.coeff (hm.scale c) (j := .inr (.inl ⟨e-1,hi⟩)) (by simp [wt])
  rw [show M B (e-1) = _ from M_fin B ⟨_,hi⟩] at he
  have hc : z*z*c' = c*(a^(e-1)*b) := by simpa [mul_assoc,mul_left_comm,mul_comm] using he
  apply mul_right_cancel₀ (pow_ne_zero (4*e) ha)
  calc
    c^2*a^(4*e) = c^2*(a^(e-1))^2*(a^(2*r))^3 := by
      rw [mul_assoc,← pow_mul,← pow_mul,← pow_add,show (e-1)*2+2*r*3=4*e by omega]
    _ = (c*(a^(e-1)*b))^2*b^4 := by rw [← hs]; ring
    _ = c'^2*(b*z)^4 := by rw [← hc];ring
    _ = c'^2*a^(4*e) := by rw [hx,← pow_mul,Nat.mul_comm e]

end HilbertModality.Resonance
