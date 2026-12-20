import HilbertModality.NetFlatCorrections

/-! Complete the zero-pairing case and the upper bound for every nonempty scalar tail. -/
noncomputable section
namespace HilbertModality.Ternary.Net
open Module Infinitesimal
variable {A : LocalModel} {x y z w v : A.carrier} {e s : ℕ} {D : ℂ →+ ℂ}
local notation (name := phiUGFlatLift) "φ" => algebraMap ℂ A.carrier
variable {a b c d i j k p q r l m n' : ℂ}

namespace Flat
variable (h : Flat A e x y z w v p q 0 0 m n' i j k)
include h

set_option maxHeartbeats 1000000 in
theorem lift {F G s t u : ℂ} (hD : Leibniz D)
    (hy : x*y = φ a*w+φ b*v+φ F*x^e) (hz : x*z = φ c*w+φ d*v+φ G*x^e)
    (ha : Allow a b c d p q m n' i j e D s t u) (hk : D k = (2*u-e*s)*k) :
    Lifts A D := by
  obtain ⟨K,L,R,H,B,J,he,hi,hj⟩ := ha
  let f := D F+e*s*F+a*J-(s+t)*F-H*i-B*j
  let g := D G+e*s*G+c*J-(s+u)*G-H*j-B*k
  let X := φ s*x+(φ H*y+φ B*z)
  let Y := φ t*y+φ f*x^(e-1)
  let Z := φ u*z+φ g*x^(e-1)
  let W := φ K*w+φ J*x^e
  let V := φ L*v+φ R*w
  have ht := h.high (d := s) (u := φ H*y+φ B*z)
    (by linear_combination φ H*h.low+φ B*h.toBase.flip.low)
  have ty := h.socle h.gen.mid
  have tz := h.socle h.gen.right
  have pw := h.free h.ends.wm h.ends.xw _ h.pred_mem
  have pv := h.free h.ends.vm h.ends.xv _ h.pred_mem
  have yw := h.sy _ h.ends.wm
  have yv := h.sy _ h.ends.vm
  have zw := h.sz _ h.ends.wm
  have zv := h.sz _ h.ends.vm
  have yy := h.yy
  have zz := h.zz
  rw [pow_two] at yy zz
  refine h.toBase.lift hD (u := X) (p := Y) (q := Z) (r := W) (t := V) h.ends ?_ ?_ ?_
    ⟨pair hD ht hy ?_,pair hD ht hz ?_,zero hD yw ?_,zero hD yv ?_,zero hD zw ?_,
      zero hD zv ?_,pair hD ht yy ?_,pair hD ht h.yz ?_,pair hD ht zz ?_⟩
  · unfold X;linear_combination φ s*h.nil+φ H*ty+φ B*tz
  · unfold X W
    linear_combination (φ K+φ s)*h.ends.xw+φ J*h.nil+φ H*yw+φ B*zw
  · unfold X V
    linear_combination (φ L+φ s)*h.ends.xv+φ R*h.ends.xw+φ H*yv+φ B*zv
  · have hf : φ f = φ (D F)+φ e*φ s*φ F+φ a*φ J-(φ s+φ t)*φ F-φ H*φ i-φ B*φ j := by
      unfold f;simp only [map_mul,map_add,map_sub]
    unfold X Y W V
    rw [he.aw,he.bv]
    simp only [map_mul,map_add,map_sub,map_zero,zero_mul,add_zero] at yy ⊢
    linear_combination (φ s+φ t)*hy+φ H*yy+φ B*h.yz+φ f*h.pred+x^e*hf
  · have hg : φ g = φ (D G)+φ e*φ s*φ G+φ c*φ J-(φ s+φ u)*φ G-φ H*φ j-φ B*φ k := by
      unfold g;simp only [map_mul,map_add,map_sub]
    unfold X Z W V
    rw [he.cw,he.dv]
    simp only [map_mul,map_add,map_sub,map_zero,zero_mul,zero_add] at zz ⊢
    linear_combination (φ s+φ u)*hz+φ H*h.yz+φ B*zz+φ g*h.pred+x^e*hg
  · unfold Y W;linear_combination (φ K+φ t)*yw+φ J*ty+φ f*pw
  · unfold Y V;linear_combination (φ L+φ t)*yv+φ R*yw+φ f*pv
  · unfold Z W;linear_combination (φ K+φ u)*zw+φ J*tz+φ g*pw
  · unfold Z V;linear_combination (φ L+φ u)*zv+φ R*zw+φ g*pv
  · unfold Y W V
    rw [he.pw,hi]
    simp only [map_mul,map_add,map_sub,map_zero,map_ofNat,zero_mul,add_zero] at yy ⊢
    linear_combination 2*φ t*yy+2*φ f*h.low
  · unfold Y Z W V
    rw [he.qw,he.mv,hj]
    simp only [map_mul,map_add,map_sub]
    linear_combination (φ t+φ u)*h.yz+φ g*h.low+φ f*h.toBase.flip.low
  unfold Z W V
  rw [he.nv,hk]
  have hr := congrArg φ he.nw
  simp only [map_mul,map_add,map_sub,map_zero,map_ofNat,zero_mul,zero_add] at hr zz ⊢
  linear_combination 2*φ u*zz+2*φ g*h.toBase.flip.low-w*hr

theorem finish (hc : ∀ a b c d, Can a b c d p q m n') (hr : TopRules p q i j) :
    OneDirection A := by
  obtain ⟨a,b,F,hy⟩ := h.ends.write (x*y)
    (by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.mid)
    (by linear_combination h.xy)
  obtain ⟨c,d,G,hz⟩ := h.ends.write (x*z)
    (by rw [sq];exact Ideal.mul_mem_mul h.gen.left h.gen.right)
    (by linear_combination h.xz)
  intro D E hD hE
  obtain ⟨s,t,u,h₁⟩ := (hc a b c d).allow hr h.len hD
  obtain ⟨s',t',u',h₂⟩ := (hc a b c d).allow hr h.len hE
  let l := D k-(2*u-e*s)*k
  let m := E k-(2*u'-e*s')*k
  by_cases hl : l = 0
  · have hs := h.lift hD hy hz h₁ (sub_eq_zero.mp hl)
    exact ⟨1,0,.inl one_ne_zero,by simpa⟩
  refine ⟨-m,l,.inr hl,h.lift (hD.linear hE _ _) hy hz (h₁.add h₂ (-m) l) ?_⟩
  simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  unfold m l
  ring
end Flat

theorem Grid.empty (h : Grid A e 0 0 0 0 0 0) : OneDirection A := by
  let P (i j k : ℂ) := ∃ x y z w v, Flat A e x y z w v 0 0 0 0 0 0 i j k
  obtain ⟨x,y,z,w,v,i,j,k,H⟩ := h
  have fl {i j k} (h : P i j k) : P k j i := by
    obtain ⟨_,_,_,_,_,h⟩ := h
    exact ⟨_,_,_,_,_,h.flip⟩
  have sh {i j k} (h : P i j k) (t : ℂ) : P (i+2*t*j+t^2*k) (j+t*k) k := by
    obtain ⟨x,y,z,w,v,h⟩ := h
    exact ⟨_,_,_,_,_,by simpa using h.mix t⟩
  have can (a b c d) : Can a b c d 0 0 0 0 := empty_pair
  rcases Quartet.tri P fl sh ⟨i,j,k,_,_,_,_,_,H⟩ with
    ⟨_,_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,h⟩
  · exact h.finish can (.inr (.inr ⟨rfl,rfl,.inl rfl⟩))
  exact h.finish can (.inr (.inr ⟨rfl,rfl,.inr rfl⟩))

theorem Grid.nonzero (h : Grid A e p q r l m n') (hp : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    OneDirection A := by
  rcases h.initial hp with ⟨p,l,m,n,hp,h⟩|⟨q,hq,x,y,z,w,v,i,j,k,h⟩
  · rcases h.pure hp rfl rfl with H|⟨n,hn,x,y,z,w,v,i,j,k,H⟩
    · obtain ⟨x,y,z,w,v,i,j,k,H⟩ := H
      by_cases hm : m = 0
      · subst m
        exact H.finish (fun _ _ _ _ ↦ Net.pure hp) (.inl ⟨hp,rfl⟩)
      exact H.finish (fun _ _ _ _ ↦ tangent_pair hp hm) (.inl ⟨hp,rfl⟩)
    exact H.finish (fun _ _ _ _ ↦ split_pair hp hn) (.inl ⟨hp,rfl⟩)
  exact h.finish (fun _ _ _ _ ↦ hyperbolic hq) (.inr (.inl ⟨hq,rfl⟩))

theorem Grid.finish (h : Grid A e p q r l m n') : OneDirection A := by
  by_cases hp : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0
  · exact h.nonzero hp
  by_cases hl : l ≠ 0 ∨ m ≠ 0 ∨ n' ≠ 0
  · exact h.swap.nonzero hl
  push_neg at hp hl
  rw [hp.1,hp.2.1,hp.2.2,hl.1,hl.2.1,hl.2.2] at h
  exact h.empty

theorem Base.radical (h : Base A e x y z) (hz : Silent A z) : OneDirection A := by
  obtain ⟨x,y,p,q,h⟩ := h.dual hz
  by_cases hy : Silent A y
  · obtain ⟨_,_,_,_,_,_,hh⟩ := h.grid hy hz
    exact hh.finish
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ := h.one hy
  exact hh.finish

theorem positive_bound {A : LocalModel} (ha : HasHilbert A ([1,3,3] ++ block 1 (s+1))) :
    OneDirection A := by
  have hi := info ha
  refine Controlled.finish ?_ hi (fun _ _ _ h ↦ h.radical)
  cases s with
  | zero =>
    obtain ⟨x,y,z,g⟩ := generators ha
    exact Short.short hi g
  | succ s => exact long (s := s) ha

theorem positive (s : ℕ) : ModalityAtMost ([1,3,3] ++ block 1 (s+1)) 1 :=
  intrinsic fun _ h ↦ positive_bound h
end HilbertModality.Ternary.Net
