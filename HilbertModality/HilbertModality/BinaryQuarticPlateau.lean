import HilbertModality.QuarticDuality

/-! Row D for a binary plateau of fours of length at most four. -/
noncomputable section
namespace HilbertModality.Binary.Four
open Lifting Module Infinitesimal Ternary.Pencil TrivSqZeroExt
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {u v w : A.carrier}
local notation (name := phiQJEnd) "φ" => algebraMap ℂ A.carrier

theorem coefficients3 (hu : u ∈ series A x) :
    ∃ a b c v, u = φ a+x*φ b+x^2*φ c+x^3*v := by
  obtain ⟨a,_,ht,rfl⟩ := split_series hu
  obtain ⟨b,_,hr,rfl⟩ := split_series ht
  obtain ⟨c,v,_,rfl⟩ := split_series hr
  exact ⟨a,b,c,v,by ring⟩

theorem fourth (hg : Gen A x y) (hl : Length A e) (h8 : maximal A^8 = ⊥)
    (hu : u ∈ series A x) (hv : v ∈ series A x) (hw : w ∈ series A x)
    (he : y^4 = (x*u)*x^2*y^2+(x*v)*x^3*y+(x*w)*x^4) : OneDirection A := by
  obtain ⟨a,f,i,U,rfl⟩ := coefficients3 hu
  obtain ⟨b,g,j,V,rfl⟩ := coefficients3 hv
  obtain ⟨c,h,k,W,rfl⟩ := coefficients3 hw
  have h₁ := mixed hg 6 2
  have h₂ := mixed hg 7 1
  have h₃ := Ideal.pow_mem_pow hg.left 8
  rw [show 6+2 = 8 by rfl,h8,Ideal.mem_bot] at h₁
  rw [show 7+1 = 8 by rfl,h8,Ideal.mem_bot] at h₂
  rw [h8,Ideal.mem_bot] at h₃
  apply Jet.upper (p := ⟨a,b,c,f,g,h,i,j,k⟩) hg hl h8
  simp only [Jet.poly]
  linear_combination he+U*h₁+V*h₂+W*h₃

theorem classify (h : Gen A x y) (hr : Ready A x 3) (hl : Length A e)
    (h8 : maximal A^8 = ⊥) : OneDirection A := by
  obtain ⟨y,U,V,W,h,hU,hV,hW,he⟩ := depressed h hr hl.cut
  obtain ⟨a,u,hu,rfl⟩ := split_series hU
  obtain ⟨b,v,hv,rfl⟩ := split_series hV
  obtain ⟨c,w,hw,rfl⟩ := split_series hW
  rcases roots a b c with ⟨t,hF,hG⟩|⟨r,rfl,rfl,rfl⟩
  · have hm (d : ℂ) (z : A.carrier) : φ d+x*z-φ d ∈ maximal A := by
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ h.left
    obtain ⟨r,hr,hi⟩ := hensel hl.cut hF hG (hm a u) (hm b v) (hm c w)
    obtain ⟨x,y,h,hs⟩ := split h he hr hi
    exact simple h hs hl
  by_cases hr : r = 0
  · subst r
    simp at he
    exact fourth h hl h8 hu hv hw he
  apply double (h.swap.scale ((isUnit_iff_ne_zero.mpr hr).map φ)).pair _ hl
  simp only [map_mul,map_ofNat,map_pow,map_neg,map_zero] at he
  have h₁ := Ideal.mul_mem_left _ u (mixed h 3 2)
  have h₂ := Ideal.mul_mem_left _ v (mixed h 4 1)
  have h₃ := Ideal.mul_mem_left _ w (Ideal.pow_mem_pow h.left 5)
  convert Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) h₃ using 1
  linear_combination he

theorem plateau (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 4) :
    ModalityAtMost ([1,2,3,4] ++ block 4 m) 1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hm
  apply intrinsic
  intro A ha
  let e := s+4
  have hd : lastDegree ([1,2,3,4] ++ block 4 (s+1)) = e := by simp [e,lastDegree,block]
  have hn := ha.2.2.1
  have he := ha.2.1
  rw [hd] at hn he
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨x,y,h,hr,_⟩ := select h he hn (n := 3) (by rw [ha.2.2.2];exact le_rfl)
  have hl : Length A e := by
    refine ⟨hn,by unfold e;omega,?_⟩
    rw [ha.finrank_sum]
    simp [block,e,List.sum_replicate]
    omega
  exact classify h hr hl (bot_unique ((Ideal.pow_le_pow_right (by unfold e;omega)).trans hn.le))

end HilbertModality.Binary.Four
