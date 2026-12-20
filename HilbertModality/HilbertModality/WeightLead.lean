import HilbertModality.WeightSpaces

/-! A leading part is recorded by a congruence modulo strictly greater weight. -/
noncomputable section
namespace HilbertModality.Binary.Wt

variable {e b d r i j : ℕ} {B : Frame e b d} {u v U V : Vec d}

def Lead (B : Frame e b d) (r i : ℕ) (u U : Vec d) : Prop :=
  u ∈ F B r i ∧ u-U ∈ F B r (i+1)

theorem Lead.mul (p : Lead B r i u U) (q : Lead B r j v V) (c : ℂ) (h : Fits e b r) :
    Lead B r (i+j) (law B r c u v) (law B r c U V) := by
  have hU : U ∈ F B r i := by
    simpa using Submodule.sub_mem _ p.1 (anti B (Nat.le_succ _) p.2)
  refine ⟨Wt.mul B c h le_rfl p.1 q.1,?_⟩
  have ha := Wt.mul B c h le_rfl p.2 q.1
  have hb := Wt.mul B c h le_rfl hU q.2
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

theorem peel (hi : i+1 ≤ r) (hu : u ∈ F B r (i+1)) :
    ∃ a b : ℂ, (i+1 ≠ r → b = 0) ∧ Lead B r (i+1) u (a • P B i + b • M B 0) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨j,hj⟩,rfl⟩ := hy
    by_cases hj' : i+1 < wt r j
    · exact ⟨0,0,fun _ ↦ rfl,basic B hj,by simpa using basic B (show i+1+1 ≤ wt r j from hj')⟩
    have hmem := basic B hj
    rcases j with j | j <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] at hj hj'
    · exact ⟨1,0,fun _ ↦ rfl,hmem,by simp [show i = j.val by omega]⟩
    · exact ⟨0,1,fun h ↦ (h (by omega)).elim,hmem,by rw [show 0 = j.val by omega,M_fin];simp⟩
  | zero => exact ⟨0,0,fun _ ↦ rfl,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a,b,hb,p⟩ := h
    obtain ⟨c,d,hd,q⟩ := h'
    refine ⟨a+c,b+d,fun h ↦ by rw [hb h,hd h,add_zero],?_⟩
    rw [add_smul,add_smul,add_add_add_comm]
    exact p.add q
  | smul a _ _ h =>
    obtain ⟨c,d,hd,p⟩ := h
    refine ⟨a*c,a*d,fun h ↦ by rw [hd h,mul_zero],?_⟩
    rw [mul_smul,mul_smul,← smul_add]
    exact p.scale a

end HilbertModality.Binary.Wt
