import HilbertModality.FlagLaw

noncomputable section
namespace HilbertModality.FlagPencil
open Module Drop
variable {e d i j : ℕ} (B : Frame e 3 d)

variable {B} {c : Coeff}
theorem out_le (hc : c ∈ Quad.good 3 2) :
    LinearMap.range (out B) ≤ powerFromOne (product B c) 1 := by
  rw [← Submodule.map_top, ← (show Submodule.span ℂ (Set.range (Quad.dir c)) = ⊤ from hc),
      Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  refine Sym2.inductionOn w ?_
  intro i j
  rw [powerFromOne]
  exact Submodule.subset_span ⟨_,_,Submodule.mem_top,(vv B c i j).symm⟩

variable (B c)
theorem pure_le (i) : pureSpace B i ≤ powerFromOne (product B c) i := by
  induction i with
  | zero => rw [powerFromOne];exact le_top
  | succ i ih =>
    rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change allowed (i+1) 3 a at ha
    rcases a with a|a|a <;> simp only [allowed] at ha
    · apply Submodule.subset_span
      refine ⟨P B 0,P B (a.val-1),ih (pmem B (by omega)),?_⟩
      rw [pp',show 0+(a.val-1)+1=a.val by omega,P_fin]
    · omega

theorem step (u v) (hv : v ∈ pureSpace B i) :
    product B c u v ∈ pureSpace B (i+1) := by
  suffices hl : Submodule.map₂ (product B c) ⊤ (pureSpace B i) ≤ pureSpace B (i+1) from
    hl (Submodule.apply_mem_map₂ _ Submodule.mem_top hv)
  rw [← B.span_eq,pureSpace,grid,Submodule.map₂_span_span,Submodule.span_le]
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change allowed i 3 b at hb
  change product B c (B a) (B b) ∈ pureSpace B (i+1)
  rcases b with b|b|b <;> simp only [allowed] at hb
  · rw [← P_fin]
    rcases a with a|a|a
    · rw [← P_fin,pp']
      apply pmem;omega
    · rw [show B (.inr (.inl a)) = V B a from rfl,vp]
      exact Submodule.zero_mem _
    · rw [← z_fin,zz']
      exact Submodule.zero_mem _
  · omega

variable {c}
theorem square (he : 3 ≤ e) (hc : c ∈ Quad.good 3 2) :
    powerFromOne (product B c) 1 = pureSpace B 1 ⊔ Submodule.span ℂ {Z B} := by
  apply le_antisymm
  · rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,_,rfl⟩
    suffices hl : Submodule.map₂ (product B c) ⊤ ⊤ ≤
        pureSpace B 1 ⊔ Submodule.span ℂ {Z B} from
      hl (Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)
    rw [← B.span_eq,Submodule.map₂_span_span,Submodule.span_le]
    rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    let S := pureSpace B 1 ⊔ Submodule.span ℂ {Z B}
    change product B c (B a) (B b) ∈ S
    have hz : Z B ∈ S := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hx : Xtop B ∈ S := Submodule.mem_sup_left (pmem B (by omega))
    have hout (u) : out B u ∈ S := S.add_mem (S.smul_mem _ hz) (S.smul_mem _ hx)
    have hv (a) : B (.inr (.inl a)) = V B a := rfl
    rcases a with a|a|a <;> rcases b with b|b|b <;>
      simp only [← P_fin,hv,← z_fin,pp',vp,pv,vv,zz',hout,Submodule.zero_mem]
    · exact Submodule.mem_sup_left (pmem B (by omega))
    all_goals rw [symm,zz'];exact Submodule.zero_mem _
  · refine sup_le (pure_le B c _) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact out_le hc ⟨_,out0 B⟩

theorem powers (he : 3 ≤ e) (hc : c ∈ Quad.good 3 2) (i : ℕ) :
    powerFromOne (product B c) (i+2) = pureSpace B (i+2) := by
  induction i with
  | zero =>
    refine le_antisymm ?_ (pure_le B c _)
    rw [powerFromOne,square B he hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hv,rfl⟩
    obtain ⟨w,hw,x,hx,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_add,map_smul,symm B c u (Z B),zz',smul_zero,add_zero]
    exact step B c u w hw
  | succ i ih =>
    refine le_antisymm ?_ (pure_le B c _)
    rw [powerFromOne,ih]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hv,rfl⟩
    exact step B c u v hv

theorem rank_one (he : 3 ≤ e) (hc : c ∈ Quad.good 3 2) :
    finrank ℂ (powerFromOne (product B c) 1) = e := by
  have hz : Z B ≠ 0 := B.ne_zero _
  have hx : Z B ∉ pureSpace B 1 := by
    intro hz'
    have hh := entry B hz' (a := .inr (.inr ())) (by simp [allowed])
    simp [Z] at hh
  have hd := (Submodule.disjoint_span_singleton' hz).mpr hx
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (pureSpace B 1)
    (Submodule.span ℂ {Z B})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hz] at hr
  rw [square B he hc,hr,pureSpace,Drop.rank]
  omega

abbrev H (s : ℕ) := [1,4,2] ++ block 1 s
theorem mem_X {s : ℕ} (D : Frame (s+2) 3 (radicalDim (H s))) (hs : 1 ≤ s)
    (hc : c ∈ Quad.good 3 2) (hassoc : ∀ u v w,
      product D c (product D c u v) w = product D c u (product D c v w)) :
    product D c ∈ X (H s) := by
  refine ⟨by simp [wellFormed,H,block],symm D c,hassoc,?_,?_⟩
  · rw [show lastDegree (H s) = s+2 by simp [lastDegree,H,block],
      powers D (by omega) hc,pureSpace,last D le_rfl le_rfl]
  · rintro (_|(_|n)) _
    · simp [powerFromOne,Vec,radicalDim]
    · rw [rank_one D (by omega) hc]
      simp [H,block,List.sum_replicate,add_comm]
    rw [powers D (by omega) hc,pureSpace,Drop.rank]
    change _ = ((List.replicate s 1).drop n).sum
    simp [List.drop_replicate,List.sum_replicate]

end HilbertModality.FlagPencil
