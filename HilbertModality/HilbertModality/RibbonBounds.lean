import HilbertModality.TernaryRibbon

/-! Growth by one after the first drop from the conic in degree three. -/
noncomputable section
namespace HilbertModality.Rows.Tangent.Strand.Ribbon
open Module Fibers TopLayer Infinitesimal Lex Panel
variable {H : HF} {n : ℕ} {g : Row} {D : ℂ →+ ℂ} {b : ℕ} {A : Change} {a : Vec 2} {m : ℕ}

theorem massView (hg : g ∈ through (raw a m) 4) :
    ∃ c : Vec (4+1), (∀ t, t ≤ 4 → g (binaryWord 4 t) = ∑ i, c i*Curve.nodes a i.val^t) ∧
      g (pure 2 2) = c (Fin.last 4) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,hk,he,hg⟩ := hg
    rcases he.eq_or_lt with rfl|he
    · rw [next _ _ (by decide : 0 < 3)] at hg
      obtain ⟨i|i,rfl⟩ := hg
      · refine ⟨fun l ↦ if i = l then 1 else 0,?_,?_⟩
        · intro t ht
          simp only [slot,Sum.elim_inl,binary_leaf _ _ _ ht,ite_mul,one_mul,zero_mul,
            Finset.sum_ite_eq,Finset.mem_univ,if_true]
        have hp (s : ℂ) : point (dot s) 4 (pure 2 2) = 0 := noZ _ _ {2}
        simp only [slot,Sum.elim_inl,leaf,Pi.add_apply,hp,zero_add,step,Fin.ext_iff,
          Fin.val_last,true_and]
        split
        · rw [twist,Pi.add_apply,noSquare,point_axis,zero_add];simp [delta]
        rfl
      exact ⟨0,fun t _ ↦ by simp [slot,miss],noSquare (loc a i) 3⟩
    exact ⟨0,fun t ht ↦ by simp [(basic hk he hg).1 t ht],(basic hk he hg).2⟩
  | zero => exact ⟨0,by simp,rfl⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨c,hc,he⟩ := hi
    obtain ⟨d,hd,hf⟩ := hj
    exact ⟨c+d,fun t ht ↦ by simp [hc t ht,hd t ht,add_mul,Finset.sum_add_distrib],
      by rw [Pi.add_apply,he,hf];rfl⟩
  | smul z _ _ hi =>
    obtain ⟨c,hc,he⟩ := hi
    exact ⟨z • c,fun t ht ↦ by simp [hc t ht,mul_assoc,Finset.mul_sum],
      by rw [Pi.smul_apply,he];rfl⟩

theorem locked (h : Shape H m) (hd : a ∈ Curve.domain 2)
    (hD : Leibniz D) (hA : Moves (model H m a) A D) :
    Round A ∧ D (a 0) = 0 := by
  have hn (i) (hi : i < 4) : normal A D (Curve.nodes a i) = 0 := by
    have hm : point (dot (Curve.nodes a i)) 4 ∈ raw a m 4 := by
      rw [next _ _ (by decide : 0 < 3)]
      simpa [leaf,step,hi.ne] using
        (item (a := a) (k := 3) (m := width m 3) (i := i) (by omega))
    obtain ⟨g,hg,he⟩ := Panel.level (branch h hd) hA (by decide) le_rfl hm
    obtain ⟨c,hc,hz⟩ := massView hg
    rw [← he _ (by decide),blindZ _ _ _ _ le_rfl] at hz
    exact pin hD (Curve.unique hd (by decide : 4+1 ≤ 2+3)) (by decide)
      (⟨i,by omega⟩ : Fin (4+1)) (c := c) (fun t ht ↦
        (he _ (by rw [binary_card ht];omega)).trans (hc _ ht))
      (Fin.last 4) (by simp [Fin.ext_iff,hi.ne']) hz.symm
  have hr := close hD (flat h hd hA) (fun _ hi ↦ hn _ (by omega))
  exact ⟨hr,by simpa only [(Curve.mark a).2.2.2.1] using hr.fixed (hn 3 (by decide))⟩

theorem mix_value (s : ℂ) :
    mixed s 2 (mon 0 2 1) = s^2 ∧ mixed s 2 (mon 1 1 1) = s := by
  norm_num [mixed,point,atDeg,ev,mon,dot]
  ring

theorem twist_value (a : Vec 2) :
    twist a (mon 0 2 1) = a 1*twist a (mon 1 1 1) := by
  obtain ⟨hu,hv⟩ := mix_value (a 1)
  rw [twist,Pi.add_apply,Pi.add_apply,hu,hv,point_support _ _ _ (by decide),
    point_support _ _ _ (by decide)]
  ring

theorem same (hg : g ∈ through (raw a m) 4) :
    g (mon 0 2 1) = a 1*g (mon 1 1 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,hk,he,hg⟩ := hg
    by_cases ht : k = 1
    · subst k
      have hh := (box_mem hg).1
      rw [hh _ (by decide),hh _ (by decide),mul_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [next _ _ (by omega)] at hg
    obtain ⟨i|i,rfl⟩ := hg
    · have hx (s) : point (dot s) (k+1) (mon 0 2 1) = 0 := by
        rw [show mon 0 2 1 = 2 ::ₘ pure 1 2 by decide,noZ]
      have hy (s) : point (dot s) (k+1) (mon 1 1 1) = 0 := by
        rw [show mon 1 1 1 = 2 ::ₘ binaryWord 2 1 by decide,noZ]
      simp only [slot,Sum.elim_inl,leaf,Pi.add_apply,hx,hy,zero_add,step]
      split
      · exact twist_value _
      simp
    simp only [slot,Sum.elim_inr]
    by_cases ht : k = 2
    · subst k
      obtain ⟨hu,hv⟩ := mix_value (loc a i)
      rw [hu,hv]
      unfold loc;split <;> ring
    have hh := (mix_box (loc a i) k).supp
    rw [hh _ (by rw [mon_card];omega),hh _ (by rw [mon_card];omega),mul_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]
  | smul z _ _ h₁ => rw [Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem pure_rate (A : Change) (D : ℂ →+ ℂ) (s : ℂ) :
    rate A D (point (dot s) 4) (mon 0 2 1) =
      s*rate A D (point (dot s) 4) (mon 1 1 1) := by
  have he (w : W) (hw : 2 ∈ w) : part w (point (dot s) 4) = 0 := by
    funext b
    have hh : point (dot s) 4 (w+b) = 0 :=
      (active _).bound _ _ (fun h ↦ lt_irrefl 2 (h _ (by simp [hw])))
    simp [part,hh]
  have hv (w : W) (hw : 2 ∈ w) : point (dot s) 4 w = 0 :=
    (active _).bound _ _ (fun h ↦ lt_irrefl 2 (h _ hw))
  have h1 : mon 1 1 0 = binaryWord 2 1 := by decide
  have h2 : mon 0 2 0 = binaryWord 2 2 := by decide
  rw [rate,rate,hv _ (by decide),hv _ (by decide),formula,formula]
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.sub_self,Nat.cast_one,one_mul,
    show (2:ℕ)-1 = 1 by rfl,he (mon 0 1 1) (by decide),he (mon 1 0 1) (by decide),
    h1,h2,strip _ _ _ _ (by decide : 1 ≤ 2),strip _ _ _ _ (by decide : 2 ≤ 2),
    map_smul,smul_eq_mul,map_zero]
  ring

theorem mixed_rate (hr : Round A) (hD : Leibniz D) (s : ℂ) :
    rate A D (mixed s 2) (mon 0 2 1) - s*rate A D (mixed s 2) (mon 1 1 1) =
      s*D s := by
  have h := mix_box s 2
  rw [top A D h.supp h.bound (show 0+2+1 = 2+1 by rfl),
    top A D h.supp h.bound (show 1+1+1 = 2+1 by rfl)]
  norm_num [orbit,mixed,mon,point,atDeg,ev,dot,hr.xy,hr.yy,hr.yx,hD s s]
  ring

theorem lower (h : Shape H m) : ModalityAtLeast H 2 := by
  apply Tangent.lower (Curve.domain_set 2) (fun _ hd ↦ (branch h hd).valid) (vary h)
  intro a hd D hD A hA
  obtain ⟨hr,h0⟩ := locked h hd hD hA
  intro i
  fin_cases i
  · exact h0
  have hm : point (dot (a 1)) 4 + twist a ∈ raw a m 4 := by
    rw [next _ _ (by decide : 0 < 3)]
    simpa [leaf,step,(Curve.mark a).2.2.2.2] using
      (item (a := a) (k := 3) (m := width m 3) (i := 4) (by decide))
  obtain ⟨g,hg,he⟩ := Panel.level (branch h hd) hA (by decide) le_rfl hm
  have ht := same hg
  have hs {w : W} (hw : w.card = 3) :
      rate A D (point (axis 2) 2) w = 0 := by
    rw [rate,point_support _ _ _ (by omega),map_zero,
      vanish _ (fun _ hu ↦ point_support _ _ _ (by omega)),sub_zero]
  rw [← he _ (by decide),← he _ (by decide),rate_add,rate_add,twist,rate_add,rate_add,
    hs (show (mon 0 2 1).card = 3 by rfl),hs (show (mon 1 1 1).card = 3 by rfl),
    pure_rate] at ht
  change D (a 1) = 0
  apply (mul_eq_zero.mp (show a 1 * D (a 1) = 0 from ?_)).resolve_left (nz hd)
  linear_combination ht - mixed_rate hr hD (a 1)
end HilbertModality.Rows.Tangent.Strand.Ribbon
