import HilbertModality.BinaryEndpoint

/-! Finiteness for one final layer of dimension one. -/
noncomputable section
namespace HilbertModality.Binary
open Module

abbrev endModel (d : ℕ) (i : Fin (d+3) × Bool × Bool) :=
  Alg (if i.2.1 then d+2 else d+1) (if i.2.1 then d else d+1)
    i.1.val (if i.2.2 then d+2 else d+1)

theorem one_tail_finite (t : ℕ) : FinitelyManyClasses (H t 1) := by
  let d := t+2
  apply cover (endModel d)
  intro A ha
  have hn : maximal A ^ (d+2) = ⊥ := nil ha
  have hr : finrank ℂ A.carrier = d+2+d := by rw [ha.finrank_sum,size]
  have ht : finrank ℂ (powerSpace A (d+1)) = 1 := by
    have he := layerRank_add A (d+1)
    rw [ha.2.2.2, (powerSpace_bot_iff A _).mpr hn,finrank_bot,add_zero] at he
    rw [← he]
    have hl : d+1 = (1 :: 2 :: 2 :: block 2 t).length := by simp [block,d]
    change coeff ((1 :: 2 :: 2 :: block 2 t) ++ [1]) (d+1) = 1
    rw [hl]
    simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  obtain ⟨x,y,k,h,hk,hq⟩ := form ha
  let i : Fin (d+3) := ⟨k,Nat.lt_succ_of_le hk⟩
  by_cases hx : x^(d+1) = 0
  · refine ⟨(i,false,false),presentation (d := d+1) (t := d+1) (m := d+1) h ⟨_,hn⟩
      hx hq (by rw [hx,zero_mul]) (by omega)⟩
  obtain ⟨u,v,hg,hu,hv⟩ := normalize_end h ht (by unfold d;omega) hq hx
  have hz := (hg.vanish hn).1
  rcases hv with hv | hv
  · exact ⟨(i,true,true),presentation hg ⟨_,hn⟩ hz hu (hv.trans hz.symm) hr⟩
  · exact ⟨(i,true,false),presentation hg ⟨_,hn⟩ hz hu hv hr⟩

end HilbertModality.Binary
