import HilbertModality.QuartetReduction
import HilbertModality.QuartetTable

/-! A finite union of affine lines for all four-generator plateaux of length at least two. -/
noncomputable section
namespace HilbertModality.Quartet
open Module
variable {A : LocalModel} {n : ℕ}
local notation (name := phiQLine) "φ" => algebraMap ℂ A.carrier

section
variable {a : ℂ}
open Ternary.Ten
variable {r D : ℕ} (I : Index n ≃ Fin D) {u : ℂ}

def Reads (p : ℂ) (a : ℂ) := a = p ∨ Ternary.Bit a

theorem restored (ha : HasHilbert A (H n)) :
    ∃ s r u a b c l m h d f i j, r ≤ n+3 ∧ Ready A s n r u a b c l m h d f i j ∧
      Reads u a ∧ Reads u b ∧ Reads u c ∧ Reads u l ∧ Reads u m ∧
      Reads u h ∧ Reads u d ∧ Reads u f ∧ Reads u i ∧ Reads u j := by
  obtain ⟨s,v,a,b,c,l,m,h,d,f,i,j,G,ha,hb,hc,hl,hm,hh,hd,hf,hi,hj⟩ := fit ha
  obtain ⟨r,u,hr,H,he⟩ : ∃ r u, r ≤ n+3 ∧ Ready A s n r u a b c l m h d f i j ∧
      (s = true → u = v) := by
    cases s
    · obtain ⟨r,u,hr,H⟩ := restoreFlat G
      exact ⟨_,_,hr,H,by simp⟩
    exact ⟨0,v,by omega,restoreSplit G v,fun _ ↦ rfl⟩
  have bt {a} (h : Entry s v a) : Reads u a := by
    rcases h with h|⟨ht,rfl⟩
    · exact .inr h
    exact .inl (he ht).symm
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hr,H,bt ha,bt hb,bt hc,bt hl,bt hm,bt hh,
    bt hd,bt hf,bt hi,bt hj⟩

def decode (v : Option Bool) (t : ℂ) : ℂ :=
  match v with
  | none => t
  | some b => Ternary.value b

theorem Reads.code (ha : Reads u a) : ∃ v, a = decode v u := by
  rcases ha with rfl|ha
  · exact ⟨none,rfl⟩
  obtain ⟨v,rfl⟩ := ha.code
  exact ⟨some v,rfl⟩

abbrev Label (n : ℕ) := Bool × Fin (n+4) × (Fin 10 → Option Bool)

def line (k : Label n) (t : ℂ) :=
  let v := fun i ↦ decode (k.2.2 i) t
  table I k.1 k.2.1.val t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)

def LinearAt (u : ℂ) (t : ℂ → Vec D) := t u = t 0 + u • (t 1 - t 0)

theorem LinearAt.const (v : Vec D) : LinearAt u (fun _ ↦ v) := by simp [LinearAt]

theorem LinearAt.add {g k : ℂ → Vec D} (hg : LinearAt u g) (hk : LinearAt u k) :
    LinearAt u (fun t ↦ g t+k t) := by
  unfold LinearAt at *
  dsimp only
  rw [hg,hk,add_sub_add_comm,smul_add]
  abel

theorem LinearAt.mul (v : Vec D) : LinearAt u (fun t ↦ t • v) := by simp [LinearAt]

theorem LinearAt.dec (p : Option Bool) (v : Vec D) :
    LinearAt u (fun t ↦ decode p t • v) := by
  cases p
  · exact .mul v
  exact .const _

theorem affine (k : Label n) (v p : Index n) (u : ℂ) :
    line I k u v p = line I k 0 v p + u • (line I k 1 v p - line I k 0 v p) := by
  change LinearAt u (fun t ↦ line I k t v p)
  rcases v with v|v|(_|_) <;> rcases p with p|p|(_|_) <;>
    simp only [line,table,yy,xyRad,yRad,tip,Bool.false_eq_true,if_true,if_false]
  all_goals (try split_ifs) <;>
    first | exact .const _ | exact .dec _ _ | exact .mul _ |
      exact .add (.dec _ _) (.const _) | exact .add (.dec _ _) (.dec _ _)

end

theorem upper (n : ℕ) : ModalityAtMost (H n) 1 := by
  have hd : Fintype.card (Index n) = Fintype.card (Fin (radicalDim (H n))) := by
    simp [Index,H,radicalDim,block,List.sum_replicate]
    omega
  let I := Fintype.equivOfCardEq hd
  apply modalityAtMost_of_affine_tables
    (fun k v p ↦ line I k 0 (I.symm v) (I.symm p))
    (fun k v p ↦ line I k 1 (I.symm v) (I.symm p)-line I k 0 (I.symm v) (I.symm p))
  intro A ha
  obtain ⟨s,r,u,a,b,c,l,m,h,d,f,i,j,hr,H,ha,hb,hc,hl,hm,hh,hd,hf,hi,hj⟩ := restored ha
  obtain ⟨a',rfl⟩ := ha.code
  obtain ⟨b',rfl⟩ := hb.code
  obtain ⟨c',rfl⟩ := hc.code
  obtain ⟨l',rfl⟩ := hl.code
  obtain ⟨m',rfl⟩ := hm.code
  obtain ⟨h',rfl⟩ := hh.code
  obtain ⟨d',rfl⟩ := hd.code
  obtain ⟨f',rfl⟩ := hf.code
  obtain ⟨i',rfl⟩ := hi.code
  obtain ⟨j',rfl⟩ := hj.code
  let k : Label n := (s,⟨r,by omega⟩,![a',b',c',l',m',h',d',f',i',j'])
  obtain ⟨F,hs,hp⟩ := realize I H
  refine ⟨k,u,F,hs,?_⟩
  intro v p
  rw [← affine]
  exact hp v p

theorem longPlateau (t : ℕ) (ht : 2 ≤ t) :
    ModalityAtMost ([1,4] ++ block 2 t) 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact upper n
end HilbertModality.Quartet
