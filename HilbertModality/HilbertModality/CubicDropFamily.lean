import HilbertModality.CyclicOpen

/-! A family on three columns for binary Hilbert functions with a cubic relation. -/
noncomputable section
namespace HilbertModality.Tower.CubicDrop
open Module Infinitesimal Three
variable {d m b s r i j n : ℕ}

def len (m b s : ℕ) : Three → ℕ
  | x => m+b+1+s
  | y => m+b+1
  | z => m

def weight : Three → ℕ
  | z => 1
  | _ => 0

def form (i : ℕ) (B : Frame (len m b s) d) (c d₀ : ℂ) :=
  col B z 0 + (c • col B y 2 + d₀ • col B x i)

def cubic (r j n : ℕ) (B : Frame (len m b s) d) (h₀ p l q : ℂ) :=
  h₀ • col B z r + p • col B y j + l • col B y (j+1) + q • col B x n

def square (r i j n : ℕ) (B : Frame (len m b s) d) (c d₀ h₀ p l q : ℂ) :=
  let U := form i B c d₀
  let V := cubic r j n B h₀ p l q
  h₀ • shift B r V + p • shift B j U + l • shift B (j+1) U + q • col B y (n+1)
    - c • shift B 2 V - d₀ • col B z (i+1)

def tbl (r i j n : ℕ) (B : Frame (len m b s) d) (c d₀ h₀ p l q : ℂ) :
    Three → Three → Vec d
  | x,t => col B t 1
  | t,x => col B t 1
  | y,y => form i B c d₀
  | y,z | z,y => cubic r j n B h₀ p l q
  | z,z => square r i j n B c d₀ h₀ p l q

theorem pure (r i j n) (B : Frame (len m b s) d) (c d₀ h₀ p l q) (u) :
    tbl r i j n B c d₀ h₀ p l q x u = col B u 1 := by cases u <;> rfl

structure Fits (m b s r i j n : ℕ) : Prop where
  two : 2 ≤ m
  index : 1 ≤ r
  quad : 1 ≤ i
  end_x : s ≤ i
  mix : b+1 ≤ j
  power : b+s+1 ≤ n
  deep : 2 ≤ j
  last : 2 ≤ n

section
variable {B : Frame (len m b s) d} {a : Vec 2} {c d₀ h₀ p l q : ℂ}

variable (fit : Fits m b s r i j n) (B : Frame (len m b s) d) (c d₀ h₀ p l q : ℂ)
include fit

theorem pairs : Pairs B (tbl r i j n B c d₀ h₀ p l q) := by
  obtain ⟨hm,hr,hi,hs,hj,hn,hj',hn'⟩ := fit
  constructor
  · intro a t;cases a <;> cases t <;> rfl
  intro a t
  cases a <;> cases t <;>
    simp only [tbl,square,cubic,form,len,map_sub,map_add,map_smul,shift_col] <;>
    simp (disch := simp only [len];omega) only [col_out,smul_zero,zero_add,sub_zero,add_zero]

theorem assoc : ∀ a t u, Triple B (tbl r i j n B c d₀ h₀ p l q) a t u := by
  have h := pairs fit B c d₀ h₀ p l q
  apply h.full (pure _ _ _ _ _ _ _ _ _ _ _)
  intro a t u ha ht hu hne
  cases a <;> cases t <;> cases u <;> try contradiction
  all_goals
    simp only [Triple,tbl,square,cubic,form,map_sub,map_add,map_smul,LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.sub_apply,h.mul,shift_col,Nat.zero_add,Nat.add_zero,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.reduceAdd]
  all_goals module

end

section
variable {B : Frame (len m b s) d} {a : Vec 2} {c d₀ h₀ p l q : ℂ}

variable (fit : Fits m b s r i j n) (B : Frame (len m b s) d) (c d₀ h₀ p l q : ℂ)
include fit

theorem good : Valid B (tbl r i j n B c d₀ h₀ p l q) x weight := by
  have h := pairs fit B c d₀ h₀ p l q
  have hp := pure r i j n B c d₀ h₀ p l q
  refine ⟨h,hp,assoc fit B c d₀ h₀ p l q,?_,?_⟩
  · obtain ⟨hm,hr,hi,hs,hj,hn,hj',hn'⟩ := fit
    intro a t
    cases a <;> cases t <;>
      simp only [tbl,square,cubic,form,map_sub,map_add,map_smul,shift_col]
    all_goals
      repeat' first
        | apply Submodule.add_mem
        | apply Submodule.sub_mem
        | apply Submodule.smul_mem _
        | apply deep
        | simp only [weight]
        | omega
  intro a t ht
  cases a <;> simp only [weight] at ht <;> try omega
  obtain rfl : t = 0 := by omega
  have hv := Submodule.sub_mem _ (h.pair_mem y y) (Submodule.add_mem _
    (Submodule.smul_mem _ c (h.column_mem hp y (by decide : 1 ≤ 2)))
    (Submodule.smul_mem _ d₀ (h.column_mem hp x fit.quad)))
  simpa only [tbl,form,add_sub_cancel_right] using hv

omit fit in
theorem poly {a u v f g h : Vec 2 → ℂ} (ha : PolyOn id a) (hu : PolyOn id u)
    (hv : PolyOn id v) (hf : PolyOn id f) (hg : PolyOn id g) (hh : PolyOn id h) (t w) :
    PolyVec (fun s ↦ tbl r i j n B (a s) (u s) (v s) (f s) (g s) (h s) t w) := by
  cases t <;> cases w <;> simp only [tbl,square,cubic,form,map_add,map_sub,map_smul,shift_col]
  all_goals
    repeat' first
      | apply PolyVec.const
      | apply PolyVec.add
      | apply PolyVec.sub
      | apply PolyVec.smul ha
      | apply PolyVec.smul hu
      | apply PolyVec.smul hv
      | apply PolyVec.smul hf
      | apply PolyVec.smul hg
      | apply PolyVec.smul hh

end

variable {B : Frame (len m b s) d} {a : Vec 2} {c d₀ h₀ p l q : ℂ}

def row (m b s : ℕ) := [1,2] ++ block 3 m ++ block 2 b ++ block 1 s

theorem shape (hm : 2 ≤ m) (b s) : Shape (row m b s) (len m b s) weight := by
  intro t
  simp only [row,Three.sum,List.drop_append_eq_append_drop,List.length_append,
    List.sum_append,List.drop_succ_cons,blocksum,firstsum]
  cases t <;> simp [block,len,weight] <;> omega

theorem lower (fit : Fits m b s r i j n)
    {a u v f g h : Vec 2 → ℂ} (ha : PolyOn id a) (hu : PolyOn id u)
    (hv : PolyOn id v) (hf : PolyOn id f) (hg : PolyOn id g) (hh : PolyOn id h)
    (ht : ∀ {d} (B : Frame (len m b s) d) (z : Vec 2), z 0 ≠ 0 → z 0 ≠ 1 →
      ∀ D, Leibniz D → Velocity (law B (tbl r i j n B (a z) (u z) (v z) (f z) (g z) (h z))) D →
        ∀ i, D (z i) = 0) : ModalityAtLeast (row m b s) 2 := by
  refine (shape fit.two b s).generic ?_ x
    (fun B z ↦ tbl r i j n B (a z) (u z) (v z) (f z) (g z) (h z))
    (fun B _ ↦ good fit B _ _ _ _ _ _) (fun B ↦ poly B ha hu hv hf hg hh) ht
  simp [row,block,wellFormed,List.all_replicate]
end HilbertModality.Tower.CubicDrop
