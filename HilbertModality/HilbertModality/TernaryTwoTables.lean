import HilbertModality.CyclicOpen

/-! Ternary models with a two-dimensional block from degree three. -/
noncomputable section
namespace HilbertModality.Tower.TernaryTwo
open Module Infinitesimal Three
variable {d k s : ℕ}

def len (k s : ℕ) : Three → ℕ
  | x => k+s
  | y => k
  | z => 2

def weight (_ : Three) := 0

def row (k s : ℕ) := [1,3,3] ++ block 2 (k-2) ++ block 1 s

theorem shape (hk : 3 ≤ k) (s) : Shape (row k s) (len k s) weight := by
  intro i
  simp only [row,Three.sum,List.drop_append_eq_append_drop,List.length_append,
    List.sum_append,List.drop_succ_cons,blocksum,firstsum]
  rcases i with _|_|i <;> simp [block,len,weight] <;> omega

def large (B : Frame (len k s) d) (c t p q : ℂ) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B z 1 + c • col B y 2 + t • col B x (s+3)
  | y,z | z,y => p • col B y (k-2) + col B x (k+s-1)
  | z,z => q • col B y (k-1)

theorem large_pure (B : Frame (len k s) d) (c t p q : ℂ) (i : Three) :
    large B c t p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem large_good (hk : 5 ≤ k)
    (B : Frame (len k s) d) (c t p q : ℂ) : Valid B (large B c t p q) x weight := by
  have h : Pairs B (large B c t p q) := by
    tower_pairs large along len
  have hp := large_pure B c t p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples large along len using h.mul
  · tower_layers [large, weight]
  intro i u hu
  simp [weight] at hu

def short (B : Frame (len k s) d) (p q : ℂ) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => p • col B x 3
  | y,z | z,y => col B x 3
  | z,z => col B y 2 + q • col B x 3

theorem short_pure (B : Frame (len k s) d) (p q : ℂ) (i : Three) :
    short B p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem short_good (hk : k = 4) (hs : s ≤ 1)
    (B : Frame (len k s) d) (p q : ℂ) : Valid B (short B p q) x weight := by
  have h : Pairs B (short B p q) := by
    tower_pairs short along len
  have hp := short_pure B p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples short along len using h.mul
  · tower_layers [short, weight]
  intro i u hu
  simp [weight] at hu

def six (B : Frame (len k s) d) (p q : ℂ) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B y 2
  | y,z | z,y => col B x 4 + p • col B y 3
  | z,z => q • col B x 5

theorem six_pure (B : Frame (len k s) d) (p q : ℂ) (i : Three) :
    six B p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem six_good (hk : k = 4) (hs : s = 2)
    (B : Frame (len k s) d) (p q : ℂ) : Valid B (six B p q) x weight := by
  have h : Pairs B (six B p q) := by
    tower_pairs six along len
  have hp := six_pure B p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples six along len using h.mul
  · tower_layers [six, weight]
  intro i u hu
  simp [weight] at hu

def long (B : Frame (len k s) d) (p q : ℂ) : Three → Three → Vec d
  | x,i => col B i 1
  | i,x => col B i 1
  | y,y => col B x (k+s-2) + col B y (k-1)
  | y,z | z,y => p • col B y (k-1)
  | z,z => col B x (k+s-2) + q • col B y (k-1)

theorem long_pure (B : Frame (len k s) d) (p q : ℂ) (i : Three) :
    long B p q x i = col B i 1 := by cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem long_good (hk : 3 ≤ k) (hs : k-1 ≤ s)
    (B : Frame (len k s) d) (p q : ℂ) : Valid B (long B p q) x weight := by
  have h : Pairs B (long B p q) := by
    tower_pairs long along len
  have hp := long_pure B p q
  refine ⟨h,hp,h.full hp ?_,?_,?_⟩
  · tower_triples long along len using h.mul
  · tower_layers [long, weight]
  intro i u hu
  simp [weight] at hu
end HilbertModality.Tower.TernaryTwo
