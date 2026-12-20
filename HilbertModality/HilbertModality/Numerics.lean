import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

/-!
Sequences contain the unit and stop at the last positive entry.
All arithmetic is executable. No geometric predicates are used here.
-/
namespace HilbertModality

abbrev HF := List ℕ

def coeff (H : HF) (i : ℕ) : ℕ := H.getD i 0
def lastDegree (H : HF) : ℕ := H.length - 1
def embDim (H : HF) : ℕ := coeff H 1
def radicalDim (H : HF) : ℕ := H.tail.sum

/-- The syntax of a candidate Hilbert function, before growth conditions. -/
def wellFormed (H : HF) : Bool :=
  H.head? == some 1 && H.tail.all (fun h => 0 < h)

/-- The Macaulay raising operation, used for positive indices only.
For h > 0 and i > 0, choose(b,i) > h when b > h + i.
The recursive remainder is smaller than choose(b,i-1) by Pascal's identity. -/
def macaulay : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, h =>
    -- For h ≤ i+1 the expansion consists of h diagonal binomials, each 1.
    if h ≤ i+1 then h else
    let b := Nat.findGreatest (fun b => Nat.choose b (i+1) ≤ h) (h+i+1)
    Nat.choose (b+1) (i+2) + macaulay i (h - Nat.choose b (i+1))

/-- Test i = 1,...,e-1. In particular the field passes without testing growth. -/
def admissibleTest (H : HF) : Bool :=
  wellFormed H && (List.range (lastDegree H - 1)).all fun j =>
    coeff H (j+2) ≤ macaulay (j+1) (coeff H (j+1))

def Admissible (H : HF) : Prop := admissibleTest H = true

/-- A block of t copies of a. -/
def block (a t : ℕ) : HF := List.replicate t a

def narrow (k s : ℕ) : HF := [1,3] ++ block 2 (k-1) ++ block 1 s

/-- The interval is empty when 2k < 10. Written without subtraction on naturals. -/
def exactTwoRange (k s : ℕ) : Bool :=
  (k == 3 && s == 1) || (k == 4 && s == 2) || (3 ≤ s && s + 7 ≤ 2*k)

end HilbertModality
