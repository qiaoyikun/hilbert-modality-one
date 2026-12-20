import HilbertModality.Numerics

/-!
Theorem 14.1 and Tables 1–4. Each test recovers indices from a fixed
prefix and then compares the *whole* sequence to its reconstructed form.
A repeated value in the prefix is never counted in the following block.
-/
namespace HilbertModality

def monomialCount (n i : ℕ) : ℕ := Nat.choose (n+i-1) i

def f1 (H : HF) : Bool :=
  let n := embDim H
  let e := lastDegree H
  1 ≤ n && 1 ≤ e && H.head? == some 1 &&
    (List.range e).all fun i => coeff H (i+1) == monomialCount n (i+1)

def f2 (H : HF) : Bool :=
  let n := embDim H
  let s := (H.drop 2).length
  2 ≤ n && 1 ≤ s && H == [1,n] ++ block 1 s

def f3 (H : HF) : Bool :=
  let n := embDim H
  3 ≤ n && H == [1,n,monomialCount n 2 - 1]

def f4 (H : HF) : Bool :=
  let t := (H.drop 2).count 2
  let s := (H.drop 2).count 1
  1 ≤ t && (s == 0 || s == 1 || 2*t ≤ s) &&
    H == [1,2] ++ block 2 t ++ block 1 s

def f5 (H : HF) : Bool :=
  let s := (H.drop 3).length
  1 ≤ s && H == [1,2,3] ++ block 1 s

def f6 (H : HF) : Bool :=
  let s := (H.drop 4).length
  2 ≤ s && H == [1,2,3,4] ++ block 1 s

def f7 (H : HF) : Bool :=
  let s := (H.drop 4).length
  (s == 2 || 4 ≤ s) && H == [1,2,3,2] ++ block 1 s

def f8 (H : HF) : Bool :=
  let u := (H.drop 3).length
  1 ≤ u && u ≤ 3 && H == [1,2,3] ++ block 3 u

def f9 (H : HF) : Bool :=
  H == [1,3,2] ++ block 1 (H.drop 3).length

def f10 (H : HF) : Bool :=
  let t := (H.drop 2).length
  2 ≤ t && t % 3 != 1 && H == [1,3] ++ block 2 t

def f11 (H : HF) : Bool := H == [1,3,4] || H == [1,3,5,7]

def f12 (H : HF) : Bool :=
  let s := (H.drop 3).length
  2 ≤ s && H == [1,3,6] ++ block 1 s

def finiteTests : List (HF → Bool) :=
  [(fun H => H == [1]), f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12]

def FiniteTemplate (H : HF) : Prop := finiteTests.any (fun f => f H) = true

def rowA (H : HF) : Bool :=
  let k := H.tail.count 2
  let s := H.tail.count 1
  3 ≤ k && 2 ≤ s && s+3 ≤ 2*k && H == [1] ++ block 2 k ++ block 1 s

def bRange (k s : ℕ) : Bool :=
  (k == 3 && (s == 0 || s == 1 || s == 3)) ||
  (k == 4 && (s ≤ 1 || 3 ≤ s)) ||
  (k == 5 && (s == 0 || 5 ≤ s)) ||
  (6 ≤ k && ((s ≤ 2 && !(k == 7 && s == 2)) || s+7 == 2*k || 2*k ≤ s+5))

def rowB (H : HF) : Bool :=
  let t := (H.drop 3).count 2
  let s := (H.drop 3).count 1
  bRange (t+2) s && H == [1,2,3] ++ block 2 t ++ block 1 s

def cRange (m b s : ℕ) : Bool :=
  2 ≤ m && (
    (b == 0 && s == 0 && 5 ≤ m) ||
    (b == 0 && 2 ≤ s && (m == 2 || (m == 3 && s != 3))) ||
    (b == 1 && 2 ≤ s && m == 2) ||
    (2 ≤ b && s == 0 && m == 2 && b != 3))

def rowC (H : HF) : Bool :=
  let m := (H.drop 2).count 3
  let b := (H.drop 2).count 2
  let s := (H.drop 2).count 1
  cRange m b s && H == [1,2] ++ block 3 m ++ block 2 b ++ block 1 s

def rowD (H : HF) : Bool :=
  let s := (H.drop 5).length
  let u := (H.drop 4).length
  H == [1,2,3,4,1] ||
  (2 ≤ s && H == [1,2,3,4,5] ++ block 1 s) ||
  (1 ≤ u && u ≤ 4 && H == [1,2,3,4] ++ block 4 u)

def rowE (H : HF) : Bool :=
  let k := (H.drop 2).count 2 + 1
  let s := (H.drop 2).count 1
  3 ≤ k && H == narrow k s &&
    ((s == 0 && k % 3 == 2) || (0 < s && !(exactTwoRange k s)))

def rowF (H : HF) : Bool :=
  let t := (H.drop 2).count 2
  let s := (H.drop 2).count 1
  1 ≤ t && (t == 1 || s == 0) && H == [1,4] ++ block 2 t ++ block 1 s

def rowG (H : HF) : Bool :=
  H == [1,3,3] ++ block 1 (H.drop 3).length ||
  [[1,3,4,5], [1,3,5,7,9], [1,3,6,1], [1,3,6,9], [1,4,8], [1,4,9,16]].contains H

def oneTests : List (HF → Bool) := [rowA, rowB, rowC, rowD, rowE, rowF, rowG]

def OneTemplate (H : HF) : Prop := oneTests.any (fun f => f H) = true

end HilbertModality
