module

public import Mathlib

@[expose] public section

/-!
# The three-edge obstruction(parity)

We use a small explicit finite model instead of `ExteriorAlgebra`: the Rust computation itself
stores sparse exterior elements as maps from sorted generator lists to rational coefficients, and
relating that representation to Mathlib's general exterior algebra would add machinery without
helping this fully concrete, decidable calculation.

`Mono` and `Elem` model the vector keys and (not necessarily collected) sparse terms of a sparse
exterior-algebra computation; `invCount`, `wedgeTerm`, and `wedge` give its wedge product, including
the inversion sign, repeated-generator rejection, and pairwise distribution.  `coeffAt` is the
corresponding map lookup after collecting equal keys.  `pureEdgeClass` is the four mixed terms of
the pair class of an edge, after the mixed-component filter.  `cube` is two applications of the
wedge to three externally scaled edge classes.

This file proves the obstruction for all 15 perfect matchings of six factors. It takes the external
scalars in `ℚ` rather than a larger Galois-normal field; the same rational ratio descends from such
a field because it is Galois-fixed. The parameters `pᵢ`, `qᵢ`, and independent scalars `sᵢ` remain
unrestricted rationals.
-/

set_option maxRecDepth 10000

namespace HodgeBlocks

abbrev Mono := Finset ℕ
abbrev Elem := List (Mono × ℚ)

def invCount (a b : Mono) : ℕ := ∑ i ∈ a, (b.filter (· < i)).card

def wedgeSign (a b : Mono) : ℚ := if invCount a b % 2 = 0 then 1 else -1

def wedgeTerm (t1 t2 : Mono × ℚ) : Option (Mono × ℚ) :=
  if Disjoint t1.1 t2.1 then
    some (t1.1 ∪ t2.1, wedgeSign t1.1 t2.1 * t1.2 * t2.2)
  else none

def wedge (x y : Elem) : Elem := (x.product y).filterMap fun p => wedgeTerm p.1 p.2

def coeffAt (x : Elem) (m : Mono) : ℚ := ((x.filter (·.1 = m)).map Prod.snd).sum

def smul (s : ℚ) (x : Elem) : Elem := x.map fun (m, c) => (m, s * c)

def pureEdgeClass (j k : ℕ) (p q : ℚ) : Elem :=
  [(({2*j, 2*k} : Mono), q), (({2*j, 2*k+1} : Mono), -p),
   (({2*j+1, 2*k} : Mono), p), (({2*j+1, 2*k+1} : Mono), 3*q)]

def cube (e1 e2 e3 : Elem) : Elem := wedge (wedge e1 e2) e3

inductive MatchingSix where
  | m01_23_45 | m01_24_35 | m01_25_34
  | m02_13_45 | m02_14_35 | m02_15_34
  | m03_12_45 | m03_14_25 | m03_15_24
  | m04_12_35 | m04_13_25 | m04_15_23
  | m05_12_34 | m05_13_24 | m05_14_23

def matchingEdges : MatchingSix → (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
  | .m01_23_45 => ((0, 1), (2, 3), (4, 5))
  | .m01_24_35 => ((0, 1), (2, 4), (3, 5))
  | .m01_25_34 => ((0, 1), (2, 5), (3, 4))
  | .m02_13_45 => ((0, 2), (1, 3), (4, 5))
  | .m02_14_35 => ((0, 2), (1, 4), (3, 5))
  | .m02_15_34 => ((0, 2), (1, 5), (3, 4))
  | .m03_12_45 => ((0, 3), (1, 2), (4, 5))
  | .m03_14_25 => ((0, 3), (1, 4), (2, 5))
  | .m03_15_24 => ((0, 3), (1, 5), (2, 4))
  | .m04_12_35 => ((0, 4), (1, 2), (3, 5))
  | .m04_13_25 => ((0, 4), (1, 3), (2, 5))
  | .m04_15_23 => ((0, 4), (1, 5), (2, 3))
  | .m05_12_34 => ((0, 5), (1, 2), (3, 4))
  | .m05_13_24 => ((0, 5), (1, 3), (2, 4))
  | .m05_14_23 => ((0, 5), (1, 4), (2, 3))

def matchingCube (m : MatchingSix) (p1 q1 p2 q2 p3 q3 s1 s2 s3 : ℚ) : Elem :=
  let e := matchingEdges m
  cube (smul s1 (pureEdgeClass e.1.1 e.1.2 p1 q1))
    (smul s2 (pureEdgeClass e.2.1.1 e.2.1.2 p2 q2))
    (smul s3 (pureEdgeClass e.2.2.1 e.2.2.2 p3 q3))

set_option maxHeartbeats 2000000 in
/-- The concrete expansion covers 15 cases. The coefficient relations for products of three edge
classes, for each enumerated perfect matching: all-delta is 27 times all-real. -/
theorem f753_ratio_27_all_matchings (m : MatchingSix)
    (p1 q1 p2 q2 p3 q3 s1 s2 s3 : ℚ) :
    coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3) ({1,3,5,7,9,11} : Mono) =
      27 * coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
        ({0,2,4,6,8,10} : Mono) := by
  cases m <;>
    simp +decide [matchingCube, matchingEdges, cube, smul, pureEdgeClass, wedge, wedgeTerm,
      coeffAt, wedgeSign, invCount, List.product, List.filterMap, List.filter] <;>
    ring

/-- Failure of those relations for the target class `a_rat`, for each of the 15 enumerated perfect
matchings of six factors. -/
theorem f753_a_rat_impossible_all_matchings (m : MatchingSix)
    (p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda : ℚ)
    (hreal : coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
      ({0,2,4,6,8,10} : Mono) = lambda * 27)
    (hdelta : coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
      ({1,3,5,7,9,11} : Mono) = lambda * 1) : lambda = 0 := by
  have hratio := f753_ratio_27_all_matchings m p1 q1 p2 q2 p3 q3 s1 s2 s3
  rw [hdelta, hreal] at hratio
  linarith

set_option maxHeartbeats 2000000 in
/-- The concrete expansion covers 15 cases. The coefficient relations for products of three edge
classes, for each enumerated perfect matching: the fixed factor-2 five-delta coefficient is -9 times
its complementary singleton-delta coefficient. -/
theorem f753_ratio_neg9_all_matchings (m : MatchingSix)
    (p1 q1 p2 q2 p3 q3 s1 s2 s3 : ℚ) :
    coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3) ({1,3,4,7,9,11} : Mono) =
      -9 * coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
        ({0,2,5,6,8,10} : Mono) := by
  cases m <;>
    simp +decide [matchingCube, matchingEdges, cube, smul, pureEdgeClass, wedge, wedgeTerm,
      coeffAt, wedgeSign, invCount, List.product, List.filterMap, List.filter] <;>
    ring

/-- Failure of those relations for the target class `b_rat`, at the fixed factor-2 representative
and for each of the 15 enumerated perfect matchings of six factors. -/
theorem f753_b_rat_impossible_all_matchings (m : MatchingSix)
    (p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda : ℚ)
    (hsingle : coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
      ({0,2,5,6,8,10} : Mono) = lambda * (-9))
    (hfive : coeffAt (matchingCube m p1 q1 p2 q2 p3 q3 s1 s2 s3)
      ({1,3,4,7,9,11} : Mono) = lambda * 1) : lambda = 0 := by
  have hratio := f753_ratio_neg9_all_matchings m p1 q1 p2 q2 p3 q3 s1 s2 s3
  rw [hfive, hsingle] at hratio
  linarith

/-- The coefficient relations for products of three edge classes, for the fixed matching: the
all-delta coefficient is 27 times the all-real one. -/
theorem f753_ratio_27 (p1 q1 p2 q2 p3 q3 s1 s2 s3 : ℚ) :
    let C := cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3))
    coeffAt C ({1,3,5,7,9,11} : Mono) = 27 * coeffAt C ({0,2,4,6,8,10} : Mono) := by
  simpa [matchingCube, matchingEdges] using
    f753_ratio_27_all_matchings .m03_14_25 p1 q1 p2 q2 p3 q3 s1 s2 s3

/-- Failure of those relations for the target class `a_rat`. Rust's `weil_class(0)` gives 27
at mask 0 (`count=0`, `exponent=3`, `second_half_count=0`, `sign=-1`) and 1 at mask 63
(`count=6`, `exponent=0`, `second_half_count=3`, `sign=1`). -/
theorem f753_a_rat_impossible (p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda : ℚ)
    (hreal : coeffAt (cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3)))
      ({0,2,4,6,8,10} : Mono) = lambda * 27)
    (hdelta : coeffAt (cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3)))
      ({1,3,5,7,9,11} : Mono) = lambda * 1) : lambda = 0 := by
  exact f753_a_rat_impossible_all_matchings .m03_14_25
    p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda hreal hdelta

/-- The coefficient relations for products of three edge classes, for the fixed matching: this
representative five-delta coefficient is -9 times the complementary singleton-delta coefficient. -/
theorem f753_ratio_neg9 (p1 q1 p2 q2 p3 q3 s1 s2 s3 : ℚ) :
    let C := cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3))
    coeffAt C ({1,3,4,7,9,11} : Mono) = -9 * coeffAt C ({0,2,5,6,8,10} : Mono) := by
  simpa [matchingCube, matchingEdges] using
    f753_ratio_neg9_all_matchings .m03_14_25 p1 q1 p2 q2 p3 q3 s1 s2 s3

/-- Failure of those relations for the target class `b_rat`. Rust's `weil_class(1)` gives -9
at mask 4 (`count=1`, `exponent=2`, `second_half_count=0`, `sign=-1`) and 1 at mask 59
(`count=5`, `exponent=0`, `second_half_count=3`, `sign=1`). -/
theorem f753_b_rat_impossible (p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda : ℚ)
    (hsingle : coeffAt (cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3)))
      ({0,2,5,6,8,10} : Mono) = lambda * (-9))
    (hfive : coeffAt (cube (smul s1 (pureEdgeClass 0 3 p1 q1))
      (smul s2 (pureEdgeClass 1 4 p2 q2)) (smul s3 (pureEdgeClass 2 5 p3 q3)))
      ({1,3,4,7,9,11} : Mono) = lambda * 1) : lambda = 0 := by
  exact f753_b_rat_impossible_all_matchings .m03_14_25
    p1 q1 p2 q2 p3 q3 s1 s2 s3 lambda hsingle hfive

end HodgeBlocks

#min_imports
