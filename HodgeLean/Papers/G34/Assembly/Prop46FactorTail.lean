module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenDefs
public import HodgeLean.Foundations.Library.Abelian.TorusWedgeCup

/-!
# P-2: the per-factor tail pairing at the canonical frame

The named proposition `Prop46.SchoenFactorTailPairing` of `Prop46SchoenDefs`.

* `schoenRealize_eq_torus`: the realization of complex wedges on a selected quotient is the
  complexified torus map `f1575ExteriorCohomology` (C7 at `cupProductOf`).
* `factorTail_degree`: the degree equation `m₀ + 2 ⌊rank / 2⌋ = 2 dim Q` holds on every fibre and
  copy (the rank is even), so the hypothesis `hv` of P-2 is always satisfiable.
* `schoenFactorPairing_eq_zero_of_ne`: for `t ≠ t_j`, the eigenspace `V_t` lies in the span `W`
  of the frame, so the top cup of `Z_j` with the realization of `det V_t` vanishes.
* `schoenFactorPairing_ne_zero_at_tj`: `V_{t_j}` is disjoint from `W` (eigenspaces at distinct
  primitive powers are independent) and `m₀ + n = 2 dim Q`, so the top cup is nonzero on every
  nonzero element of `det V_{t_j}`.
* `schoenFactorTailPairing_supplied : Prop46.SchoenFactorTailPairing`.

The top-degree nondegeneracy used is `TorusWedgeCup.cupC_eq_zero_iff_wedge_eq_zero` (C7 makes the
complexified cup-wedge map a multiplicative linear equivalence), with the exterior-algebra
components of `WedgeComplementFrame`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The realization of complex wedges on a selected quotient is the complexified torus map of C7 at
`cupProductOf`. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1
(citation not checked against the text); `schoenRealize`, `f1575ExteriorCohomology`,
`torusCohomology_cupProductOf`. -/
public theorem schoenRealize_eq_torus (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (n : ℕ)
    (x : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)) :
    schoenRealize s j n x =
      f1575ExteriorCohomology (torusCohomology_cupProductOf (Q₀ s j).X) n x := by
  letI := (torusCohomology_cupProductOf (Q₀ s j).X).finite
  letI := (finiteBetti_of_torusCohomology (torusCohomology_cupProductOf (Q₀ s j).X)).finite n
  have key : ∀ y : ℂ ⊗[ℚ] ⋀[ℚ]^n (HQ (Q₀ s j).X 1),
      ((cupProductOf (Q₀ s j).X).cupWedgeMap n).baseChange ℂ y =
        HodgeBlocks.QHodgeStructure.complexificationCongr (V := ⋀[ℚ]^n (HQ (Q₀ s j).X 1))
          (W := HQ (Q₀ s j).X n)
          ((torusCohomology_cupProductOf (Q₀ s j).X).cupWedgeEquiv n) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul c v =>
      rw [LinearMap.baseChange_tmul, HodgeBlocks.QHodgeStructure.complexificationCongr_tmul,
        TorusCohomology.cupWedgeEquiv_apply]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  rw [schoenRealize, f1575ExteriorCohomology, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply]
  exact key _

/-- The signed unit `t_j` as an element of `ℤ/m` is the row's weight value `±1`.
Source: `schoenSignedUnit`. -/
public theorem schoenSignedUnit_coe (j : Fin markedOrderedComplementCount) :
    ((schoenSignedUnit j : (ZMod (order(j)))ˣ) : ZMod (order(j))) =
      if 0 ≤ expansion.weight (row(j)).val then -1 else 1 := by
  rw [schoenSignedUnit]
  split_ifs <;> simp

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The degree equation of P-2 holds on every fibre and copy: `rank` is even, so
`m₀ + 2 ⌊rank / 2⌋ = (φ(m) − 1) · rank + rank = φ(m) · rank = 2 dim Q`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(`dim P_i = φ(m_i) h_i / 2`, `Z_i` of degree `(φ(m_i) − 1) h_i`, line 288);
`markedComplementQuotient_dim`, `marked_retained_rank_mod_two`. -/
public theorem factorTail_degree (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left := by
  have hd := markedComplementQuotient_dim s j
  have he := marked_retained_rank_mod_two s (row(j))
  have h3 : 3 ≤ order(j) := (OrderedSupplierRank.chart (row(j))).three_le
  have hφ : 0 < (order(j)).totient := Nat.totient_pos.mpr (by omega)
  have h2 : 2 * (rank s (row(j)) / 2) = rank s (row(j)) := by omega
  have hle := Nat.le_mul_of_pos_left (rank s (row(j))) hφ
  show ((order(j)).totient - 1) * rank s (row(j)) + 2 * (rank s (row(j)) / 2) =
    2 * TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left
  rw [hd, h2, Nat.sub_one_mul]
  omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Under the degree equation, the Schoen degree `2 ⌊rank / 2⌋` is positive.
Source: `markedComplementQuotient_dim`, `row_rank_pos`. -/
public theorem schoenDegree_pos (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left) :
    0 < 2 * (rank s (row(j)) / 2) := by
  have hd := markedComplementQuotient_dim s j
  have hr := row_rank_pos s j
  have h3 : 3 ≤ order(j) := (OrderedSupplierRank.chart (row(j))).three_le
  have hφ : 0 < (order(j)).totient := Nat.totient_pos.mpr (by omega)
  have hv2 : ((order(j)).totient - 1) * rank s (row(j)) + 2 * (rank s (row(j)) / 2) =
      (order(j)).totient * rank s (row(j)) := hv.trans hd
  rw [Nat.sub_one_mul] at hv2
  have hle := Nat.le_mul_of_pos_left (rank s (row(j))) hφ
  omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The per-factor pairing on a realized class is the cup, through the complexified torus map, of
the wedge of the canonical basis vectors with the class.
Source: `schoenFactorPairing`, `schoenFactorTail`, `schoenRealize_eq_torus`. -/
public theorem schoenFactorPairing_realize (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left)
    (v : ⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)) :
    schoenFactorPairing s j hv (schoenRealize s j _ v) =
      (cupProductOf (Q₀ s j).X).cupC hv
        (f1575ExteriorCohomology (torusCohomology_cupProductOf (Q₀ s j).X) (m₀ s j)
          (exteriorPower.ιMulti ℂ (m₀ s j)
            (fun i => ((canonicalSignedFrame.basis s j i : _) : ℂ ⊗[ℚ] HQ (Q₀ s j).X 1))))
        (f1575ExteriorCohomology (torusCohomology_cupProductOf (Q₀ s j).X) _ v) := by
  rw [schoenFactorPairing, schoenFactorTail, schoenRealize_eq_torus, schoenRealize_eq_torus]
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- For `t ≠ t_j`, the eigenspace `V_t` lies in the span of the canonical frame.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(the frame is a basis of `⊕_{t ≠ t_j} V_t`, line 288); `SignedFrame.basis`. -/
public theorem canonicalFrame_eigenspace_le (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (t : (ZMod (order(j)))ˣ)
    (ht : t ≠ schoenSignedUnit j) :
    (canonicalSignedFrame.action s j).eigenspace
        (canonicalSignedFrame.root j ^ (t : ZMod (order(j))).val) ≤
      ⨆ t : {t : (ZMod (order(j)))ˣ // (t : ZMod (order(j))) ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (canonicalSignedFrame.action s j).eigenspace
          (canonicalSignedFrame.root j ^ (t.val : ZMod (order(j))).val) := by
  have hne : (t : ZMod (order(j))) ≠
      (if 0 ≤ expansion.weight (row(j)).val then -1 else 1) := by
    intro h
    apply ht
    apply Units.ext
    rw [h, schoenSignedUnit_coe]
  exact le_iSup_of_le (⟨t, hne⟩ : {t : (ZMod (order(j)))ˣ // (t : ZMod (order(j))) ≠
    (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)}) le_rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-2, vanishing component.** For `t ≠ t_j`, the top cup of the factor tail `Z_j` of the
canonical frame vanishes on the realization of `det V_t`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310:
`v_{i,t} ∪ Z_i = 0` for `t ≠ t_i`); `TorusWedgeCup.cupC_basis_eq_zero_of_le`. -/
public theorem schoenFactorPairing_eq_zero_of_ne (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left)
    (t : (ZMod (order(j)))ˣ) (ht : t ≠ schoenSignedUnit j)
    (v : ⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1))
    (hv' : v ∈ schoenDetLine s j t) :
    schoenFactorPairing s j hv (schoenRealize s j _ v) = 0 := by
  have hx : v ∈ LinearMap.range (exteriorPower.map (2 * (rank s (row(j)) / 2))
      ((canonicalSignedFrame.action s j).eigenspace
        (canonicalSignedFrame.root j ^ (t : ZMod (order(j))).val)).subtype) := hv'
  rw [schoenFactorPairing_realize]
  exact TorusWedgeCup.cupC_basis_eq_zero_of_le (torusCohomology_cupProductOf (Q₀ s j).X) hv
    (schoenDegree_pos s j hv) _ (canonicalSignedFrame.basis s j) _
    (canonicalFrame_eigenspace_le s j t ht) v hx

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The span of the canonical frame is disjoint from the eigenspace `V_{t_j}`: eigenspaces at
distinct primitive powers of the root are independent.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (the eigenspaces `V_t`, lines 228-232); Mathlib
`Module.End.eigenspaces_iSupIndep`, `EigenspacePowerSum.pow_unit_val_injective`. -/
public theorem canonicalFrame_disjoint_tj (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    Disjoint
      (⨆ t : {t : (ZMod (order(j)))ˣ // (t : ZMod (order(j))) ≠
          (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
        (canonicalSignedFrame.action s j).eigenspace
          (canonicalSignedFrame.root j ^ (t.val : ZMod (order(j))).val))
      ((canonicalSignedFrame.action s j).eigenspace
        (canonicalSignedFrame.root j ^ (schoenSignedUnit j : ZMod (order(j))).val)) := by
  have hind : iSupIndep (fun t : (ZMod (order(j)))ˣ =>
      (canonicalSignedFrame.action s j).eigenspace
        (canonicalSignedFrame.root j ^ (t : ZMod (order(j))).val)) :=
    (Module.End.eigenspaces_iSupIndep _).comp
      (EigenspacePowerSum.pow_unit_val_injective (canonicalSignedFrame.primitive j))
  refine Disjoint.symm (Disjoint.mono_right ?_ (hind (schoenSignedUnit j)))
  refine iSup_le fun t' => le_iSup₂_of_le t'.val (fun h => t'.2 ?_) le_rfl
  rw [h, schoenSignedUnit_coe]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-2, nonvanishing component.** The top cup of the factor tail `Z_j` of the canonical frame is
nonzero on the realization of every nonzero element of `det V_{t_j}`. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 306-310); Birkenhake–Lange, Complex
Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 (citation not checked against the text);
`TorusWedgeCup.cupC_basis_ne_zero_of_disjoint`, `canonicalFrame_disjoint_tj`. -/
public theorem schoenFactorPairing_ne_zero_at_tj (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left)
    (v : ⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1))
    (hv' : v ∈ schoenDetLine s j (schoenSignedUnit j)) (hv0 : v ≠ 0) :
    schoenFactorPairing s j hv (schoenRealize s j _ v) ≠ 0 := by
  have hx : v ∈ LinearMap.range (exteriorPower.map (2 * (rank s (row(j)) / 2))
      ((canonicalSignedFrame.action s j).eigenspace
        (canonicalSignedFrame.root j ^ (schoenSignedUnit j : ZMod (order(j))).val)).subtype) :=
    hv'
  rw [schoenFactorPairing_realize]
  exact TorusWedgeCup.cupC_basis_ne_zero_of_disjoint (torusCohomology_cupProductOf (Q₀ s j).X)
    hv _ (canonicalSignedFrame.basis s j) _ (canonicalFrame_disjoint_tj s j) hv v hx hv0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-2.** For the canonical frame, the top cup of the factor tail
`Z_j` vanishes on `det V_t` for `t ≠ t_j` and is nonzero on every nonzero element of `det V_{t_j}`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step
3 (lines 306-310); unit P-2; `schoenFactorPairing_eq_zero_of_ne`,
`schoenFactorPairing_ne_zero_at_tj`. -/
public theorem schoenFactorTailPairing_supplied : SchoenFactorTailPairing := by
  intro s j hv
  exact ⟨fun t ht v hv' => schoenFactorPairing_eq_zero_of_ne s j hv t ht v hv',
    fun v hv' hv0 => schoenFactorPairing_ne_zero_at_tj s j hv v hv' hv0⟩

#print axioms schoenRealize_eq_torus
#print axioms schoenSignedUnit_coe
#print axioms factorTail_degree
#print axioms schoenDegree_pos
#print axioms schoenFactorPairing_realize
#print axioms canonicalFrame_eigenspace_le
#print axioms schoenFactorPairing_eq_zero_of_ne
#print axioms canonicalFrame_disjoint_tj
#print axioms schoenFactorPairing_ne_zero_at_tj
#print axioms schoenFactorTailPairing_supplied

end Prop46

end HodgeLean.Foundations.Program.G34Native
