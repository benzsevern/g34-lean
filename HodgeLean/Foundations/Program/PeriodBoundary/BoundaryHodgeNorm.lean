module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedPeriodControl
public import Mathlib.Algebra.DirectSum.Decomposition

@[expose] public section

/-!
# The polarized Hodge squared norm in arbitrary weight

The squared norm is the finite sum of the positive Hermitian squares of
the Hodge components. No boundary filtration or asymptotic estimate is
part of its definition.
-/

noncomputable section
open HodgeBlocks
open scoped TensorProduct DirectSum Classical

namespace HodgeLean.Foundations.Program

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}

/-- Canonical Hodge components, using the deposited internal direct sum.
Source: Schmid, Invent. Math. 22 (1973), §2, pp. 216--217, the abstract Hodge decomposition. -/
def boundary_hodgeComponents (M : QHodgeStructure n V) :
    (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] ⨁ pq, M.H pq := by
  classical
  letI : DirectSum.Decomposition M.H := M.isInternal.chooseDecomposition
  exact DirectSum.decomposeLinearEquiv M.H

/-- The positive Hermitian square on a single Hodge component.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278. -/
def boundary_hodgePieceNormSq {M : QHodgeStructure n V} (P : Polarisation M)
    (pq : ℤ × ℤ) (v : M.H pq) : ℝ :=
  (Iexp (pq.1 - pq.2) * P.form.baseChange ℂ (v : ℂ ⊗[ℚ] V)
    (sigmaQ V (v : ℂ ⊗[ℚ] V))).re

/-- The polarized squared Hodge norm on the whole complexification,
computed as a finite sum over its nonzero Hodge components.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278,
the orthogonal Hodge decomposition and its positive Hermitian metric. -/
def boundary_hodgeNormSq {M : QHodgeStructure n V} (P : Polarisation M)
    (x : ℂ ⊗[ℚ] V) : ℝ := by
  classical
  let d := boundary_hodgeComponents M x
  exact ∑ pq ∈ d.support, boundary_hodgePieceNormSq P pq (d pq)

#print axioms boundary_hodgeComponents
#print axioms boundary_hodgePieceNormSq
#print axioms boundary_hodgeNormSq

/-- A nonzero Hodge component has a strictly positive Hermitian square.
Components outside the weight are zero and therefore cannot occur here.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11), p. 217. -/
theorem boundary_hodgePieceNormSq_pos {M : QHodgeStructure n V}
    (P : Polarisation M) (pq : ℤ × ℤ) (v : M.H pq) (hv : v ≠ 0) :
    0 < boundary_hodgePieceNormSq P pq v := by
  have hv' : (v : ℂ ⊗[ℚ] V) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  have hw : pq.1 + pq.2 = n := by
    by_contra h
    exact hv' (((M.H pq).eq_bot_iff.mp (M.supported pq h)) v v.property)
  exact P.positive pq.1 pq.2 hw v v.property hv'

#print axioms boundary_hodgePieceNormSq_pos

/-- The full polarized squared Hodge norm is nonnegative in every weight.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), orthogonal
sum of the positive Hermitian forms on the Hodge pieces. -/
theorem boundary_hodgeNormSq_nonneg {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) :
    0 ≤ boundary_hodgeNormSq P x := by
  classical
  unfold boundary_hodgeNormSq
  apply Finset.sum_nonneg
  intro pq hpq
  exact (boundary_hodgePieceNormSq_pos P pq _ (DFinsupp.mem_support_iff.mp hpq)).le

#print axioms boundary_hodgeNormSq_nonneg

/-- Every nonzero vector has strictly positive polarized squared Hodge
norm, in every weight and on the whole rational complexification.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3). -/
theorem boundary_hodgeNormSq_pos {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) (hx : x ≠ 0) :
    0 < boundary_hodgeNormSq P x := by
  classical
  have hd : boundary_hodgeComponents M x ≠ 0 := by
    intro h
    apply hx
    apply (boundary_hodgeComponents M).injective
    simpa only [map_zero] using h
  unfold boundary_hodgeNormSq
  apply Finset.sum_pos
  · intro pq hpq
    exact boundary_hodgePieceNormSq_pos P pq _ (DFinsupp.mem_support_iff.mp hpq)
  · exact Finset.nonempty_iff_ne_empty.mpr
      (fun hs ↦ hd (DFinsupp.support_eq_empty.mp hs))

#print axioms boundary_hodgeNormSq_pos

/-- The squared Hodge norm of the zero vector is zero.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3). -/
theorem boundary_hodgeNormSq_zero {M : QHodgeStructure n V}
    (P : Polarisation M) : boundary_hodgeNormSq P 0 = 0 := by
  classical
  simp only [boundary_hodgeNormSq, map_zero, DFinsupp.support_zero, Finset.sum_empty]

#print axioms boundary_hodgeNormSq_zero

/-- A vector in one Hodge piece has just that canonical direct-sum
component. This retains the supplied Hodge decomposition and its indices.
Source: Schmid, Invent. Math. 22 (1973), §2, pp. 216--217. -/
theorem boundary_hodgeComponents_coe (M : QHodgeStructure n V)
    (pq : ℤ × ℤ) (v : M.H pq) :
    boundary_hodgeComponents M (v : ℂ ⊗[ℚ] V) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun rs ↦ M.H rs) pq v := by
  classical
  letI : DirectSum.Decomposition M.H := M.isInternal.chooseDecomposition
  exact DirectSum.decomposeLinearEquiv_apply_coe M.H pq v

#print axioms boundary_hodgeComponents_coe

/-- Summing the canonical Hodge components reconstructs the original
vector in the whole rational complexification.
Source: Schmid, Invent. Math. 22 (1973), §2, pp. 216--217. -/
theorem boundary_hodgeComponents_sum (M : QHodgeStructure n V)
    (x : ℂ ⊗[ℚ] V) :
    (∑ pq ∈ (boundary_hodgeComponents M x).support,
      (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V)) = x := by
  classical
  letI : DirectSum.Decomposition M.H := M.isInternal.chooseDecomposition
  exact DirectSum.sum_support_decompose M.H x

#print axioms boundary_hodgeComponents_sum

end HodgeLean.Foundations.Program
