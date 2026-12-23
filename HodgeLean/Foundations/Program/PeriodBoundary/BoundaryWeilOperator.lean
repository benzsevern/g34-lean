module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHodgeNorm

@[expose] public section

/-!
# The Weil operator of the retained Hodge decomposition

The operator is constructed from the canonical Hodge components. Its
polarization pairing will identify the squared Hodge norm with Schmid's
formula (8.3), without a change of reference fibre or a new metric input.
-/

noncomputable section
open HodgeBlocks
open scoped TensorProduct DirectSum Classical

namespace HodgeLean.Foundations.Program

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}

/-- The Weil operator multiplies the (p,q) Hodge summand by i^(p-q).
Source: Schmid, Invent. Math. 22 (1973), §2 following (2.10), p. 217,
and the Hermitian form (8.3), p. 278. -/
def boundary_weilOperator (M : QHodgeStructure n V) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  (DirectSum.toModule ℂ (ℤ × ℤ) (ℂ ⊗[ℚ] V)
    (fun pq ↦ Iexp (pq.1 - pq.2) • (M.H pq).subtype)).comp
      (boundary_hodgeComponents M).toLinearMap

#print axioms boundary_weilOperator

/-- The constructed Weil operator has the prescribed eigenvalue on each
original Hodge summand.
Source: Schmid, Invent. Math. 22 (1973), §2 following (2.10), p. 217. -/
theorem boundary_weilOperator_component (M : QHodgeStructure n V)
    (pq : ℤ × ℤ) (v : M.H pq) :
    boundary_weilOperator M (v : ℂ ⊗[ℚ] V) =
      Iexp (pq.1 - pq.2) • (v : ℂ ⊗[ℚ] V) := by
  change DirectSum.toModule ℂ (ℤ × ℤ) (ℂ ⊗[ℚ] V)
    (fun rs ↦ Iexp (rs.1 - rs.2) • (M.H rs).subtype)
      (boundary_hodgeComponents M (v : ℂ ⊗[ℚ] V)) = _
  rw [boundary_hodgeComponents_coe, DirectSum.toModule_lof]
  rfl

#print axioms boundary_weilOperator_component

/-- Different Hodge pieces are Hermitian-orthogonal for the polarization
pairing with rational conjugation in its second argument.
Source: Schmid, Invent. Math. 22 (1973), (2.10), p. 217. -/
theorem boundary_hodgePiece_pairing_zero {M : QHodgeStructure n V}
    (P : Polarisation M) (pq rs : ℤ × ℤ) (h : rs ≠ pq)
    (x : M.H pq) (y : M.H rs) :
    P.form.baseChange ℂ (x : ℂ ⊗[ℚ] V) (sigmaQ V (y : ℂ ⊗[ℚ] V)) = 0 := by
  have hy : sigmaQ V (y : ℂ ⊗[ℚ] V) ∈ M.H (rs.2, rs.1) := by
    rw [← M.conj_symm rs.1 rs.2]
    exact Submodule.mem_map_of_mem y.property
  have hswap : (rs.2, rs.1) ≠ (pq.2, pq.1) := by
    intro he
    apply h
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  exact P.orthogonal pq.1 pq.2 rs.2 rs.1 hswap x x.property _ hy

#print axioms boundary_hodgePiece_pairing_zero

/-- The polarization pairing with the Weil operator is the sum of its
weighted diagonal Hodge-component pairings.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11) and (8.3). -/
theorem boundary_weil_pairing_diagonal {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) :
    P.form.baseChange ℂ (boundary_weilOperator M x) (sigmaQ V x) =
      ∑ pq ∈ (boundary_hodgeComponents M x).support,
        Iexp (pq.1 - pq.2) * P.form.baseChange ℂ
          (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V)
          (sigmaQ V (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V)) := by
  let d := boundary_hodgeComponents M x
  let s := d.support
  have hrec : (∑ pq ∈ s, (d pq : ℂ ⊗[ℚ] V)) = x :=
    boundary_hodgeComponents_sum M x
  have hw : boundary_weilOperator M x =
      ∑ pq ∈ s, Iexp (pq.1 - pq.2) • (d pq : ℂ ⊗[ℚ] V) := by
    calc
      boundary_weilOperator M x =
          boundary_weilOperator M (∑ pq ∈ s, (d pq : ℂ ⊗[ℚ] V)) :=
        congrArg _ hrec.symm
      _ = ∑ pq ∈ s, boundary_weilOperator M (d pq : ℂ ⊗[ℚ] V) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl (fun pq _ ↦ boundary_weilOperator_component M pq (d pq))
  have hc : sigmaQ V x = ∑ pq ∈ s, sigmaQ V (d pq : ℂ ⊗[ℚ] V) := by
    calc
      sigmaQ V x = sigmaQ V (∑ pq ∈ s, (d pq : ℂ ⊗[ℚ] V)) := congrArg _ hrec.symm
      _ = _ := map_sum _ _ _
  rw [hw, hc]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro pq hpq
  apply Finset.sum_eq_single pq
  · intro rs _ hrs
    rw [boundary_hodgePiece_pairing_zero P rs pq hrs.symm (d rs) (d pq), mul_zero]
  · intro hnot
    exact (hnot hpq).elim

#print axioms boundary_weil_pairing_diagonal

/-- The deposited squared Hodge norm is the real part of Schmid's Weil
polarization pairing, on the full complexification and in every weight.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278. -/
theorem boundary_hodgeNormSq_weil {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) :
    boundary_hodgeNormSq P x =
      (P.form.baseChange ℂ (boundary_weilOperator M x) (sigmaQ V x)).re := by
  unfold boundary_hodgeNormSq
  rw [boundary_weil_pairing_diagonal P x]
  simpa only [boundary_hodgePieceNormSq, Complex.reCLM_apply] using
    (map_sum Complex.reCLM (fun pq : ℤ × ℤ ↦ Iexp (pq.1 - pq.2) *
      P.form.baseChange ℂ (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V)
        (sigmaQ V (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V)))
          (boundary_hodgeComponents M x).support).symm

#print axioms boundary_hodgeNormSq_weil

/-- The diagonal Weil polarization pairing is real, in every weight.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11) and (8.3). -/
theorem boundary_weil_pairing_real {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) :
    (P.form.baseChange ℂ (boundary_weilOperator M x) (sigmaQ V x)).im = 0 := by
  change Complex.imCLM (P.form.baseChange ℂ (boundary_weilOperator M x) (sigmaQ V x)) = 0
  rw [boundary_weil_pairing_diagonal P x, map_sum]
  apply Finset.sum_eq_zero
  intro pq _
  by_cases hw : pq.1 + pq.2 = n
  · exact P.hermitian_real pq.1 pq.2 hw _ (boundary_hodgeComponents M x pq).property
  · have hz : (boundary_hodgeComponents M x pq : ℂ ⊗[ℚ] V) = 0 :=
      ((M.H pq).eq_bot_iff.mp (M.supported pq hw)) _
        (boundary_hodgeComponents M x pq).property
    simp only [hz, map_zero, LinearMap.zero_apply, mul_zero, Complex.imCLM_apply,
      Complex.zero_im]

#print axioms boundary_weil_pairing_real

/-- The full complex Weil polarization pairing on the diagonal is the
real squared Hodge norm, with no imaginary remainder.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278. -/
theorem boundary_weil_pairing_eq_normSq {M : QHodgeStructure n V}
    (P : Polarisation M) (x : ℂ ⊗[ℚ] V) :
    P.form.baseChange ℂ (boundary_weilOperator M x) (sigmaQ V x) =
      (boundary_hodgeNormSq P x : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using (boundary_hodgeNormSq_weil P x).symm
  · simpa only [Complex.ofReal_im] using boundary_weil_pairing_real P x

#print axioms boundary_weil_pairing_eq_normSq

end HodgeLean.Foundations.Program
