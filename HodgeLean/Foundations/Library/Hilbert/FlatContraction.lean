module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! # Flat quotients obtained by contraction

Checked: contracting a generic linear subspace gives a flat quotient over a
Dedekind domain. Open: constructing the geometric specialization for M1.
-/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert

/-- Contracting a subspace over a field produces a torsion-free quotient.
Source: scalar cancellation in a vector-space quotient; the algebraic contraction
construction in Nitsure, Construction of Hilbert and Quot Schemes, §5,
valuative-criterion proof of Theorem 5.2. -/
theorem contraction_quotient_torsionFree
    {R K M V : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (f : M →ₗ[R] V) (W : Submodule K V) :
    Module.IsTorsionFree R (M ⧸ (W.restrictScalars R).comap f) := by
  let L := (W.restrictScalars R).comap f
  apply (Module.isTorsionFree_iff_smul_eq_zero).mpr
  intro r x hx
  by_cases hr : r = 0
  · exact Or.inl hr
  apply Or.inr
  obtain ⟨a, rfl⟩ := L.mkQ_surjective x
  have ha : r • a ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (r • a) = 0
    rw [map_smul]
    exact hx
  have hmem : (algebraMap R K r) • f a ∈ W := by
    change f (r • a) ∈ W at ha
    rw [map_smul] at ha
    rw [algebraMap_smul]
    exact ha
  have hrK : algebraMap R K r ≠ 0 := by
    exact fun h => hr ((FaithfulSMul.algebraMap_injective R K) (by simpa only [map_zero] using h))
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  change f a ∈ W
  exact (W.smul_mem_iff hrK).mp hmem

/-- Over a Dedekind domain the contracted generic quotient is flat.
Source: contraction_quotient_torsionFree and Mathlib's Dedekind-domain
flatness criterion (Stacks Project, Tag 0AUW). -/
theorem contraction_quotient_flat
    {R K M V : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (f : M →ₗ[R] V) (W : Submodule K V) :
    Module.Flat R (M ⧸ (W.restrictScalars R).comap f) := by
  let := contraction_quotient_torsionFree f W
  infer_instance

#print axioms contraction_quotient_torsionFree
#print axioms contraction_quotient_flat
end HodgeLean.Foundations.Library.Hilbert
