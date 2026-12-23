module

public import HodgeLean.Foundations.Program.PrymFamilySharedProofs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.SkeletonPrymDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Prym family from shared geometry
Implication from retained geometry to a named family with identical geometric fibres;
from based marking data to stage-P marking; and from the remaining G32 inputs to Theorem A.
The period-map statement retains H7, isogeny, curve, jet and codifferential inputs.
-/
noncomputable section
open Set Manifold Filter Topology HodgeLean.Papers
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.RealDefs
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic HodgeLean.Adapters TopologicalSpace
open scoped ContDiff TensorProduct
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

/-- Stage-P marking from based monodromy on the retained cover.
Source: `b63gP_IsMarked`, `rf8_filling_stabilizers`; G32 v0.16, Lemma 3.6. -/
theorem b63gR_marked (R : rf8_SharedFamily)
    (u₀ : R.atlas.π ⁻¹' {b63gP_basePoint})
    (hroot : ∀ i, R.atlas.hπ.fundamentalGroupToMulOpposite u₀ (b63gP_loops i) =
      MulOpposite.op (b4b_root i)) :
    b63gP_IsMarked (b63gR_family R) ∧ Nonempty (b63gR_family R).S :=
  b63gR_marked_aux R u₀ hroot

example := @b63gR_marked

/-- The identity indexing compares the exact retained fibres.
Source: `b63gR_family`; stage-P constructor. -/
theorem b63gR_compare (R : rf8_SharedFamily) :
    ∀ t : b6t_polydisc mr_base,
      (b63gR_family R).tuple ((Equiv.refl _) t) = b63g5_tuple ∧
      (b63gR_family R).fiber ((Equiv.refl _) t) = b63g5_fiber mr_base R.C R.hC (b6t_polydisc mr_base) (Subset.refl _)
      R.hG mr_base_mem_chart R.atlas.f R.atlas.hf R.atlas.hsurj R.hk
      R.Q₀ R.hQ₀ R.Q R.hQ R.P R.hP b63gP_s₀ (b63gR_basis R) t :=
  b63gR_compare_aux R

example := @b63gR_compare

/-- The retained fibre supplies the index in the period-map isogeny field.
This check uses the existing period-domain statement and the geometric isogeny input. -/
example (R : rf8_SharedFamily)
    (m : (ℚ ⊗[ℤ] b63l_parameterLattice mr_base R.C R.hC (b6t_polydisc mr_base)
      (Subset.refl _) b63gP_s₀) ≃ₗ[ℚ] (ℚ ⊗[ℤ] b60_Lattice))
    (hJ : ∀ x, m ((R.A b63gP_s₀).baseChange ℚ x) = b60_omega.baseChange ℚ (m x))
    (hpol : ∀ x y, b60_E.baseChange ℚ (m x) (m y) =
      (b63e_singularQ mr_base R.C R.hC (b6t_polydisc mr_base) (Subset.refl _)
        b63gP_s₀ (R.P b63gP_s₀) (R.Q b63gP_s₀)).baseChange ℚ x y)
    (Fm : g32m_UniversalFamily)
    (hisog : ∀ (t : b6t_polydisc mr_base)
      (hm : b64i_period R b63gP_s₀ m t.val ∈ g32m_Domain),
      g32t_KIsog (b63g5_fiber mr_base R.C R.hC (b6t_polydisc mr_base) (Subset.refl _)
        R.hG mr_base_mem_chart R.atlas.f R.atlas.hf R.atlas.hsurj R.hk
        R.Q₀ R.hQ₀ R.Q R.hQ R.P R.hP b63gP_s₀ (b63gR_basis R) t) (Fm.univ ⟨b64i_period R b63gP_s₀ m t.val, hm⟩))
 :
    ∀ t (ht : t ∈ b6t_polydisc mr_base),
      ∃ u : (b63gR_family R).S,
        g32t_KIsog ((b63gR_family R).fiber u)
          (Fm.univ ⟨b64i_period R b63gP_s₀ m t,
            (b64i_chart R b63gP_s₀ m hJ hpol t ht).1⟩) := by
  intro t ht
  exact ⟨⟨t, ht⟩, hisog ⟨t, ht⟩ _⟩

end HodgeLean.Foundations.Program
