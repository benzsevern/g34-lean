module

public import HodgeLean.Foundations.Program.PrymTheoremAMarkedProofs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.SkeletonPrymDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Theorem A with the retained fibre isogenies supplied
Implication from based root monodromy, curve, certified jet,
codifferential, Proposition 4.6, fibre polarizations and a route input to Theorem A.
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

/-- The constructed marking preserves the action.
Source: `hg7g_rational_marking`, `b63gW_marking`. -/
theorem b63gW_marking_hJ (D : rf8_SharedFamily)
    (u₀ : D.atlas.π ⁻¹' {b63gP_basePoint})
    (hroot : ∀ i, D.atlas.hπ.fundamentalGroupToMulOpposite u₀ (b63gP_loops i) =
      MulOpposite.op (b4b_root i)) :
    ∀ x, b63gW_marking D u₀ hroot ((D.A b63gP_s₀).baseChange ℚ x) =
      b60_omega.baseChange ℚ (b63gW_marking D u₀ hroot x) :=
  b63gW_marking_hJ_aux D u₀ hroot

example := @b63gW_marking_hJ

/-- The constructed marking preserves the pairing.
Source: `hg7g_rational_marking`, `b63gW_marking`. -/
theorem b63gW_marking_hpair (D : rf8_SharedFamily)
    (u₀ : D.atlas.π ⁻¹' {b63gP_basePoint})
    (hroot : ∀ i, D.atlas.hπ.fundamentalGroupToMulOpposite u₀ (b63gP_loops i) =
      MulOpposite.op (b4b_root i)) :
    ∀ x y, b60_E.baseChange ℚ (b63gW_marking D u₀ hroot x)
      (b63gW_marking D u₀ hroot y) =
      (b63e_singularQ mr_base D.C D.hC (b6t_polydisc mr_base) (Subset.refl _)
        b63gP_s₀ (D.P b63gP_s₀) (D.Q b63gP_s₀)).baseChange ℚ x y :=
  b63gW_marking_hpair_aux D u₀ hroot

example := @b63gW_marking_hpair

end HodgeLean.Foundations.Program
