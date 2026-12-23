module

public import HodgeLean.Foundations.Program.PrymFamilySharedDefs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.SkeletonPrymDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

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

theorem b63gR_marked_aux (R : rf8_SharedFamily)
    (u₀ : R.atlas.π ⁻¹' {b63gP_basePoint})
    (hroot : ∀ i, R.atlas.hπ.fundamentalGroupToMulOpposite u₀ (b63gP_loops i) =
      MulOpposite.op (b4b_root i)) :
    b63gP_IsMarked (b63gR_family R) ∧ Nonempty (b63gR_family R).S := by
  have hs := rf8_filling_stabilizers mr_base R.atlas.U R.C R.atlas.π R.atlas.hπ
    u₀.val R.atlas.f R.atlas.ι R.atlas.hι.injective R.atlas.hrange R.atlas.hequiv
  letI : FaithfulSMul b4b_Group R.C := hs.1
  have hγ : ∀ i, mr_IsLoop mr_base b63gP_basePoint i (b63gP_loops i) := fun i ↦
    (mr_loop_existsUnique mr_base b63gP_s₀.property b63gP_basePoint rfl i).exists.choose_spec
  have hrot := rf8_cover_roots mr_base b63gP_s₀.property b63gP_basePoint b63gP_loops hγ
    R.atlas.U R.atlas.π R.atlas.hπ u₀ hroot R.C R.atlas.f R.atlas.ι
    R.atlas.hact R.atlas.hf R.atlas.hgal R.atlas.hι.continuous
    R.atlas.hproj R.atlas.hequiv hs.2
  refine ⟨?_, ⟨b63gP_s₀⟩⟩
  exact ⟨R.atlas.U, inferInstance, inferInstance, inferInstance, R.atlas.π, R.atlas.hπ,
    u₀, hroot, R.C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, R.atlas.f, R.atlas.ι,
    R.atlas.hf, R.atlas.hsurj, R.atlas.hact, R.atlas.hgal, R.atlas.hι,
    R.atlas.hrange, R.atlas.hproj, R.atlas.hequiv, hs.2, hrot,
    R.fibreChart, R.fibreMan, R.hG, R.hk, R.Q₀, R.hQ₀, R.Q, R.hQ, R.P, R.hP,
    b63gR_basis R, Equiv.refl _, fun _ ↦ ⟨rfl, rfl⟩⟩

theorem b63gR_compare_aux (R : rf8_SharedFamily) :
    ∀ t : b6t_polydisc mr_base,
      (b63gR_family R).tuple ((Equiv.refl _) t) = b63g5_tuple ∧
      (b63gR_family R).fiber ((Equiv.refl _) t) = b63g5_fiber mr_base R.C R.hC (b6t_polydisc mr_base) (Subset.refl _)
      R.hG mr_base_mem_chart R.atlas.f R.atlas.hf R.atlas.hsurj R.hk
      R.Q₀ R.hQ₀ R.Q R.hQ R.P R.hP b63gP_s₀ (b63gR_basis R) t := by
  intro t
  exact ⟨rfl, rfl⟩

end HodgeLean.Foundations.Program
