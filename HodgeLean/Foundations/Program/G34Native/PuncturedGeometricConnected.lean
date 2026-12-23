module

public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover

@[expose] public section

/-! # Connectedness and monodromy of the retained punctured surface -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Finite G] {r : ℕ}
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Only finitely many points are removed from the retained compact surface.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8; the fibres are finite deck orbits. -/
theorem GaloisCurveCover.branch_preimage_finite (D : GaloisCurveCover G r) :
    (D.map ⁻¹' Set.range D.branch).Finite := by
  classical
  choose x hx using fun j => D.surjective (D.branch j)
  apply (Set.finite_range (fun p : Fin r × G => p.2 • x p.1)).subset
  rintro y ⟨j, hj⟩
  obtain ⟨g, hg⟩ := D.galois.2 (x j) y ((hx j).trans hj)
  exact ⟨(j, g), hg⟩

/-- Removing the branch fibres leaves the same surface path connected.
Source: Forster, Lectures on Riemann Surfaces, §5; connected surfaces minus finite sets. -/
theorem GaloisCurveCover.puncturedSurface_pathConnected (D : GaloisCurveCover G r)
    (x : D.puncturedSurface) : PathConnectedSpace D.puncturedSurface :=
  HurwitzPrymRexCover.pathConnectedSpace_compl ℂ (by simp) D.branch_preimage_finite x

/-- The actual monodromy homomorphism on the retained surface reaches every deck element.
Source: Hatcher, Algebraic Topology, §1.3, classification of connected covering spaces. -/
theorem GaloisCurveCover.puncturedMonodromy_surjective (D : GaloisCurveCover G r)
    (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y}) :
    Function.Surjective (D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x) := by
  letI := D.puncturedSurface_pathConnected x.1
  exact D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective x

/-- Any positive local rotation over a specified branch value is conjugate to the retained
local generator. This gives local conjugacy, with the conjugator allowed to depend on the branch.
Source: Miranda, Algebraic Curves and Riemann Surfaces, Ch. III, Proposition 3.1;
Forster, Lectures on Riemann Surfaces, §8. -/
theorem GaloisCurveCover.localRotation_conjugate (D : GaloisCurveCover G r)
    (j : Fin r) (x : D.C) (hx : D.map x = D.branch j) (k : G)
    (hk : b4_IsRotGen ℂ x k) : ∃ a : G, k = a * D.root j * a⁻¹ := by
  obtain ⟨z, hz, hrot⟩ := D.rotation j
  obtain ⟨a, ha⟩ := D.galois.2 z x (hz.trans hx.symm)
  refine ⟨a, b4_rotGen_unique (by simp) D.holomorphic_action x k _ hk ?_⟩
  rw [← ha]
  exact RiemannRochTop_rotGen_conjugate D.holomorphic_action z a (D.root j) hrot

#print axioms GaloisCurveCover.branch_preimage_finite
#print axioms GaloisCurveCover.puncturedSurface_pathConnected
#print axioms GaloisCurveCover.puncturedMonodromy_surjective
#print axioms GaloisCurveCover.localRotation_conjugate
end HodgeLean.Foundations.Program.G34Native
