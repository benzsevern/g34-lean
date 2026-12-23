module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-! # The free covering on the retained punctured surface -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
variable {G : Type} [Group G] [Finite G] {r : ℕ}

/-- The actual complement of the branch values, with its inherited sphere topology.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8. -/
def GaloisCurveCover.puncturedBase (D : GaloisCurveCover G r) : Set (OnePoint ℂ) :=
  (Set.range D.branch)ᶜ

/-- The invariant complement of the branch fibres in the original surface.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8. -/
def GaloisCurveCover.puncturedSurface (D : GaloisCurveCover G r) : SubMulAction G D.C where
  carrier := D.map ⁻¹' D.puncturedBase
  smul_mem' g x hx := by
    change D.map (g • x) ∈ D.puncturedBase
    rw [D.galois.1 g x]
    exact hx

/-- Restriction of the original covering map to its unramified part.
Source: Forster, Lectures on Riemann Surfaces, §5. -/
def GaloisCurveCover.puncturedMap (D : GaloisCurveCover G r) :
    D.puncturedSurface → D.puncturedBase :=
  fun x => ⟨D.map x, x.2⟩

/-- The retained finite cover becomes a quotient covering map after removing the branch
fibres. Its source, projection and deck action are restrictions of the original data.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8; the free finite-action covering theorem. -/
theorem GaloisCurveCover.puncturedMap_isQuotientCoveringMap (D : GaloisCurveCover G r) :
    IsQuotientCoveringMap D.puncturedMap G := by
  have hcont : Continuous D.map := D.holomorphic_map.continuous
  have hopen : IsOpen D.puncturedBase := (Set.finite_range D.branch).isClosed.isOpen_compl
  letI : LocallyCompactSpace D.puncturedSurface :=
    (hopen.preimage hcont).locallyCompactSpace
  letI : ContinuousConstSMul G D.puncturedSurface := ⟨fun g =>
    ((D.holomorphic_action g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  letI : IsCancelSMul G D.puncturedSurface := by
    refine ⟨fun g h x he => ?_⟩
    have he' : g • (x : D.C) = h • (x : D.C) := congrArg Subtype.val he
    have hfix : (h⁻¹ * g) • (x : D.C) = x := by
      rw [mul_smul, he', inv_smul_smul]
    have hm : h⁻¹ * g ∈ MulAction.stabilizer G (x : D.C) := hfix
    rw [D.unramified_elsewhere x x.2] at hm
    exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)).symm
  have hq : IsQuotientMap D.map :=
    hcont.isClosedMap.isQuotientMap hcont D.surjective
  have hqr : IsQuotientMap D.puncturedMap := hq.restrictPreimage_isOpen hopen
  apply hqr.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro x y
  constructor
  · intro h
    obtain ⟨g, hg⟩ := D.galois.2 y x (congrArg Subtype.val h).symm
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact Subtype.ext (D.galois.1 g y)

#print axioms GaloisCurveCover.puncturedBase
#print axioms GaloisCurveCover.puncturedSurface
#print axioms GaloisCurveCover.puncturedMap
#print axioms GaloisCurveCover.puncturedMap_isQuotientCoveringMap
end HodgeLean.Foundations.Program.G34Native
