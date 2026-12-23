module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedDegreePointLength
public import HodgeLean.Foundations.Program.SchoenCycleUnramifiedStalks

@[expose] public section

/-! # Exact multiplicity at actual unramified source points
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SingularCycles
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual source-stalk fibre quotient of an unramified morphism has
length one at every source point.
Source: Stacks Project, Tag 00UW; Mathlib, Algebra.FormallyUnramified.map_maximalIdeal. -/
theorem unramified_pointFibreLength_eq_one {X Z : Scheme} (f : X ⟶ Z)
    [FormallyUnramified f] [LocallyOfFiniteType f] (x : X) :
    pointFibreLength f x = 1 := by
  unfold pointFibreLength
  rw [HodgeLean.Foundations.Program.s2e_unramified_stalk_maximalIdeal f x]
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  infer_instance


/-- The original inverse-image stalk coefficient at an unramified source
point is exactly one, with its finite-length certificate retained.
Source: Stacks Project, Tag 00UW; Fulton, Intersection Theory, §1.7. -/
theorem unramified_genericMultiplicity_eq_one {X Z : Scheme} [IsNoetherian Z]
    (f : X ⟶ Z) [FormallyUnramified f] [LocallyOfFiniteType f]
    (z : Z) (y : (HodgeLean.Adapters.ccm3_inverseIdeal f z).subscheme)
    (hy : f ((HodgeLean.Adapters.ccm3_inverseIdeal f z).subschemeι y) = z)
    (hfin : HodgeLean.Adapters.ccm3_genericLength f z y < ⊤) :
    genericMultiplicity f z y hfin = 1 := by
  unfold genericMultiplicity
  rw [← pointFibreLength_eq_genericLength f z y hy, unramified_pointFibreLength_eq_one]
  rfl

#print axioms unramified_pointFibreLength_eq_one
#print axioms unramified_genericMultiplicity_eq_one
end HodgeLean.Foundations.Motives
