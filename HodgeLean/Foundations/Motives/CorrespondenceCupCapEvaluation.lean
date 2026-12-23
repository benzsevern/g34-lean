module

public import HodgeLean.Foundations.Library.Singular.CupClasses
public import HodgeLean.Adapters.HolomorphicPeriodsCocycleProofs

@[expose] public section

/-! # Cup evaluation against the actual singular homology cap product
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On actual singular representatives, evaluating a cup product is
evaluating its right factor on the cap product by its left factor. -/
theorem singular_cup_cap_evaluation {R : Type} [Field R] (Y : TopCat.{0}) (p q : ℕ)
    (φ : Cocycle R (TopCat.toSSet.obj Y) p)
    (ψ : Cocycle R (TopCat.toSSet.obj Y) q)
    (z : LinearMap.ker ((SingularChainComplex R Y).sc (p + q)).g.hom) :
    cohomologyEquivDualHomology R Y (p + q)
      (Singular.cup Y rfl (Singular.cohomologyClass Y p φ)
        (Singular.cohomologyClass Y q ψ))
      (((SingularChainComplex R Y).sc (p + q)).moduleCatHomologyClass z) =
    cohomologyEquivDualHomology R Y q (Singular.cohomologyClass Y q ψ)
      (AlgebraicTopology.Simplicial.capHomologyMap R p q φ.1 φ.2
        (((SingularChainComplex R Y).sc (p + q)).moduleCatHomologyClass z)) := by
  let κ : Cocycle R (TopCat.toSSet.obj Y) (p + q) :=
    ⟨Singular.cupCochain Y p q φ.1 ψ.1, by
      change coboundary R (p + q) (Singular.cupCochain Y p q φ.1 ψ.1) = 0
      rw [Singular.coboundary_cupCochain,
        show coboundary R p φ.1 = 0 from φ.2,
        show coboundary R q ψ.1 = 0 from ψ.2]
      simp only [map_zero, LinearMap.zero_apply, LinearMap.zero_comp, smul_zero, add_zero]⟩
  rw [Singular.cup_classes Y p q φ ψ κ rfl,
    cohomologyEquivDualHomology_cohomologyClass]
  change κ.1 z.1 =
    cohomologyEquivDualHomology R Y q (Singular.cohomologyClass Y q ψ)
      ((ShortComplex.homologyMap (capShortComplexHom R p q φ.1 φ.2)).hom
        (((SingularChainComplex R Y).sc (p + q)).moduleCatHomologyClass z))
  have hcap := ShortComplex.moduleCatHomologyClass_naturality
    (capShortComplexHom R p q φ.1 φ.2) z
  erw [hcap, cohomologyEquivDualHomology_cohomologyClass]
  change Singular.cupCochain Y p q φ.1 ψ.1 z.1 =
    ψ.1 ((capShortComplexHom R p q φ.1 φ.2).τ₂.hom z.1)
  rw [capShortComplexHom_τ₂]
  rfl

/-- Cup and cap evaluation agrees on every singular homology class. -/
theorem singular_cup_cap_evaluation_homology {R : Type} [Field R]
    (Y : TopCat.{0}) (p q : ℕ)
    (φ : Cocycle R (TopCat.toSSet.obj Y) p)
    (ψ : Cocycle R (TopCat.toSSet.obj Y) q)
    (w : Homology R Y (p + q)) :
    cohomologyEquivDualHomology R Y (p + q)
      (Singular.cup Y rfl (Singular.cohomologyClass Y p φ)
        (Singular.cohomologyClass Y q ψ)) w =
    cohomologyEquivDualHomology R Y q (Singular.cohomologyClass Y q ψ)
      (AlgebraicTopology.Simplicial.capHomologyMap R p q φ.1 φ.2 w) := by
  obtain ⟨z, rfl⟩ := ShortComplex.moduleCatHomologyClass_surjective
    ((SingularChainComplex R Y).sc (p + q)) w
  exact singular_cup_cap_evaluation Y p q φ ψ z

#print axioms singular_cup_cap_evaluation_homology
#print axioms singular_cup_cap_evaluation
end HodgeLean.Foundations.Motives
