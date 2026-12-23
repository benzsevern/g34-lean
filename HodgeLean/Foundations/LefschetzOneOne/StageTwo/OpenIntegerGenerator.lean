module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameExtVanishing
public import HodgeLean.RealDefs.FundamentalClass.ConstantSection

@[expose] public section

/-! The literal integer generator agrees with restriction from the free terminal sheaf. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The terminal free sheaf comparison sends its generator to the literal constant integer one.
Source: Bredon, Sheaf Theory, III.1, free sheaves representing sections. -/
theorem terminalIntegerGenerator :
    Sheaf.freeAbelianSheafHomAddEquiv (⊤ : Opens (TopCat.of (ComplexPoint X)))
      ((sheafifyFunctor X).obj (constantIntegers X))
      (Sheaf.freeAbelianSheafTerminalIso isTerminalTop).hom =
        (toSheafify (site X) (constantIntegers X)).app (Opposite.op ⊤) ⟨1⟩ := by
  rw [Sheaf.freeAbelianSheafHomAddEquiv_apply]
  simp only [Sheaf.freeAbelianSheafGenerator, Sheaf.freeAbelianSheafTerminalIso,
    Functor.mapIso_hom, NatIso.ofComponents_hom_app]
  erw [HodgeLean.RealDefs.sheafifyMap_toSheafify_apply X]
  rfl

/-- The integer generator map is the free open inclusion followed by the terminal constant comparison.
Source: Bredon, Sheaf Theory, III.1, restriction of sections. -/
theorem integerOpenGenerator_eq (U : Opens (TopCat.of (ComplexPoint X))) :
    integerOpenGenerator U =
      (Sheaf.freeAbelianSheaf (site X)).map (homOfLE (le_top : U ≤ ⊤)) ≫
        (Sheaf.freeAbelianSheafTerminalIso isTerminalTop).hom := by
  apply (Sheaf.freeAbelianSheafHomAddEquiv U
    ((sheafifyFunctor X).obj (constantIntegers X))).injective
  rw [Sheaf.freeAbelianSheafHomAddEquiv_map_comp, terminalIntegerGenerator]
  change (Sheaf.freeAbelianSheafHomAddEquiv U _)
    ((Sheaf.freeAbelianSheafHomAddEquiv U _).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  exact NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
    (homOfLE (le_top : U ≤ ⊤)).op (⟨1⟩ : ULift ℤ)

#print axioms terminalIntegerGenerator
#print axioms integerOpenGenerator_eq
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
