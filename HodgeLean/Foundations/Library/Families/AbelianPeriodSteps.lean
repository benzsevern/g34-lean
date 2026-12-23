module

public import HodgeLean.Foundations.Library.Families.AbelianPeriodStepsProofs

/-! # Transport of marked abelian periods

These implications use preservation of rational degree-one periods to identify marked loops
and compare ordered degree-two evaluations. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.CupProductOfNatural
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families

/-- A continuous group homomorphism with the specified rational period evaluations
carries the parameterized lattice loop to the marked target loop.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and §1.3 (checked against source);
`loopPeriod_comp` for the Lean pullback comparison. -/
theorem map_abelianLatticeLoop_of_preservesPeriods
    {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : ComplexPoint X →* ComplexPoint Y) (hf : Continuous f)
    (a : abelianPeriodLattice X) (b : abelianPeriodLattice Y)
    (hperiod : ∀ x : HQ Y 1,
      abelianPeriod X (sheafPullbackLinear (TopCat.ofHom ⟨f, hf⟩) 1 x) a =
        abelianPeriod Y x b) (t : UnitAddCircle) :
    f (abelianLatticeLoop X a t) = abelianLatticeLoop Y b t :=
  AbelianPeriodStepsProofs.map_abelianLatticeLoop_of_preservesPeriods_aux f hf a b hperiod t

/-- Pullback preserves the ordered degree-two evaluation at the two specified periods.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.3.1 (checked against source);
`sheafPullback_cupWedgeMap` for the Lean pullback comparison. -/
theorem bh4_periodPair_sheafPullback_of_preservesPeriods
    {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y))
    (a b : abelianPeriodLattice X) (a' b' : abelianPeriodLattice Y)
    (ha : ∀ x : HQ Y 1, abelianPeriod X (sheafPullbackLinear f 1 x) a =
      abelianPeriod Y x a')
    (hb : ∀ x : HQ Y 1, abelianPeriod X (sheafPullbackLinear f 1 x) b =
      abelianPeriod Y x b') (c : HQ Y 2) :
    bh4_periodPair X a b (sheafPullbackLinear f 2 c) = bh4_periodPair Y a' b' c :=
  AbelianPeriodStepsProofs.bh4_periodPair_sheafPullback_of_preservesPeriods_aux f a b a' b' ha hb c

#print axioms map_abelianLatticeLoop_of_preservesPeriods
#print axioms bh4_periodPair_sheafPullback_of_preservesPeriods

end HodgeLean.Foundations.Library.Families
