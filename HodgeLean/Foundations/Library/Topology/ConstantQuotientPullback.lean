module

public import HodgeLean.Foundations.Library.Topology.ConstantQuotientPullbackProofs

/-! # Pullback of the boundary of a sheaf extension with constant integer quotient

Implication from a lift to the pushed-forward singular cochains and its signed
differential to the singular pullback of the degree-two boundary.
-/

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Topology.RationalSheafComparison

/-- A lift into the pushed-forward degree-one cochains identifies the class of
its negative differential with the singular pullback of the compared boundary.
The contractible-open basis is required on the space carrying the extension.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), III.1, Theorem 1.1
(checked against source in the comparison supplier), and Weibel,
*An Introduction to Homological Algebra* (1994), §3.4 (citation not checked against the text). -/
theorem singularClass_eq_pullback_boundary_of_lift
    {T X : TopCat.{0}} [T2Space T] [ParacompactSpace T]
    [T2Space X] [∀ U : Opens X, ParacompactSpace U]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (p : T ⟶ X) {M : TopCat.Sheaf AddCommGrpCat X}
    (f : (singularZeroQuotientSequence X).X₃ ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (a : (SingularCochainComplex ℚ T).cycles 2)
    (m : M ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat p).obj (singularCochainSheaf ℚ T 1))
    (hm : f ≫ m = singularQuotientToOne X ≫ singularCochainSheafPullback ℚ p 1)
    (hd : m ≫ (TopCat.Sheaf.pushforward AddCommGrpCat p).map
        ((singularCochainSheafComplex ℚ T).d 1 2) =
      g ≫ (-((integerHomIso X).inv.app
        ((TopCat.Sheaf.pushforward AddCommGrpCat p).obj (singularCochainSheaf ℚ T 2)))
        ((singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a))))
    (v : Cohomology ℚ X 2)
    (hv : comparison X hX 2 v =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact X) 1 2 rfl
        (ShortComplex.ShortExact.extClass.{0} hS)) :
    (SingularCochainComplex ℚ T).homologyπ 2 a = cohomologyMap ℚ 2 p v :=
  singularClass_eq_pullback_boundary_of_lift_aux hX p f g hfg hS a m hm hd v hv

#print axioms singularClass_eq_pullback_boundary_of_lift

end HodgeLean.Topology.RationalSheafComparison
