module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineLiftProofs

/-! # Lifting an ample line over a small complex Artinian extension

The small-extension and abelian-scheme hypotheses give a marked smooth proper lift
carrying the prescribed ample line. At the identity action the two root conditions
in the mixed wedge range over the entire exterior square tensored with the small ideal. -/

public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRosati

universe u

/-- At the identity with both roots equal to one, all pure wedges with coefficients
in the small ideal are among the generators. -/
theorem mixedWedge_id_eq_top {k W I : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup I] [Module k I] :
    mixedWedge (I := I) (LinearMap.id : W →ₗ[k] W) 1 1 = ⊤ :=
  mixedWedge_id_eq_top_aux

#print axioms mixedWedge_id_eq_top

end HodgeLean.Foundations.Library.Families.AbelianDeformRosati

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

open AbelianDeformGluing (MarkedSmoothLift)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

/-- An ample invertible sheaf on an abelian scheme lifts on some marked smooth proper
deformation over a small complex Artinian extension. The conclusion chooses the lift.
Source: Lan, Arithmetic compactifications of PEL-type Shimura varieties (2021),
Prop. 2.2.4.4 and Cor. 2.2.4.5 (checked against the thesis revision); G34 v1.5 §2.1
(moduli setting). -/
theorem exists_line_lift_of_smallExtension
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f) :
    ∃ A : MarkedSmoothLift f (π : R' →+* R), IsProper A.g ∧
      ∃ L' : A.Y.Modules, Scheme.Modules.IsInvertible L' ∧
        Nonempty ((Scheme.Modules.pullback A.reduction).obj L' ≅ L) :=
  exists_line_lift_of_smallExtension_aux π hπ hres hsmall f G hcomm hA L hL hAmp

#print axioms exists_line_lift_of_smallExtension

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
