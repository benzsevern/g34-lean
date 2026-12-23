module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLiftMumfordBundle
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLiftProofs

/-! # Order-preserving polarized lifts over a small complex extension

The local deformation input realizes the lift with its polarization line.
-/

public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLift

/-- The local deformation theory of a polarised abelian scheme with order action over a
square-zero complex extension gives a smooth proper lift with compatible multiplication, the
specified order generator, and a polarization line reducing to the given line.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021 revision), §2.2.4,
Cor. 2.2.4.8 and Prop. 2.2.4.9, via Grothendieck–Messing deformation theory. -/
theorem exists_pel_smallLift_with_polarisingLine
    (a b : ℤ) (hdisc : b ^ 2 + 4 * a < 0) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilModuli.WeilStructure (QuadraticAlgebra ℤ a b) star sig X) :
    let σ := Spec.map (CommRingCat.ofHom (π : T' →+* T))
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y)
      (hpb : IsPullback c X.f fY σ),
      Smooth fY ∧ IsProper fY ∧
      ∃ (G : RelativeGroupLaw T' fY)
        (_ : ∀ {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t X.f),
          (X.L.mul t P Q).1 ≫ c =
            (G.mul (t ≫ σ)
              ⟨P.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, Q.2]⟩).1)
        (j : Y ⟶ Y),
        j ≫ fY = fY ∧ w.act ⟨0, 1⟩ ≫ c = c ≫ j ∧
        ∃ LY : Y.Modules, Scheme.Modules.IsInvertible LY ∧
          Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol) :=
  exists_pel_smallLift_with_polarisingLine_aux a b hdisc T' T π hπ hres hsmall X w

#print axioms exists_pel_smallLift_with_polarisingLine

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLift
