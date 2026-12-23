module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftPolarisedOrderLift
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta
import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothProofs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric

/-! # Deformation inputs for lifting Weil pairs -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.WeilModuli

open ThetaModuliSmooth

theorem exists_polarised_smallLift_with_order_generator_aux
    (a b : ℤ) (hdisc : b ^ 2 + 4 * a < 0) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig X) :
    let σ := Spec.map (CommRingCat.ofHom (π : T' →+* T))
    ∃ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y),
      CategoryTheory.IsPullback c X.f fY σ ∧ Smooth fY ∧ IsProper fY ∧
      ∃ (LY : Y.Modules) (jY : Y ⟶ Y),
        Scheme.Modules.IsInvertible LY ∧
        Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol) ∧
        jY ≫ fY = fY ∧ w.act ⟨0, 1⟩ ≫ c = c ≫ jY := by
  obtain ⟨Y, fY, c, hpb, hs, hp, -, -, jY, hjY, hcomp, LY, hLY, e⟩ :=
    WeilModuliSmallLiftPolarisedOrderLift.exists_pel_smallLift_with_polarisingLine
      a b hdisc T' T π hπ hres hsmall X w
  exact ⟨Y, fY, c, hpb, hs, hp, LY, jY, hLY, e, hjY, hcomp⟩

theorem exists_symmetric_polarisedAbelianScheme_of_smallLift_aux
    {g d n : ℕ} (hn : 3 ≤ n)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of T')) (c : X.A ⟶ Y)
    (hpb : CategoryTheory.IsPullback c X.f fY (Spec.map (CommRingCat.ofHom (π : T' →+* T))))
    (hsmooth : Smooth fY) (hproper : IsProper fY)
    (LY : Y.Modules) (hLY : Scheme.Modules.IsInvertible LY)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj LY ≅ X.pol)) :
    ∃ (X' : PolarisedAbelianScheme g d n T') (e : Y ≅ X'.A),
      e.hom ≫ X'.f = fY ∧ Polarisation.IsSymmetric X'.f X'.L X'.pol ∧
      SatisfyingUniversalFamily.IsLocalPullbackHom
        (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X (c ≫ e.hom) := by
  exact WeilModuliSmallLiftSymmetric.exists_symmetric_polarisedAbelianScheme_of_smallLift_of_veryAmple
    (hC4b := ThetaModuliSmooth.closedImmersionBySections_of_small_lift_aux)
    hn T' T π hπ hsmall X hsym Y fY c hpb hsmooth hproper LY hLY hline

theorem exists_weilStructure_of_order_generator_smallLift_aux
    (a b : ℤ) {sig d n : ℕ}
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X' : PolarisedAbelianScheme (2 * sig) d n T')
    (X : PolarisedAbelianScheme (2 * sig) d n T)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig X)
    (c : X.A ⟶ X'.A)
    (hpb : SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (π : T' →+* T))) X' X c)
    (hsym : Polarisation.IsSymmetric X'.f X'.L X'.pol)
    (j' : X'.A ⟶ X'.A) (hjover : j' ≫ X'.f = X'.f)
    (hj : w.act ⟨0, 1⟩ ≫ c = c ≫ j') :
    ∃ w' : WeilStructure (QuadraticAlgebra ℤ a b) star sig X',
      ∀ x, w.act x ≫ c = c ≫ w'.act x := by
  have hcomparison := hpb
  obtain ⟨hc, hmul, -, -⟩ := hcomparison
  obtain ⟨i, hi⟩ :=
    WeilModuliSmallLiftStructure.exists_lifted_action a b π.toRingHom hπ hsmall
      w hc hmul j' hjover hj
  exact WeilModuliSmallLiftStructure.exists_structure_of_lifted_action π.toRingHom hπ hsmall
    w hpb hsym i hi
    (WeilModuliSmallLiftStructure.rosatiCompatible_of_lifted_action π.toRingHom hπ hsmall w hpb i hi)

theorem thetaTypeLocally_smallLift_holds_aux : thetaTypeLocally_of_small_lift_target := by
  exact WeilModuliSmallLiftTheta.thetaTypeLocally_of_frame_lift
    WeilModuliSmallLiftTheta.thetaAdaptedFrame_lift_of_sq_eq_bot

#print axioms exists_polarised_smallLift_with_order_generator_aux
#print axioms exists_symmetric_polarisedAbelianScheme_of_smallLift_aux
#print axioms exists_weilStructure_of_order_generator_smallLift_aux
#print axioms thetaTypeLocally_smallLift_holds_aux

end HodgeLean.Foundations.Library.Families.WeilModuli
