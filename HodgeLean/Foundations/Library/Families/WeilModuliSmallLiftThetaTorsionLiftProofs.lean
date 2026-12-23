module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitReduction
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaPtLift
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerEtale
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparison

/-! # Geometric inputs for lifting torsion theta points -/

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLift

open WeilModuliSmallLiftThetaOrbitReduction

public theorem exists_thetaPt_lift_of_torsion_stabilizer_aux {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [IsNoetherianRing B] [CommRing B₀] (ψ : B →+* B₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y)
    (hfinite : ∀ {K : Scheme.{0}} (i : K ⟶ X.A), IsClosedImmersion i →
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
        (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) →
      IsFinite (i ≫ X.f) ∧ Etale (i ≫ X.f)) :
    ∃ (r : ThetaOrbitReduction ψ X Y) (s : Bˣ →* ThetaPt X.f X.L X.pol (𝟙 _)),
      (∀ c, s c = ThetaPt.ofScalar c) ∧ Function.Injective s ∧
      (∀ c θ, Commute (s c) θ) ∧
      (∀ θ, r.theta θ = 1 → ∃ c : Bˣ, ψ (c : B) = 1 ∧ s c = θ) ∧
      ∀ θ₀ : ThetaPt Y.f Y.L Y.pol (𝟙 _), θ₀ ^ d = 1 → ∃ θ, r.theta θ = θ₀ := by
  obtain ⟨r, s, hs, hinj, hcomm, hker, hsurj⟩ :=
    WeilModuliSmallLiftThetaPtLift.exists_lift_with_scalar_kernel ψ hψ hsq X Y hpb hfinite
  exact ⟨r, s, hs, hinj, hcomm, hker, fun θ₀ _ ↦ hsurj θ₀⟩

#print axioms exists_thetaPt_lift_of_torsion_stabilizer_aux

public theorem isFinite_etale_relative_polarisation_stabilizer_aux {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A)
    (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    IsFinite (i ≫ X.f) ∧ Etale (i ≫ X.f) := by
  obtain ⟨htorsion, hunramified, hlift⟩ :=
    RelativeAbelianStabilizerComparison.stabilizer_torsion_and_formal_lifting X hd i hi hrep
  exact WeilModuliSmallLiftStabilizerEtale.isFinite_etale_of_stabilizer_torsion X hd i hi hrep
    (fun t x ↦ htorsion t x) hunramified hlift

#print axioms isFinite_etale_relative_polarisation_stabilizer_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLift
