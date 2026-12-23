module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLiftProofs

/-! # Scalar normalization of lifted theta points -/

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLift

open WeilModuliSmallLiftThetaOrbitReduction

/-- A finite étale relative polarization stabilizer lifts the translation of a
reduced torsion theta point. Lifting the line isomorphism gives a theta lift, and
the kernel of theta reduction consists of principal scalars.
The relative inputs are the FLT port at `6e837e75`:
`GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer`
(closed representability of the translation stabilizer) and
`AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback`
(reduction of theta points compatible with their translation points). Formal étaleness
of the stabilizer enters through the infinitesimal lifting statement
`AlgebraicGeometry.Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine` (same port),
with uniqueness from the open diagonal and
`AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker`.
Source: Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
§1, pp. 289–290, for the theta extension of `H(L)` by the scalars (checked against source),
and pp. 297–298 for its representation on sections. -/
public theorem exists_thetaPt_lift_of_torsion_stabilizer {g d n : ℕ} {B B₀ : Type}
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
      ∀ θ₀ : ThetaPt Y.f Y.L Y.pol (𝟙 _), θ₀ ^ d = 1 → ∃ θ, r.theta θ = θ₀ :=
  exists_thetaPt_lift_of_torsion_stabilizer_aux ψ hψ hsq X Y hpb hfinite

/-- When the fibrewise section dimension is invertible, the relative polarization
stabilizer is finite étale. Lan's *Arithmetic Compactifications of PEL-Type Shimura
Varieties* also identifies the polarization isogeny in Remark 1.3.2.17.
Source: Lan, *Arithmetic Compactifications* (2021 revision), §1.3.1, Corollary 1.3.1.12. -/
public theorem isFinite_etale_relative_polarisation_stabilizer {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A)
    (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    IsFinite (i ≫ X.f) ∧ Etale (i ≫ X.f) :=
  isFinite_etale_relative_polarisation_stabilizer_aux X hd i hi hrep

/-- A lift of a degree-torsion element has a unique normalization when the reduction
kernel is given by central principal scalars and the degree is invertible.
The principal-unit roots come from
`WeilModuliSmallLiftThetaOrbitReduction.existsUnique_pow_eq_of_thetaScalarKernel`. -/
public theorem existsUnique_lift_pow_eq_one_of_scalarKernel {B B₀ G G₀ : Type}
    [CommRing B] [CommRing B₀] [Group G] [Group G₀] (ψ : B →+* B₀)
    (hsq : RingHom.ker ψ ^ 2 = ⊥) (d : ℕ) (hd : IsUnit (d : B))
    (q : G →* G₀) (s : Bˣ →* G) (hs : Function.Injective s)
    (hcomm : ∀ c a, Commute (s c) a) (hscalar : ∀ c : Bˣ, ψ (c : B) = 1 → q (s c) = 1)
    (hker : ∀ a, q a = 1 → ∃ c : Bˣ, ψ (c : B) = 1 ∧ s c = a)
    (a₀ : G₀) (ha₀ : a₀ ^ d = 1) (x : G) (hx : q x = a₀) :
    ∃! a : G, q a = a₀ ∧ a ^ d = 1 := by
  have hxpow : q (x ^ d) = 1 := by rw [map_pow, hx, ha₀]
  obtain ⟨c, hc, hcx⟩ := hker (x ^ d) hxpow
  obtain ⟨u, ⟨hu, hup⟩, _⟩ := existsUnique_pow_eq_of_thetaScalarKernel ψ hsq d hd c hc
  let a := s (u⁻¹) * x
  have haq : q a = a₀ := by
    change q (s (u⁻¹) * x) = a₀
    rw [map_mul, map_inv s, map_inv q, hscalar u hu, inv_one, one_mul, hx]
  have hap : a ^ d = 1 := by
    change (s (u⁻¹) * x) ^ d = 1
    rw [(hcomm u⁻¹ x).mul_pow, ← map_pow, inv_pow, hup, ← hcx,
      ← map_mul, inv_mul_cancel, map_one]
  refine ⟨a, ⟨haq, hap⟩, fun b ⟨hbq, hbp⟩ => ?_⟩
  have hdifference : q (b * a⁻¹) = 1 := by
    rw [map_mul, map_inv, hbq, haq, mul_inv_cancel]
  obtain ⟨v, hv, hvdiff⟩ := hker (b * a⁻¹) hdifference
  have hvba : s v * a = b := by rw [hvdiff, mul_assoc, inv_mul_cancel, mul_one]
  have hvpow : s (v ^ d) = s 1 := by
    calc
      s (v ^ d) = (s v * a) ^ d := by
        rw [(hcomm v a).mul_pow, hap, mul_one, map_pow]
      _ = s 1 := by rw [hvba, hbp, map_one]
  have hroot := existsUnique_pow_eq_of_thetaScalarKernel ψ hsq d hd 1
    (show ψ ((1 : Bˣ) : B) = 1 from map_one ψ)
  have hvone : v = 1 := hroot.unique ⟨hv, hs hvpow⟩
    ⟨map_one ψ, one_pow d⟩
  rw [hvone, map_one, one_mul] at hvba
  exact hvba.symm

#print axioms exists_thetaPt_lift_of_torsion_stabilizer
#print axioms existsUnique_lift_pow_eq_one_of_scalarKernel
#print axioms isFinite_etale_relative_polarisation_stabilizer

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaTorsionLift
