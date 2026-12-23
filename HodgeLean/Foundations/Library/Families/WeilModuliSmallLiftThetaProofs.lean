module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaDescent
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrame

/-! # Proofs for theta type along small Weil lifts -/

open AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta

public theorem thetaTypeLocally_of_frame_lift_aux
    (liftFrame :
      ∀ {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
        {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
        (ψ : B →+* B₀), Function.Surjective ψ →
        RingHom.ker ψ ^ 2 = ⊥ → IsUnit ((N + 1 : ℕ) : B) →
        ∀ (u : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀),
          PolarisedAbelianScheme.IsPullback ψ u Y₀.toPolarisedAbelianScheme → Y₀.IsThetaAdapted δ e →
          ∃ Y : FramedPolarisedAbelianScheme g N n B,
            PolarisedAbelianScheme.IsPullback (RingHom.id B) u Y.toPolarisedAbelianScheme ∧
              Y.IsThetaAdapted δ e) :
    ThetaModuliSmooth.thetaTypeLocally_of_small_lift_target := by
  intro g N n δ _ T' T _ _ _ _ _ _ _ π hπ hsmall X' X c hc hX
  let π₀ : T' →+* T := π
  have hle : RingHom.ker π₀ ≤ IsLocalRing.maximalIdeal T' :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π₀)
  have hI2 : RingHom.ker π₀ ^ 2 = ⊥ := by
    rw [pow_two]
    exact le_bot_iff.mp (le_of_le_of_eq (Ideal.mul_mono_right hle) hsmall)
  exact WeilModuliSmallLiftThetaDescent.thetaTypeLocally_of_frame_lift_of_ker_sq_eq_bot
    δ (liftFrame δ) π₀ hπ hI2 X' X c hc hX

#print axioms thetaTypeLocally_of_frame_lift_aux

public theorem thetaAdaptedFrame_lift_of_sq_eq_bot_aux :
  ∀ {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀), Function.Surjective ψ →
    RingHom.ker ψ ^ 2 = ⊥ → IsUnit ((N + 1 : ℕ) : B) →
    ∀ (u : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀),
      PolarisedAbelianScheme.IsPullback ψ u Y₀.toPolarisedAbelianScheme → Y₀.IsThetaAdapted δ e →
      ∃ Y : FramedPolarisedAbelianScheme g N n B,
        PolarisedAbelianScheme.IsPullback (RingHom.id B) u Y.toPolarisedAbelianScheme ∧
          Y.IsThetaAdapted δ e := by
  intro g N n δ _ e B B₀ _ _ _ ψ hψ hsq hunit u Y₀ hpb hθ
  obtain ⟨F₀, _⟩ := hθ
  obtain ⟨op⟩ :=
    WeilModuliSmallLiftThetaFrame.exists_thetaOrbitOperators_of_sq_eq_bot e ψ hψ hsq hunit u Y₀ hpb F₀
  obtain ⟨s, _, hfixed, hb⟩ :=
    WeilModuliSmallLiftThetaFrame.exists_basisVector_of_reduced_thetaOrbit e ψ hψ hsq hunit u Y₀ hpb F₀ op
  exact WeilModuliSmallLiftThetaFrame.exists_adapted_of_thetaOrbit
    e u op.shift op.diagonal s hfixed op.commute_act hb

#print axioms thetaAdaptedFrame_lift_of_sq_eq_bot_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta
