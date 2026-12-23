module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaProofs

/-! # Theta type along small Weil lifts

The descent step uses a lift of the adapted framing on a faithfully flat étale
cover. The frame comparison supplies that lift across a square-zero reduction.
-/

open AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta

/-- Theta type descends along a small lift given the adapted-frame comparison. Source: Grothendieck,
EGA IV₄, Publ. Math. IHÉS 32 (1967), Thm. 18.1.2 (citation not checked against the text); FLT port
at 6e837e75, `thetaTypeLocally_of_isThetaAdapted` and
`thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale` (checked against source). -/
public theorem thetaTypeLocally_of_frame_lift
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
    ThetaModuliSmooth.thetaTypeLocally_of_small_lift_target :=
  thetaTypeLocally_of_frame_lift_aux liftFrame

/-- An adapted frame on the reduction supplies an adapted framing of the given lift. Source:
Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (citation not
checked against the text); Lan, *Arithmetic compactifications of PEL-type Shimura varieties*
(revision 2021), Cor. 1.3.1.12 (citation not checked against the text). -/
public theorem thetaAdaptedFrame_lift_of_sq_eq_bot :
  ∀ {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀), Function.Surjective ψ →
    RingHom.ker ψ ^ 2 = ⊥ → IsUnit ((N + 1 : ℕ) : B) →
    ∀ (u : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀),
      PolarisedAbelianScheme.IsPullback ψ u Y₀.toPolarisedAbelianScheme → Y₀.IsThetaAdapted δ e →
      ∃ Y : FramedPolarisedAbelianScheme g N n B,
        PolarisedAbelianScheme.IsPullback (RingHom.id B) u Y.toPolarisedAbelianScheme ∧
          Y.IsThetaAdapted δ e :=
  thetaAdaptedFrame_lift_of_sq_eq_bot_aux

#print axioms thetaTypeLocally_of_frame_lift
#print axioms thetaAdaptedFrame_lift_of_sq_eq_bot

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta
