module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportTransport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Original punctured parametrizations of product point supports -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse concatenation map into the complement of the original
intersection of the two zero-coordinate supports. -/
def externalPointModelPair (n r : ℕ) :
    puncturedPair ℂ (n + r) ⟶
    TopPair.ofSubset (X := TopCat.of ((Fin n → ℂ) × (Fin r → ℂ)))
      (((ccm17_zeroSupport (TopCat.of (Fin n → ℂ)) n (ContinuousMap.id (Fin n → ℂ))).preimage
          (continuous_fst : Continuous (Prod.fst : (Fin n → ℂ) × (Fin r → ℂ) → (Fin n → ℂ))) ⊓
        (ccm17_zeroSupport (TopCat.of (Fin r → ℂ)) r (ContinuousMap.id (Fin r → ℂ))).preimage
          (continuous_snd : Continuous (Prod.snd : (Fin n → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))) :
            Closeds ((Fin n → ℂ) × (Fin r → ℂ))) : Set ((Fin n → ℂ) × (Fin r → ℂ)))ᶜ :=
  TopPair.ofSubsetHom (TopCat.ofHom ⟨(a3b5_appendCoordinatesEquiv n r).symm,
    (a3b5_appendCoordinatesEquiv n r).symm.continuous⟩) (by
    intro v hv h
    have hz : (a3b5_appendCoordinatesEquiv n r).symm v = 0 := Prod.ext h.1 h.2
    apply hv
    change v = 0
    have hh := congrArg (a3b5_appendCoordinatesEquiv n r) hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using hh)

end HodgeLean.Foundations.Motives
