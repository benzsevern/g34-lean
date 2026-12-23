module

public import HodgeLean.Foundations.Motives.CorrespondenceChartModelNormalizedPullback

@[expose] public section

/-! # External chart coclasses under the original first-factor parametrization -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The first chart parametrization pulls an external supported cup back to
the normalized point coclass externally multiplied by the original second class. -/
theorem normalizedChartExternalCup_first_model_pullback
    {M : Type} [TopologicalSpace M] [T1Space M]
    (n : ℕ) (e : OpenPartialHomeomorph M (Fin n → ℂ)) (x : M) (hx : x ∈ e.source)
    (Y : TopCat.{0}) (T : Closeds Y) (q : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Y)ᶜ) q) :
    let U := TopCat.of (Fin n → ℂ)
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let f := chartModelContinuousMap n e x hx
    let hp := congrArg (fun (A : Closeds U) =>
      A.preimage (continuous_fst : Continuous (Prod.fst : U × Y → U)) ⊓
        T.preimage (continuous_snd : Continuous (Prod.snd : U × Y → Y)))
      (chartModelPointSupport_preimage n e x hx)
    hc9kc_transport (Y := TopCat.of (U × Y)) (m := 2 * n + q) (n := 2 * n + q) hp rfl
      (relativeCohomologyMap ℚ (2 * n + q)
        (relativeExternalProductPairMap (TopCat.of M) U Y Y f (ContinuousMap.id Y) S T)
        (relativeExternalCup (TopCat.of M) Y S T (2 * n) q
          (normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx)) β)) =
    relativeExternalCup U Y (ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))) T
      (2 * n) q (normalizedPointCoclass n) β := by
  let U := TopCat.of (Fin n → ℂ)
  let S : Closeds M := ⟨{x}, isClosed_singleton⟩
  let f := chartModelContinuousMap n e x hx
  let A := ccm17_zeroSupport U n (ContinuousMap.id (Fin n → ℂ))
  let α := normalizedRelativeCoclass (localClassOfChart n e x hx) (localClassOfChart_ne_zero n e x hx)
  let hS := chartModelPointSupport_preimage n e x hx
  let hp := congrArg (fun (B : Closeds U) =>
    B.preimage (continuous_fst : Continuous (Prod.fst : U × Y → U)) ⊓
      T.preimage (continuous_snd : Continuous (Prod.snd : U × Y → Y))) hS
  have hi : relativeCohomologyMap ℚ q (ccm17_preimagePair Y Y (ContinuousMap.id Y) T) β = β := by
    change relativeCohomologyMap ℚ q (𝟙 (TopPair.ofSubset (T : Set Y)ᶜ)) β = β
    rw [relativeCohomologyMap_id, LinearMap.id_apply]
  have hn := relativeExternalCup_product_pullback (TopCat.of M) U Y Y f (ContinuousMap.id Y)
    S T (2 * n) q α β
  have ht := relativeExternalCup_transport_supports U Y (S.preimage f.continuous) A T T hS rfl
    (2 * n) q (relativeCohomologyMap ℚ (2 * n) (ccm17_preimagePair U (TopCat.of M) f S) α) β
  have hn' : relativeCohomologyMap ℚ (2 * n + q)
      (relativeExternalProductPairMap (TopCat.of M) U Y Y f (ContinuousMap.id Y) S T)
      (relativeExternalCup (TopCat.of M) Y S T (2 * n) q α β) =
      relativeExternalCup U Y (S.preimage f.continuous) T (2 * n) q
        (relativeCohomologyMap ℚ (2 * n) (ccm17_preimagePair U (TopCat.of M) f S) α) β := by
    rw [hi] at hn
    cases T
    exact hn
  have hα := normalizedChartCoclass_chartModel_preimage_pullback n e x hx
  exact (congrArg (fun a => hc9kc_transport (Y := TopCat.of (U × Y)) hp rfl a) hn').trans
    (ht.trans (congrArg (fun a => relativeExternalCup U Y A T (2 * n) q a β) hα))

end HodgeLean.Foundations.Motives
