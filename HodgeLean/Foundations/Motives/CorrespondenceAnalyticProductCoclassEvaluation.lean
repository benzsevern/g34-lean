module

public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductCoclassEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedProductOrientation

@[expose] public section

/-! # Actual external point-cup evaluation in analytic product charts -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original normalized external point cup evaluates to one on every
analytic product chart class, retaining an arbitrary explicit normal degree. -/
theorem analyticProductChart_external_coclass_evaluation
    (n r s : ℕ) (hs : 2 * r = s)
    {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (hl : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω l l.source)
    (e : OpenPartialHomeomorph (M × (Fin r → ℂ)) (Fin (n + r) → ℂ))
    (he : ContMDiffOn (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
      𝓘(ℂ, Fin (n + r) → ℂ) ω e e.source)
    (x : M) (hx : x ∈ l.source) (hxe : (x, (0 : Fin r → ℂ)) ∈ e.source) :
    let V := TopCat.of (Fin r → ℂ)
    let S : Closeds M := ⟨{x}, isClosed_singleton⟩
    let T : Closeds V := ⟨{0}, isClosed_singleton⟩
    relativeCohomologyEquivDualHomology ℚ (pointComplementPair (x, (0 : Fin r → ℂ))) (2 * n + s)
      (relativeCohomologyMap ℚ (2 * n + s) (externalPointSupportPair (TopCat.of M) V x 0)
        (relativeExternalCup (TopCat.of M) V S T (2 * n) s
          (normalizedRelativeCoclass (localClassOfChart n l x hx) (localClassOfChart_ne_zero n l x hx))
          (hs ▸ normalizedPointCoclass r)))
      ((show 2 * (n + r) = 2 * n + s by omega) ▸ localClassOfChart (n + r) e (x, 0) hxe) = 1 := by
  subst s
  let V := TopCat.of (Fin r → ℂ)
  let S : Closeds M := ⟨{x}, isClosed_singleton⟩
  let T : Closeds V := ⟨{0}, isClosed_singleton⟩
  let Γ := relativeCohomologyMap ℚ (2 * n + 2 * r) (externalPointSupportPair (TopCat.of M) V x 0)
    (relativeExternalCup (TopCat.of M) V S T (2 * n) (2 * r)
      (normalizedRelativeCoclass (localClassOfChart n l x hx) (localClassOfChart_ne_zero n l x hx))
      (normalizedPointCoclass r))
  have ho := compressedProductChart_localClass_eq n r l hl e he x hx hxe
  have hp := congrArg (fun c : RelativeHomology ℚ (pointComplementPair (x, (0 : Fin r → ℂ))) (2 * (n + r)) =>
    relativeCohomologyEquivDualHomology ℚ _ (2 * n + 2 * r) Γ
      ((show 2 * (n + r) = 2 * n + 2 * r by ring) ▸ c)) ho
  exact hp.symm.trans (compressedProductChart_external_coclass_evaluation n r l x hx)

end HodgeLean.Foundations.Motives
