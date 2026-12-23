module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphicDefs
public import HodgeLean.Foundations.Program.LocalPeriodKernelMatricesDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => fullBasePeriods hcover hmono walks

/-- Local holomorphic frames of the Hodge bundle of the printed full-base family: on a simply
connected open neighbourhood inside the printed common window, finitely many holomorphic
`1`-forms `ω_k(b)` spanning `Ω¹(C_b)` at every `b`, whose periods over every flat section of the
period system are holomorphic in `b`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1; Voisin, *Hodge Theory I*, §10.1.2, Theorem 10.9 (holomorphy of the period map);
weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494: holomorphic lifted period map,
input to Schmid (4.12)); base as in Lemma 8.2 (§8.1, l. 475), normalised in `MarkedPaperBase`;
the statement covers the full Jacobian of `C_b`, which contains the paper's `A_σ`, as main's
ambient consumer requires. -/
def HasLocalHolomorphicPeriodForms : Prop :=
  ∀ c : boundary_punctured 17,
    ∃ (U : Set (boundary_punctured 17)) (hU : IsSimplyConnected U)
      (hc : c ∈ U), IsOpen U ∧ U ⊆ printedCommonWindow c ∧
      ∃ (g : ℕ) (ω : Fin g → ∀ b : boundary_punctured 17,
          b3_HolForm ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C),
        (∀ b ∈ U, Submodule.span ℂ (Set.range fun k ↦ ω k b) = ⊤) ∧
        ∀ k (v : (L).cFiber c),
          b2_IsHolomorphicOn (Fin 17 → ℂ)
            (fun b ↦ b3_cplxPeriod ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C
              (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ v b) (ω k b)) U

example (hforms : HasLocalHolomorphicPeriodForms hcover hmono walks)
    (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ IsOpen U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, hc, hUo, hsub, _⟩ := hforms c
  exact ⟨U, hc, hUo, hsub⟩

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodKernelMatrices
