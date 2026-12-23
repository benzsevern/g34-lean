module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

@[expose] public section

/-!
# Joint satisfiability of unit L3 at the full-base Prym periods

The hypotheses of `dualRestriction_quotientIso` hold together at the family G1 uses: `L` the
compact-curve periods `fullBasePeriods`, `H` the Prym periods `periods`, and `e_b` the saturation
mark followed by the inclusion of the saturated sublattice. The transport law is
`saturationMark_transport`; injectivity holds because the mark is an additive equivalence and the
inclusion of a submodule is injective. The check then applies the L3 contract there.
Scope: implication from the three hypotheses `hcover`, `hmono`, `walks` of the family.
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymDualRestriction

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (numerator periods saturationMark saturationMark_transport)

/-- The Prym period fibre into the compact-curve period fibre: the saturation mark followed by
the inclusion of the saturated sublattice.
Source: `MarkedFullBasePrymTransport.saturationMark`. -/
def prymInclusion
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (periods hcover hmono walks).fiber b →+ (fullBasePeriods hcover hmono walks).fiber b :=
  (b63l_saturation (LinearMap.range (numerator hcover hmono walks b))).subtype.toAddMonoidHom.comp
    (saturationMark hcover hmono walks b).toAddMonoidHom

/-- Joint witness at the full-base Prym periods: the transport law and fibrewise injectivity of
`prymInclusion` hold together, and the L3 contract gives a flat fibrewise linear equivalence from
the quotient of `b2b_dualLocalSystem fullBasePeriods` by the kernels of restriction to
`b2b_dualLocalSystem periods`, sending the class of `φ` to `φ ∘ prymInclusion`.
Source: `saturationMark_transport`; G34 v1.5 (`weil-qsqrt3-v1.5.tex`),
§8.1, l.465–469 (the Prym local system of the family, checked against source). -/
theorem prymInclusion_joint
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    (∀ {b c : boundary_punctured 17} (γ : Path.Homotopic.Quotient b c)
        (x : (periods hcover hmono walks).fiber b),
      prymInclusion hcover hmono walks c ((periods hcover hmono walks).transport γ x) =
        (fullBasePeriods hcover hmono walks).transport γ (prymInclusion hcover hmono walks b x)) ∧
    (∀ b, Function.Injective (prymInclusion hcover hmono walks b)) :=
  ⟨fun γ x => saturationMark_transport hcover hmono walks γ x,
    fun b => Subtype.val_injective.comp (saturationMark hcover hmono walks b).injective⟩

/-- The L3 contract applied at the full-base Prym periods, the way G1 will.
Source: `LocalSystemDualRestriction.dualRestriction_quotientIso_contract` and `prymInclusion_joint`. -/
theorem prymInclusion_quotientIso
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    ∃ Ψ : ∀ b, ((b2b_dualLocalSystem (fullBasePeriods hcover hmono walks)).quotient
        (fun b => LinearMap.ker (dualRestriction _ _ (prymInclusion hcover hmono walks) b))
        (fun γ φ => dualRestriction_ker_transport _ _ (prymInclusion hcover hmono walks)
          (prymInclusion_joint hcover hmono walks).1 γ φ)).fiber b ≃ₗ[ℚ]
          b2b_dual ((periods hcover hmono walks).fiber b),
      (∀ b (φ : b2b_dual ((fullBasePeriods hcover hmono walks).fiber b))
          (x : (periods hcover hmono walks).fiber b),
        (Ψ b ((b2b_dualLocalSystem (fullBasePeriods hcover hmono walks)).quotientMk
          (fun b => LinearMap.ker (dualRestriction _ _ (prymInclusion hcover hmono walks) b))
          (fun γ φ => dualRestriction_ker_transport _ _ (prymInclusion hcover hmono walks)
            (prymInclusion_joint hcover hmono walks).1 γ φ) b φ)) x =
          φ (prymInclusion hcover hmono walks b x)) ∧
      ∀ {b b' : boundary_punctured 17} (γ : Path.Homotopic.Quotient b b') y,
        (b2b_dualLocalSystem (periods hcover hmono walks)).transport γ (Ψ b y) =
          Ψ b' (((b2b_dualLocalSystem (fullBasePeriods hcover hmono walks)).quotient
            (fun b => LinearMap.ker (dualRestriction _ _ (prymInclusion hcover hmono walks) b))
            (fun γ φ => dualRestriction_ker_transport _ _ (prymInclusion hcover hmono walks)
              (prymInclusion_joint hcover hmono walks).1 γ φ)).transport γ y) :=
  HodgeLean.Foundations.Library.LocalSystemDualRestriction.dualRestriction_quotientIso_contract
    _ _ _ (prymInclusion_joint hcover hmono walks).1 (prymInclusion_joint hcover hmono walks).2

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymDualRestriction
