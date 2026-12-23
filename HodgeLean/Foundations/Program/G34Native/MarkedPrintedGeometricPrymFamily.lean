module

public import HodgeLean.Foundations.Program.G34Native.GeometricPrymFamilyOfCovers
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverFamily

@[expose] public section

/-! # The printed Prym family through the downstream marked covers -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Primitive Jacobian factors of the marked printed covers, using the shared construction.
Source: G34 Proposition 3.1, Lemmas 3.3 and 9.1;
`geometricPrymFamilyOfCovers` and `markedPrintedCover_marking`. -/
def markedPrintedGeometricPrymFamily : GeometricPrymFamily PrintedReflectionGroup printedMatrix :=
  geometricPrymFamilyOfCovers markedPrintedCover markedPrintedCover_marking

/-- The new geometric family retains the new marked covers literally.
Source: the definitions of `markedPrintedGeometricPrymFamily` and `geometricPrymFamilyOfCovers`. -/
theorem markedPrintedGeometricPrymFamily_cover (s : PrintedCoverIndex) :
    markedPrintedGeometricPrymFamily.cover s = markedPrintedCover s := rfl

/-- The new family's factor is the common factor construction on its own cover.
Source: the definitions of `markedPrintedGeometricPrymFamily` and `geometricPrymFamilyOfCovers`. -/
theorem markedPrintedGeometricPrymFamily_factor (s : PrintedCoverIndex) :
    markedPrintedGeometricPrymFamily.factor s = printedCurveFactor (markedPrintedCover s) := rfl

/-- The based presentation on each cover of the new geometric family.
Source: `marked_cover_based_presentation`. -/
theorem markedPrintedGeometricPrymFamily_based_presentation (s : PrintedCoverIndex) :
    let D := markedPrintedGeometricPrymFamily.cover s
    ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
      (γ : Fin 20 → FundamentalGroup D.puncturedBase y),
      (List.ofFn γ).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin 20 → H),
        (List.ofFn v).reverse.prod = 1 →
          ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
      ∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
        MulOpposite.op (D.root j) :=
  marked_cover_based_presentation (by omega) printedMonodromy_nielsen
    printedMonodromy_nontrivial s

/-- The prescribed slit basis computes monodromy on the reference fibre of this family.
Source: `MarkedCoverFamily.reference_slit_presentation`; G34 v1.5, Appendix A. -/
theorem markedPrintedGeometricPrymFamily_slit_presentation :
    NielsenPeripheralCoverExport.Retains (markedPrintedGeometricPrymFamily.cover printedCoverBase)
      (fun b y γ ↦ MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y γ) :=
  MarkedCoverFamily.reference_slit_presentation

#print axioms markedPrintedGeometricPrymFamily_slit_presentation
#print axioms markedPrintedGeometricPrymFamily
#print axioms markedPrintedGeometricPrymFamily_cover
#print axioms markedPrintedGeometricPrymFamily_factor
#print axioms markedPrintedGeometricPrymFamily_based_presentation
end HodgeLean.Foundations.Program.G34Native
