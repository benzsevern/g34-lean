module

public import HodgeLean.Foundations.Program.G34Native.PrintedCellularFactorMap
public import HodgeLean.Foundations.Program.G34Native.PrintedFactorQuadraticDimension
public import HodgeLean.Foundations.Program.G34Native.PrintedNielsenParabolicDimension

@[expose] public section

/-! # The original primitive factor and the reflection local-system cohomology -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable (D : GaloisCurveCover PrintedReflectionGroup 20)
  (hD : g34h_Nielsen (fun i => printedMatrix (D.root i)))
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
  (hd : ∀ (h : PrintedReflectionGroup) ε,
    (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε))

/-- The actual primitive factor is identified with reflection-equivariant cellular H¹.
The underlying map is the inverse of the original root-coordinate factor map;
the dimension calculation establishes surjectivity of that specified map.
Source: G34 v1.5, Proposition 7.1 and Lemma 7.2; Brown, Ch. III, §5;
Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1–12.2. -/
def printedFactorCellularEquiv :
    WithJ (HQ ((printedCurveFactor D).fiber D).X 1)
      ⟨((printedCurveFactor D).fiber D).W.J, ((printedCurveFactor D).fiber D).W.J_sq⟩ ≃ₗ[ParabolicK]
        hg_eqH1 printedParabolicRepresentation D.root := by
  let hT := torusCohomology_cupProductOf ((printedCurveFactor D).fiber D).X
  letI := hT.finite
  exact (LinearEquiv.ofInjectiveOfFinrankEq (printedCellularFactorMap D F hv he ht hd)
    (printedCellularFactorMap_injective D F hv he ht hd (printedMatrix_nielsen hD).1)
    ((printedNielsen_cellular_finrank D.root hD).trans
      (printedCurveFactor_quadratic_finrank D hD).symm)).symm

/-- The inverse equivalence is the specified root-coordinate factor map.
Source: the construction of `printedFactorCellularEquiv`. -/
theorem printedFactorCellularEquiv_symm_apply
    (c : hg_eqH1 printedParabolicRepresentation D.root) :
    (printedFactorCellularEquiv D hD F hv he ht hd).symm c =
      printedCellularFactorMap D F hv he ht hd c := rfl

/-- The comparison retains the original normalized factor character and root functional.
Source: G34 v1.5, Proposition 7.1, the primitive reflection coordinate. -/
theorem printedFactorCellularEquiv_character
    (u : WithJ (HQ ((printedCurveFactor D).fiber D).X 1)
      ⟨((printedCurveFactor D).fiber D).W.J, ((printedCurveFactor D).fiber D).W.J_sq⟩) :
    printedRootAdditiveCharacters D (printedFactorCellularEquiv D hD F hv he ht hd u) =
      (printedCurveFactor D).cellularKCharacters D F hv he ht u := by
  have hchar := printedCellularFactorMap_character D F hv he ht hd
    (printedFactorCellularEquiv D hD F hv he ht hd u)
  rw [← printedFactorCellularEquiv_symm_apply D hD F hv he ht hd,
    LinearEquiv.symm_apply_apply] at hchar
  exact hchar.symm

#print axioms printedFactorCellularEquiv
#print axioms printedFactorCellularEquiv_symm_apply
#print axioms printedFactorCellularEquiv_character
end HodgeLean.Foundations.Program.G34Native
