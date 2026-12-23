module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootFactorImage

@[expose] public section

/-! # The actual root-coordinate map into the retained primitive factor -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {r : ℕ} (D : GaloisCurveCover PrintedReflectionGroup r)
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
  (hd : ∀ (h : PrintedReflectionGroup) ε,
    (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε))
local instance cellularFactorMapPeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance cellularFactorMapPeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- Root-coordinate extraction with additive characters as codomain.
Source: G34 v1.5, Proposition 7.1, the primitive reflection coordinate. -/
def printedRootAdditiveCharacters :
    hg_eqH1 printedParabolicRepresentation D.root →ₗ[ParabolicK]
      (hg2_H1 ℤ D.root →+ ParabolicK) where
  toFun c := (printedRootCharacter D.root c).toAddMonoidHom
  map_add' a b := by
    apply AddMonoidHom.ext
    intro z
    exact LinearMap.congr_fun (map_add (printedRootCharacter D.root) a b) z
  map_smul' a b := by
    apply AddMonoidHom.ext
    intro z
    exact LinearMap.congr_fun (map_smul (printedRootCharacter D.root) a b) z

/-- The original root character determines a unique class in the actual retained factor.
The map is obtained by inverting its existing normalized character inclusion on its range.
Source: G34 v1.5, Proposition 7.1; Birkenhake–Lange, §§5.3, 12.1–12.2. -/
def printedCellularFactorMap :
    hg_eqH1 printedParabolicRepresentation D.root →ₗ[ParabolicK]
      WithJ (HQ ((printedCurveFactor D).fiber D).X 1)
        ⟨((printedCurveFactor D).fiber D).W.J, ((printedCurveFactor D).fiber D).W.J_sq⟩ :=
  (LinearEquiv.ofInjective
    ((printedCurveFactor D).cellularKCharacters D F hv he ht)
    ((printedCurveFactor D).cellularKCharacters_injective D F hv he ht)).symm.toLinearMap.comp
      ((printedRootAdditiveCharacters D).codRestrict _
        (fun c => printedRootCharacter_mem_factorImage D F hv he ht hd c))

/-- The map has the literal original root character as its factor-character image.
Source: the inverse of the original normalized character inclusion on its range. -/
theorem printedCellularFactorMap_character
    (c : hg_eqH1 printedParabolicRepresentation D.root) :
    (printedCurveFactor D).cellularKCharacters D F hv he ht
      (printedCellularFactorMap D F hv he ht hd c) =
        printedRootAdditiveCharacters D c := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective
    ((printedCurveFactor D).cellularKCharacters D F hv he ht)
    ((printedCurveFactor D).cellularKCharacters_injective D F hv he ht)).apply_symm_apply _)

/-- The actual root-coordinate factor map is injective for every product-one tuple.
Source: G34 v1.5, Proposition 7.1; `printedRootCharacter_injective`. -/
theorem printedCellularFactorMap_injective (hp : (List.ofFn D.root).prod = 1) :
    Function.Injective (printedCellularFactorMap D F hv he ht hd) := by
  intro a b hab
  apply printedRootCharacter_injective D.root hp
  apply LinearMap.ext
  intro z
  have hh := congrArg ((printedCurveFactor D).cellularKCharacters D F hv he ht) hab
  rw [printedCellularFactorMap_character, printedCellularFactorMap_character] at hh
  exact congrArg (fun χ : hg2_H1 ℤ D.root →+ ParabolicK => χ z) hh

#print axioms printedRootAdditiveCharacters
#print axioms printedCellularFactorMap
#print axioms printedCellularFactorMap_character
#print axioms printedCellularFactorMap_injective
end HodgeLean.Foundations.Program.G34Native
