module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorComparisons
public import HodgeLean.Foundations.Program.G34Native.AttachedFactorCharacters
public import HodgeLean.Foundations.Program.G34Native.FactorProjectorCharacters

@[expose] public section

/-! # Pairing rows in the original saturated factor marking -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- The rational H¹ class of an integral row of the restricted intersection form,
using the factor's original period marking.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 5.3, 12.1. -/
def CurveFactorData.pairingColumn (x : B.lattice D) : HQ (B.fiber D).X 1 :=
  (B.h1 D).symm ((Int.castAddHom ℚ).comp
    (((B.intersection x).comp (B.lattice D).subtype).toAddMonoidHom))

/-- The row class has exactly its specified periods on the saturated lattice.
Source: Birkenhake–Lange, §§1.2, 12.1; the inverse period marking. -/
theorem CurveFactorData.pairingColumn_period (x y : B.lattice D) :
    B.h1 D (B.pairingColumn D x) y = (B.intersection x y : ℚ) := by
  exact congrArg (fun χ : B.lattice D →+ ℚ => χ y)
    ((B.h1 D).apply_symm_apply _)

/-- Self-adjointness cancels the original projector denominator when a row class
is evaluated on the supplied cellular periods.
Source: Birkenhake–Lange, §§5.3, 12.1; normalized orthogonal projection. -/
theorem CurveFactorData.pairingColumn_cellular
    (hadj : ∀ x y, B.intersection (b4_groupEnd ℂ B.coefficient x) y =
      B.intersection x (b4_groupEnd ℂ B.coefficient y))
    (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (x : B.lattice D) (z : hg2_H1 ℤ D.root) :
    B.toCellularCharacters D F hv he ht (B.pairingColumn D x) z =
      (B.intersection x (attachedPeriodEquiv D F hv he ht z) : ℚ) := by
  rw [B.toCellularCharacters_apply]
  unfold CurveFactorData.pairingColumn
  rw [LinearEquiv.apply_symm_apply]
  exact saturatedCharacterExtension_pairing_row _ _ B.projector_sq
    B.denominator_ne_zero B.intersection hadj x _

end HodgeLean.Foundations.Program.G34Native
