module

public import HodgeLean.Foundations.Program.G34Native.FactorSaturatedPairingRows
public import HodgeLean.Foundations.Program.G34Native.FactorRationalDenominators

@[expose] public section

/-! # Pairing rows in the bundled curve factor -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
local instance : Module.Finite ℤ (B.lattice D) :=
  Module.Finite.of_injective (B.lattice D).subtype Subtype.val_injective
local instance : Module.Free ℤ (B.lattice D) := Module.Free.of_basis
  (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ D.C)) (B.lattice D)).2

/-- The inverse polarization on the retained curve-factor rows is the original
restricted intersection pairing.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§4.1–4.2, 5.3, 12.1. -/
theorem CurveFactorData.pairingColumn_polarization (x y : B.lattice D) :
    polarizationForm (η := (B.fiber D).pol)
      (torusCohomology_cupProductOf (B.fiber D).X) (B.nondegenerate D)
      (B.pairingColumn D x) (B.pairingColumn D y) = (B.intersection x y : ℚ) := by
  dsimp only [CurveFactorData.pairingColumn, CurveFactorData.h1, CurveFactorData.fiber]
  exact saturatedFactor_pairing_rows (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D) x y

/-- The original pairing rows form an additive map, with the H¹ marking fixed.
Source: Bourbaki, Algebra, Ch. IX, §1; bilinearity of the intersection form. -/
def CurveFactorData.pairingColumns : B.lattice D →+ HQ (B.fiber D).X 1 :=
  AddMonoidHom.mk' (B.pairingColumn D) (fun x y => by
    unfold CurveFactorData.pairingColumn
    rw [← map_add]
    congr 1
    ext z
    change (B.intersection ((x + y : B.lattice D) : b3_periodLattice ℂ D.C) z : ℚ) =
      (B.intersection x z : ℚ) + (B.intersection y z : ℚ)
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Int.cast_add])

end HodgeLean.Foundations.Program.G34Native
