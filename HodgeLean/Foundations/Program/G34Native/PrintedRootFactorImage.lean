module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootProjectorEquation
public import HodgeLean.Foundations.Program.G34Native.AttachedQuadraticCharacterRange
public import HodgeLean.Foundations.Program.G34Native.PrintedCurveFactor

@[expose] public section

/-! # The original root characters lie in the original primitive factor image -/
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
local instance rootFactorImagePeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance rootFactorImagePeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
include hd

/-- Every original root character lies in the exact quadratic character image of
the retained primitive factor. The original numerator and denominator are retained.
Source: G34 v1.5, Proposition 7.1; Birkenhake–Lange, §§5.3, 12.1–12.2. -/
theorem printedRootCharacter_mem_factorImage
    (c : hg_eqH1 printedParabolicRepresentation D.root) :
    (printedRootCharacter D.root c).toAddMonoidHom ∈
      LinearMap.range ((printedCurveFactor D).cellularKCharacters D F hv he ht) := by
  rw [(printedCurveFactor D).mem_cellularKCharacters_range_iff D F hv he ht hd]
  constructor
  · apply AddMonoidHom.ext
    intro z
    change (printedRootCharacter D.root c
      (cellularGroupRing D.root printedPrimitiveCoefficient z)).im =
        (printedPrimitiveDenominator : ℚ) • (printedRootCharacter D.root c z).im
    have h := congrArg QuadraticAlgebra.im (printedRootCharacter_projector D.root c z)
    simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, zero_add, mul_zero, add_zero,
      Rat.smul_def, smul_eq_mul, Rat.cast_id] using h
  · exact printedRootCharacter_quadratic D.root c

#print axioms printedRootCharacter_mem_factorImage
end HodgeLean.Foundations.Program.G34Native
