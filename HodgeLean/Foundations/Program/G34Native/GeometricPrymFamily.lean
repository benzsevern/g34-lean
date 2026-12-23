module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorComparisons
public import HodgeLean.Papers.G34Family

@[expose] public section

/-! # A geometric family mapping to the G34 numerical interface

The fibres are constructed from the retained covers. The integral and spectral count fields
are the Chevalley–Weil inputs still needed to instantiate this record at the printed family.
-/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native

/-- A family of actual sphere covers and their fixed primitive group-ring factors. The rank
and spectral counts concern subspaces of the periods of those covers. No independently chosen
abelian fibre is stored. A producer from the printed G34 setting must supply these count fields.
Source: G34 v1.5, Proposition 3.1, Definition 3.2, Lemma 3.3 and Section 9;
Frediani–Ghigi–Penegini, IMRN 2015, Theorem 2.10; Birkenhake–Lange, Ch. 12. -/
structure GeometricPrymFamily (G : Type) [Group G] [Fintype G]
    (matrix : G →* Matrix (Fin 6) (Fin 6) ℂ) where
  matrix_injective : Function.Injective matrix
  matrix_range : Set.range matrix = (g34h_G : Set (Matrix (Fin 6) (Fin 6) ℂ))
  S : Type
  base : S
  cover : S → GaloisCurveCover G 20
  factor : ∀ s, CurveFactorData (cover s)
  /-- The marked representation is the printed reflection representation. -/
  representation_mark : ∀ s, (Fin (factor s).degree → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)
  representation_action : ∀ s g v,
    representation_mark s ((factor s).representation g v) =
      Matrix.toLin' (matrix g) (representation_mark s v)
  coefficient_fixed : ∀ s, (factor s).coefficient = (factor base).coefficient
  denominator_fixed : ∀ s, (factor s).denominator = (factor base).denominator
  quadratic_fixed : ∀ s, (factor s).quadratic_coefficient = (factor base).quadratic_coefficient
  base_tuple : (fun i ↦ matrix ((cover base).root i)) = g34h_tuple skelg34_omega
  nielsen : ∀ s, g34h_Nielsen (fun i ↦ matrix ((cover s).root i))
  /-- The integral rank count for the saturated primitive period image. -/
  rank : ∀ s, Module.finrank ℤ ((factor s).lattice (cover s)) = 16
  /-- Chevalley–Weil on the negative quadratic eigenpiece of the period filtration. -/
  negative_count : ∀ s, Module.finrank ℂ ↥((factor s).filtration (cover s) ⊓
    Module.End.eigenspace (b2_cplxMap ((factor s).operator (cover s)))
      (-HodgeBlocks.WeilAction.omegaC 3)) = 4
  /-- Chevalley–Weil on the positive quadratic eigenpiece of the period filtration. -/
  positive_count : ∀ s, Module.finrank ℂ ↥((factor s).filtration (cover s) ⊓
    Module.End.eigenspace (b2_cplxMap ((factor s).operator (cover s)))
      (HodgeBlocks.WeilAction.omegaC 3)) = 4

variable {G : Type} [Group G] [Fintype G]
  {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix)

/-- The numerical family obtained from the constructed factors of the retained covers.
Source: G34 Proposition 3.1 and Lemma 3.3; `CurveFactorData.rank`, `.h10`, `.h01`. -/
def GeometricPrymFamily.toPrymFamily : g34h_PrymFamily where
  S := D.S
  base := D.base
  tuple s i := matrix ((D.cover s).root i)
  base_tuple := D.base_tuple
  tuple_nielsen := D.nielsen
  fiber s := (D.factor s).fiber (D.cover s)
  dim_eq s := by
    have hr := (D.factor s).rank (D.cover s)
    rw [D.rank s] at hr
    have hd : TopologicalSpace.dim ((D.factor s).fiber (D.cover s)).X.left = 8 := by omega
    rw [hd, g34h_multCW_of_nielsen _ (D.nielsen s)]
    norm_num
  hodge s := by
    have h10 := ((D.factor s).h10 (D.cover s)).trans (D.negative_count s)
    have h01 := ((D.factor s).h01 (D.cover s)).trans (D.positive_count s)
    left
    rw [h10, h01, g34h_multCW_of_nielsen _ (D.nielsen s),
      g34h_holoCW_of_nielsen _ (D.nielsen s)]
    norm_num
  nondegenerate s := (D.factor s).nondegenerate (D.cover s)
  rosati s := (D.factor s).rosati (D.cover s)
  positive s := (D.factor s).positive (D.cover s) _

/-- The numerical export retains the cover's constructed factor literally.
Source: the definition `GeometricPrymFamily.toPrymFamily`. -/
theorem GeometricPrymFamily.fiber_eq (s : D.S) :
    (D.toPrymFamily.fiber s) = (D.factor s).fiber (D.cover s) := rfl

/-- The exported fibre embeds into the Jacobian of its retained cover.
Source: Birkenhake–Lange, Ch. 12; `CurveFactorData.toJacobian_injective`. -/
theorem GeometricPrymFamily.fiber_embedding (s : D.S) :
    Function.Injective ((D.factor s).toJacobian (D.cover s) :
      ComplexPoint (D.toPrymFamily.fiber s).X → b3_Jacobian ℂ (D.cover s).C) :=
  (D.factor s).toJacobian_injective (D.cover s)

/-- H¹ of the numerical export is identified with the specified primitive projector image
on the rational periods of its actual cover.
Source: Birkenhake–Lange, Ch. 12; `CurveFactorData.h1Image`. -/
def GeometricPrymFamily.fiberH1 (s : D.S) : HQ (D.toPrymFamily.fiber s).X 1 ≃ₗ[ℚ]
    LinearMap.range (saturatedCharacterExtension
      (b4_groupEnd ℂ (C := (D.cover s).C) (D.factor s).coefficient)
      (D.factor s).denominator (D.factor s).projector_sq) :=
  (D.factor s).h1Image (D.cover s)

end HodgeLean.Foundations.Program.G34Native
