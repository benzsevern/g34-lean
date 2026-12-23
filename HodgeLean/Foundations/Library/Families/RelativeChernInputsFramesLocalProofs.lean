module

public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs
public import Mathlib.Topology.IsLocalHomeomorph
import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocal

/-! # The relative exponential over a continuous base map -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocal

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

theorem exists_local_fibreExp_localHomeomorph_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ)),
      IsLocalHomeomorph (fun p : U × (Fin r → ℂ) ↦
        pointInPullback A (fun b : U ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) := by
  obtain ⟨U, hb₀, r, frame, e, hzero, he⟩ :=
    RelativeTorusExponentialLocal.exists_local_fibreExp_zeroChart M A q hq hP b₀
  exact ⟨U, hb₀, r, frame,
    RelativeTorusExponentialLocal.fibreExp_isLocalHomeomorph_of_zeroChart A
      (fun b : U ↦ q b) (fun b ↦ hP b) frame e hzero he⟩

#print axioms exists_local_fibreExp_localHomeomorph_aux

end HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocal
