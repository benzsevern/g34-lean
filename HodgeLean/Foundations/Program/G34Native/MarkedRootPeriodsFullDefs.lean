module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsDefs
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDescent

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program

/-- Conjugate a reference endomorphism along a chosen path, using the constant
path when the target is the reference.
Source: Hatcher, Algebraic Topology, §1.1 and `d1_LocalSystem.transport`. -/
def boundary_referenceEnd {B : Type*} [TopologicalSpace B] [PathConnectedSpace B]
    (L : d1_LocalSystem B) (b₀ : B) (A : Module.End ℚ (L.fiber b₀))
    (b : B) : Module.End ℚ (L.fiber b) := by
  classical
  let γ : Path b₀ b :=
    if h : b₀ = b then h ▸ Path.refl b₀ else PathConnectedSpace.somePath b₀ b
  let e := L.transport (Path.Homotopic.Quotient.mk γ)
  exact e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap

example {B : Type*} [TopologicalSpace B] [PathConnectedSpace B]
    (L : d1_LocalSystem B) (b₀ : B) (A : Module.End ℚ (L.fiber b₀))
    (b : B) (hb : b₀ ≠ b) (x : L.fiber b₀) :
    let e := L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ b))
    boundary_referenceEnd L b₀ A b (e x) = e (A x) := by
  simp [boundary_referenceEnd, hb]

/-- The product exponential cover supplies paths throughout the punctured polydisc.
Source: `boundary_cover_principalLift` and `Function.Surjective.pathConnectedSpace`. -/
def boundary_punctured_pathConnectedSpace (n : ℕ) : PathConnectedSpace (boundary_punctured n) :=
  (show Function.Surjective (boundary_cover n) from
    fun u ↦ ⟨boundary_principalLift u, boundary_cover_principalLift u⟩).pathConnectedSpace
      (boundary_cover n).continuous

example (n : ℕ) (b c : boundary_punctured n) : Nonempty (Path b c) := by
  letI := boundary_punctured_pathConnectedSpace n
  exact ⟨PathConnectedSpace.somePath b c⟩

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- Transport Unit 1's rational Prym action from the retained reference fibre.
Source: G34 v1.5, Lemma 3.3 and Lemma 8.2; `marked_slit_rational_operator`. -/
def marked_full_rational_operator
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (b : boundary_punctured 17) : Module.End ℚ (D.variation.L.fiber b) :=
  letI := boundary_punctured_pathConnectedSpace 17
  boundary_referenceEnd D.variation.L (boundary_cover 17 (fun _ ↦ D.reference))
    (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos) b

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (b : boundary_punctured 17) :
    letI := boundary_punctured_pathConnectedSpace 17
    marked_full_rational_operator D b =
      boundary_referenceEnd D.variation.L (boundary_cover 17 (fun _ ↦ D.reference))
        (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference))
          D.reference_pos) b :=
  rfl

end HodgeLean.Foundations.Program.G34Native
