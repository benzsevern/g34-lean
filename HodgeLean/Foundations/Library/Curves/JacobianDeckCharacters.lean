module

public import HodgeLean.Foundations.Library.Curves.JacobianDeck

/-! # The inverse deck representation on period characters

`curveJacobian_h1 (ρ(g) χ) = curveJacobian_h1 χ ∘ g⁻¹_*`, pointwise on the period lattice. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Manifold
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj ContDiff
namespace HodgeLean.Foundations
open Program Program.G34Native
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
variable {G : Type} [Group G] [MulAction G C]
variable (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))

set_option maxHeartbeats 200000 in
/-- The inverse deck representation on rational `H¹` is precomposition with `g⁻¹_*` on the period
characters. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§1.2, 11.4
(citation not checked against the text); `curveJacobianRepresentation`, `curvePeriodCharacters`. -/
theorem curveJacobianRepresentation_h1_apply (g : G) (χ : HQ (curveJacobian C).X 1)
    (l : b3_periodLattice ℂ C) :
    curveJacobian_h1 C (curveJacobianRepresentation C ha g χ) l =
      curveJacobian_h1 C χ (b4_latticeAct ℂ g⁻¹ l) := by
  change curveJacobian_h1 C ((curveJacobian_h1 C).symm _) l = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms curveJacobianRepresentation_h1_apply

end HodgeLean.Foundations
