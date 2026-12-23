module

public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs

@[expose] public section

/-! # Isomorphism classes of analytic invertible modules

The quotient uses isomorphisms of the actual holomorphic module sheaves.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Analytic lines are identified precisely by module-sheaf isomorphisms.
Source: Hartshorne, Algebraic Geometry, III.4.5; Serre, GAGA, Théorème 3. -/
def analyticLineSetoid (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : Setoid (AnalyticLine X) where
  r L M := Nonempty (L.module ≅ M.module)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩,
    fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e ≪≫ f⟩⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L M : AnalyticLine X) (e : L.module ≅ M.module) :
    (analyticLineSetoid X).r L M := ⟨e⟩

/-- The set of analytic invertible modules up to actual module isomorphism.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
abbrev AnalyticLineClasses (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] := Quotient (analyticLineSetoid X)

/-- Send an analytic line to its module-isomorphism class.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
def analyticLineClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L : AnalyticLine X) : AnalyticLineClasses X :=
  Quotient.mk (analyticLineSetoid X) L

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L M : AnalyticLine X) :
    analyticLineClass X L = analyticLineClass X M ↔ Nonempty (L.module ≅ M.module) :=
  Quotient.eq

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : AnalyticLineClasses X :=
  analyticLineClass X (trivialAnalyticLine X)

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
