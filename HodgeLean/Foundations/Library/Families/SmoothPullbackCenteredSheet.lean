module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheetProofs

/-! # Section-centered sheets in relative étale coordinates

A relative étale chart and a continuous section give a sheet after restricting to an open
base window. Its fibre coordinates are the regular coordinate values recentered along the
section.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Topology
open HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- A relative étale sheet can be recentered at every section point over a base window.
Source: Relative exponential charts along the zero section, §4.
G34 v1.5, §2.1 gives the universal family used in the application (checked against the TeX). -/
theorem exists_centeredEtaleSheet_atSection
    {B : Type} [TopologicalSpace B] {X M : Over (Spec ↧ℂ)}
    (p : X ⟶ M) (q : B → ComplexPoint M) (hq : Continuous q)
    (s : B → ComplexPoint X) (hs : Continuous s)
    (hsp : ∀ b, Point.map p (s b) = q b)
    (W : M.left.Opens) (V : X.left.Opens) {r : ℕ}
    (coord : Fin r → Γ(X.left, V)) (hcoord : IsEtaleCoordinateChart p W V coord)
    (b₀ : B) (h₀ : s b₀ ∈ Point.overOpen V) :
    ∃ (U : TopologicalSpace.Opens B) (_ : b₀ ∈ U)
      (e : OpenPartialHomeomorph (AnalyticPullback p (fun b : U ↦ q b))
        (U × (Fin r → ℂ))),
      (∀ b : U, (⟨(b, s b), hsp b⟩ : AnalyticPullback p (fun t : U ↦ q t)) ∈ e.source) ∧
      ∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
        e y = (y.1.1, fun i ↦
          Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (s y.1.1)) :=
  exists_centeredEtaleSheet_atSection_aux p q hq s hs hsp W V coord hcoord b₀ h₀

#print axioms exists_centeredEtaleSheet_atSection

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
