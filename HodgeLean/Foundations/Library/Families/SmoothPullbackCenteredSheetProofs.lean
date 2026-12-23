module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleSheets
import HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheetSupport

/-! # Proof target for the section-centered étale sheet -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Topology
open HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- Recenter a relative étale sheet along a continuous section over a base window. -/
theorem exists_centeredEtaleSheet_atSection_aux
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
          Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (s y.1.1)) := by
  obtain ⟨e, he₀, he⟩ := exists_topologicalSheet_of_etaleCoordinateChart p q hq W V coord hcoord
    ⟨(b₀, s b₀), hsp b₀⟩ h₀
  exact SmoothPullbackCenteredSheetSupport.exists_centeredPullbackSheet_of_sheet p q s hs hsp b₀
    (Point.overOpen V) (fun z i ↦ Point.evaluate V (coord i) z) e he₀ he

#print axioms exists_centeredEtaleSheet_atSection_aux

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
