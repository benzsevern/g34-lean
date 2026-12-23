module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAmbientSheetProofs

/-! # Ambient coordinates and multiplication in a centered étale sheet

The centered étale sheet and its regular evaluation identity give a finite analytic
description on a neighborhood of the chosen branch. For the unit of a relative abelian
scheme this gives a single ambient law that agrees with the scheme multiplication
over the open base window.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Topology TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory (toUnit)
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

open RelativeTorusExponential (pointInPullback)

/-- Evaluate any finite list of regular sections on the inverse of the selected centered
sheet by analytic functions of finitely many base evaluations, the section's coordinate values,
and the centered fibre coordinates.
Source: Relative exponential charts along the zero section, §2, unit 2.
G34 v1.5, §2.1 gives the universal family used in the application (checked against the TeX). -/
theorem exists_ambientEtaleSheet_coordinates
    {B : Type} [TopologicalSpace B] {X M : Over (Spec ↧ℂ)}
    (p : X ⟶ M) (q : B → ComplexPoint M) (hq : Continuous q)
    (s : B → ComplexPoint X) (hs : Continuous s)
    (hsp : ∀ b, Point.map p (s b) = q b)
    (W : M.left.Opens) (V : X.left.Opens) {r k : ℕ}
    (coord : Fin r → Γ(X.left, V)) (hcoord : IsEtaleCoordinateChart p W V coord)
    (sectionToEvaluate : Fin k → Γ(X.left, V))
    (U : Opens B) (b₀ : U)
    (e : OpenPartialHomeomorph (AnalyticPullback p (fun b : U ↦ q b)) (U × (Fin r → ℂ)))
    (hsection : ∀ b : U,
      (⟨(b, s b), hsp b⟩ : AnalyticPullback p (fun t : U ↦ q t)) ∈ e.source)
    (he : ∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦
        Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (s y.1.1))) :
    ∃ (W₀ : M.left.affineOpens) (_ : W₀.1 ≤ W) (m : ℕ)
      (coeff : Fin m → Γ(M.left, W₀.1))
      (U₀ : Opens U) (N : Opens ((Fin m → ℂ) × (Fin r → ℂ))) (ρ : ℝ)
      (F : ((Fin m → ℂ) × (Fin r → ℂ)) × (Fin r → ℂ) → (Fin k → ℂ)),
      let c : U → (Fin m → ℂ) × (Fin r → ℂ) := fun b ↦
        (fun i ↦ Point.evaluate W₀.1 (coeff i) (q b),
          fun i ↦ Point.evaluate V (coord i) (s b))
      (∀ b : U, q b ∈ Point.overOpen W₀.1) ∧ Continuous c ∧
      b₀ ∈ U₀ ∧ c b₀ ∈ N ∧ 0 < ρ ∧
      AnalyticOnNhd ℂ F ((N : Set _) ×ˢ Metric.ball 0 ρ) ∧
      ∀ b ∈ U₀, c b ∈ N ∧ ∀ v ∈ Metric.ball 0 ρ,
        (b, v) ∈ e.target ∧
        (e.symm (b, v)).1.2 ∈ Point.overOpen V ∧
        F (c b, v) = fun i ↦ Point.evaluate V (sectionToEvaluate i) (e.symm (b, v)).1.2 :=
  exists_ambientEtaleSheet_coordinates_aux p q hq s hs hsp W V coord hcoord sectionToEvaluate
    U b₀ e hsection he

/-- Express the actual relative multiplication in the selected centered sheet by an
analytic law with finitely many continuous complex parameters on a common product neighborhood.
Source: Relative exponential charts along the zero section, §2, unit 2.
G34 v1.5, §2.1 gives the universal family used in the application (checked against the TeX). -/
theorem exists_analytic_localMultiplication_in_etaleSheet
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (W : M.left.Opens) (V : A.total.left.Opens) {r : ℕ}
    (coord : Fin r → Γ(A.total.left, V))
    (hcoord : IsEtaleCoordinateChart (relTorus_totalProj M A) W V coord)
    (U : Opens B) (b₀ : U)
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b))
      (U × (Fin r → ℂ))) :
    letI : GrpObj A.total := A.group
    let unitPoint : U → AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b) :=
      fun b ↦ SmoothPullbackCharts.ofSection (fun t : U ↦ q t) b
        (toUnit (Over.mk (q b).left) ≫ η[A.total])
    (∀ b : U, unitPoint b ∈ e.source) →
    (∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦
        Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (unitPoint y.1.1).1.2)) →
    ∃ (U₀ : Opens U) (hb₀ : b₀ ∈ U₀),
      let q₀ : U₀ → ComplexPoint M := fun b ↦ q ((b : U) : B)
      ∃ (m : ℕ) (c : U₀ → (Fin m → ℂ)) (S : ℝ)
        (L : (Fin m → ℂ) × ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin r → ℂ))
        (e₀ : OpenPartialHomeomorph
          (AnalyticPullback (relTorus_totalProj M A) q₀) (U₀ × (Fin r → ℂ))),
        Continuous c ∧ 0 < S ∧
        AnalyticOnNhd ℂ L
          (Metric.ball (c ⟨b₀, hb₀⟩) S ×ˢ (Metric.ball 0 S ×ˢ Metric.ball 0 S)) ∧
        (∀ z ∈ e₀.source,
          let z' : AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b) :=
            ⟨((z.1.1 : U), z.1.2), z.2⟩
          z' ∈ e.source ∧ e z' = (((e₀ z).1 : U), (e₀ z).2)) ∧
        (∀ b, pointInPullback A q₀ b 1 ∈ e₀.source ∧
          e₀ (pointInPullback A q₀ b 1) = (b, 0)) ∧
        ∀ b, c b ∈ Metric.ball (c ⟨b₀, hb₀⟩) S →
          ∀ x ∈ Metric.ball (0 : Fin r → ℂ) S, ∀ y ∈ Metric.ball (0 : Fin r → ℂ) S,
            ∃ X Y : ComplexPoint (b1_complexFiber A (q₀ b)).total,
              pointInPullback A q₀ b X ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b X) = (b, x) ∧
              pointInPullback A q₀ b Y ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b Y) = (b, y) ∧
              pointInPullback A q₀ b (X * Y) ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b (X * Y)) = (b, L (c b, (x, y))) :=
  exists_analytic_localMultiplication_in_etaleSheet_aux M A q hq W V coord hcoord U b₀ e

#print axioms exists_ambientEtaleSheet_coordinates
#print axioms exists_analytic_localMultiplication_in_etaleSheet

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
