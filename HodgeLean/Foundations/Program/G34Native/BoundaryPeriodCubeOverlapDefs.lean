module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarization
public import HodgeLean.Foundations.Program.G34Native.G34O1ThetaLocalFrame
public import Mathlib.Data.Matrix.Mul

/-! Retained cubic section frames and their overlap coefficients. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers Module
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

/-- The cubic frame supplied by unit 4, with its section basis retained on each fibre.
Source: G34 v1.5 §2.1, TeX line 150, checked against source for the moduli context,
and `graphCubeLocalFrame_theta_exists` and `graphCubeFibreEmbedding`. -/
structure GraphCubeFrameData (center : PeriodBase) where
  domain : TopologicalSpace.Opens PeriodBase
  center_mem : center ∈ domain
  n : ℕ
  values : domain × Cover → (Fin (n + 1) → ℂ)
  holomorphic : ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
    𝓘(ℂ, Fin (n + 1) → ℂ) ω values
  basis (p : domain) : Basis (Fin (n + 1)) ℂ
    (b5_sections Λ (filtration p.val) (graphPolarization_weightOne p.val) Q 3)
  evaluation (p : domain) (z : Cover) (i : Fin (n + 1)) :
    values (p, z) i = graphPolarizationGauge p.val z ^ 3 *
      (basis p i).val (graphThetaCoordinates p.val z)

  chart : IsGraphCubeChart domain n values
  thetaPresentation : ∃ e : Fin (n + 1) ≃ (Fin 8 → ZMod 3),
    GraphCubeThetaPresentation values basis e

/-- Retain the local coordinate list and its normalized basis presentation from the same frame.
Source: G34 v1.5 §2.1, TeX line 150, checked against source for the moduli context,
and `graphCubeLocalFrame_theta_exists`. -/
def graphCubeFrameAt (center : PeriodBase) : GraphCubeFrameData center :=
  Classical.choice (by
    obtain ⟨U, hcenter, n, values, hhol, basis, heval, hTheta⟩ :=
      G34O1Theta.graphCubeLocalFrame_theta_exists center
    refine ⟨⟨U, hcenter, n, values, hhol, basis, heval, ⟨hhol, ?_, ?_⟩, hTheta⟩⟩
    · intro υ l z
      funext i
      have hsection := (basis υ i).property.2
      rw [Pi.smul_apply, smul_eq_mul, heval υ (z + graphPeriodShift υ.val l) i, heval υ z i,
        BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift, hsection]
      rw [← mul_assoc, ← mul_pow, ← graphPolarizationFactor_gauge, mul_pow, mul_assoc]
    · intro υ
      obtain ⟨j, hj, hbase, hpoint⟩ := graphCubeFibreEmbedding υ.val n (basis υ)
      refine ⟨j, hj, hbase, ?_⟩
      intro z
      rw [show values (υ, z) = _ from funext (heval υ z)]
      exact hpoint z)

example (center : PeriodBase) : center ∈ (graphCubeFrameAt center).domain :=
  (graphCubeFrameAt center).center_mem

/-- The chosen local chart evaluates its retained cubic theta basis in the graph gauge.
Source: `GraphCubeFrameData.evaluation` on `graphCubeFrameAt`. -/
theorem graphCubeFrameAt_evaluation (center : PeriodBase)
    (p : (graphCubeFrameAt center).domain) (z : Cover)
    (i : Fin ((graphCubeFrameAt center).n + 1)) :
    (graphCubeFrameAt center).values (p, z) i =
      graphPolarizationGauge p.val z ^ 3 *
        ((graphCubeFrameAt center).basis p i).val (graphThetaCoordinates p.val z) :=
  (graphCubeFrameAt center).evaluation p z i

/-- Evaluate the retained section list at a graph lift.
Source: `graphCubeChartPointOf` on the certificate of the frame. -/
@[no_expose] def GraphCubeFrameData.graphCubeChartPoint {center : PeriodBase}
    (A : GraphCubeFrameData center) (p : A.domain × Cover) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin (A.n + 1)) (Spec ↧ℂ) :=
  graphCubeChartPointOf A.chart p

example {center : PeriodBase} (A : GraphCubeFrameData center) (p : A.domain × Cover) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin (A.n + 1)) (Spec ↧ℂ) :=
  A.graphCubeChartPoint p

/-- Evaluate the marked chart retained with the overlap frame at a point of the total space.
Source: `graphCubeChartMapOf` on the certificate of the frame. -/
@[no_expose] def GraphCubeFrameData.graphCubeChartMap {center : PeriodBase}
    (A : GraphCubeFrameData center) (x : {x : TotalSpace // projection x ∈ A.domain}) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin (A.n + 1)) (Spec ↧ℂ) :=
  graphCubeChartMapOf A.chart x

example {center : PeriodBase} (A : GraphCubeFrameData center)
    (x : {x : TotalSpace // projection x ∈ A.domain}) :
    Spec ↧ℂ ⟶ ProjectiveSpace (Fin (A.n + 1)) (Spec ↧ℂ) :=
  A.graphCubeChartMap x

/-- Express each target basis vector in the source basis, with the target index as the row.
Source: Mathlib `Basis.repr` and `Matrix.mulVec`. -/
def graphCubeBasisCoefficientMatrix {R V I J : Type*} [Field R] [AddCommGroup V] [Module R V]
    (source : Basis I R V) (target : Basis J R V) : Matrix J I R :=
  fun j i ↦ source.repr (target j) i

example {R V I J : Type*} [Field R] [AddCommGroup V] [Module R V]
    (source : Basis I R V) (target : Basis J R V) (j : J) (i : I) :
    graphCubeBasisCoefficientMatrix source target j i = source.repr (target j) i :=
  rfl

/-- The row indexed by a target section lists its coefficients in the source basis.
Source: `graphCubeBasisCoefficientMatrix` on the retained section bases. -/
def graphCubeOverlapMatrix {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) :
    Matrix (Fin (B.n + 1)) (Fin (A.n + 1)) ℂ :=
  graphCubeBasisCoefficientMatrix (A.basis ⟨p, ha⟩) (B.basis ⟨p, hb⟩)

example {a b p : PeriodBase} (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) (j : Fin (B.n + 1)) (i : Fin (A.n + 1)) :
    graphCubeOverlapMatrix A B ha hb j i = ((A.basis ⟨p, ha⟩).repr (B.basis ⟨p, hb⟩ j)) i :=
  rfl

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

#print axioms HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus.graphCubeFrameAt_evaluation
