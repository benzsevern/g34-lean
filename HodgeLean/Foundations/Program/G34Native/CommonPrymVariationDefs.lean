module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.CommonPrymVariation

/-- The canonical period comparison characterized by evaluation on smooth loops.
Source: `b6m_period_comparison`. -/
def periodMark {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n) :
    b6m_H1 D.C ≃ₗ[ℤ] b3_periodLattice ℂ D.C :=
  (b6m_period_comparison D.C).choose

/-- Evaluate the integral period marking on the singular class of a smooth loop.
Source: `b6m_period_comparison`. -/
theorem periodMark_loopClass
    {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (γ : b3_SmoothLoop ℂ D.C) :
    periodMark D (b6m_loopClass D.C γ) = b3_latticePeriod ℂ D.C γ :=
  (b6m_period_comparison D.C).choose_spec γ

example {G : Type} [Group G] {n : ℕ} (D : GaloisCurveCover G n)
    (γ : b3_SmoothLoop ℂ D.C) :
    periodMark D (b6m_loopClass D.C γ) = b3_latticePeriod ℂ D.C γ :=
  periodMark_loopClass D γ

/-- The integral period system of a continuing family of compact covers.
Source: `curvePeriodContinuation` with `b6m_period_comparison` at each fibre. -/
def lattice
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) :
    b2_LatticeLocalSystem B :=
  curvePeriodContinuation D (fun b ↦ periodMark (D b)) (@move) hid (@hcomp)

example
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (path : Path.Homotopic.Quotient b c) (z : b3_periodLattice ℂ (D b).C) :
    (lattice D (@move) hid (@hcomp)).transport path z =
      periodMark (D c) (b6m_H1Equiv (move path) ((periodMark (D b)).symm z)) :=
  rfl

/-- Use the Hodge filtration of each selected compact cover on its period lattice.
Source: `b3_periodF` and `markedPrintedGeometricPrymFamily.cover`. -/
def filtration (select : boundary_punctured 17 → PrintedCoverIndex) (b : boundary_punctured 17) :=
  b3_periodF ℂ (markedPrintedGeometricPrymFamily.cover (select b)).C

example (select : boundary_punctured 17 → PrintedCoverIndex) (b : boundary_punctured 17) :
    filtration select b = b3_periodF ℂ (markedPrintedGeometricPrymFamily.cover (select b)).C :=
  rfl

/-- Use the intersection form of the same selected compact cover.
Source: `CurveFactorData.intersection` and `markedPrintedGeometricPrymFamily.factor`. -/
def form (select : boundary_punctured 17 → PrintedCoverIndex) (b : boundary_punctured 17) :=
  (markedPrintedGeometricPrymFamily.factor (select b)).intersection

example (select : boundary_punctured 17 → PrintedCoverIndex) (b : boundary_punctured 17) :
    b3_IsIntersectionForm ℂ (form select b) :=
  (markedPrintedGeometricPrymFamily.factor (select b)).intersection_spec

end HodgeLean.Foundations.Program.G34Native.CommonPrymVariation
