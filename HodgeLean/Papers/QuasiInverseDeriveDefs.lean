module

public import HodgeLean.Papers.G34QuasiInverseDefs
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Premise bundles after deriving quasi-inverses -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters

namespace HodgeLean.Papers

/-- The six G34 literature inputs that remain after the classical isogeny quasi-inverse is
constructed from the abelian-variety structure.
Source: G34 v1.5, Sections 2–10 and Theorems A and B; Mumford, *Abelian Varieties*, §4. -/
structure qderiv_g34_premises where
  F : wtr_UniversalFamily 4 1
  P : g34h_PrymFamily
  h46 : g34s_Prop46 P
  Φ : g34b_BoundaryPeriodMap F P.fiber
  hpar : ∀ s, g34b_ParabolicPolarization (g34h_fiber_polarized P s)
  spread : ∃ C : Set (Set (wtr_Domain 4)), C.Countable ∧
    (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
    {m | wtr_WeilAlg (F.univ m)} = ⋃₀ C

example (B : qderiv_g34_premises) : g34b_BoundaryPeriodMap B.F B.P.fiber :=
  B.Φ

end HodgeLean.Papers
