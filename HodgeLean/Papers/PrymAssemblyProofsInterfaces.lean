module

public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymDiscInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.F1569

@[expose] public section


/-! # G32 Theorem A, assembly: proofs of the statements -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

theorem g32a_fiber_disc_aux (P : g32h_PrymFamily)
    (hpol : ∀ s, g32d_ParabolicPolarization (g32h_fiber_polarized P s)) :
    ∀ s (h : g32t_PolarizedWeil (P.fiber s)), g32t_disc h = classNegTwo := by
  intro s h
  simpa only [Subsingleton.elim h (g32h_fiber_polarized P s)] using
    g32d_fiber_disc P.fiber (g32h_fiber_polarized P) hpol s

end HodgeLean.Papers
