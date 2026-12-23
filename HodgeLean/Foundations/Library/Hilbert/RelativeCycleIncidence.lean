module

public import HodgeLean.Foundations.Library.Hilbert.RelativeCycleIncidenceProofs

/-! # Relative effective-cycle incidence

Implication from effective universal fibre cycles, cycle-level coverage and parallel transport
compatibility to incidence and locally constant classes. The existence of the relative parameter
schemes and the geometric inputs are not proved in this file. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- Classes of effective fibre cycles coincide with the classes of the supplied
parameter cycles, when the latter cover all effective cycles with multiplicities.
Source: Fulton, Intersection Theory, §1.3 and §19.1; `cycleClassOnCyclesOfComponents`. -/
theorem relativeCycleIncidence_of_effectiveCoverage
    {M : Type*} {V : M → Type*} [∀ m, AddCommGroup (V m)] {W : Type*}
    (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    (component : ∀ m (x : X m), Order.coheight x = d m → V m)
    (frame : ∀ m, V m → W)
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (heffective : ∀ i (p : P i) (x : X (π i p)), 0 ≤ cycle i p x)
    (hcover : ∀ m (c : codimensionCycleSubgroup (X m) (d m)), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c)
    (m : M) (w : W) :
    w ∈ frame m '' (AddSubmonoid.closure
      {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)) ↔
      ∃ i, ∃ p : P i, π i p = m ∧
        frame (π i p) (cycleClassOnCyclesOfComponents (component (π i p)) (cycle i p)) = w :=
  relativeCycleIncidence_of_effectiveCoverage_aux X d component frame π cycle heffective hcover m w

example
    {M : Type*} {V : M → Type*} [∀ m, AddCommGroup (V m)] {W : Type*}
    (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    (component : ∀ m (x : X m), Order.coheight x = d m → V m)
    (frame : ∀ m, V m → W)
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (heffective : ∀ i (p : P i) (x : X (π i p)), 0 ≤ cycle i p x)
    (hcover : ∀ m (c : codimensionCycleSubgroup (X m) (d m)), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c)
    (m : M) (w : W) :
    w ∈ frame m '' (AddSubmonoid.closure
      {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)) ↔
      ∃ i, ∃ p : P i, π i p = m ∧
        frame (π i p) (cycleClassOnCyclesOfComponents (component (π i p)) (cycle i p)) = w :=
  relativeCycleIncidence_of_effectiveCoverage X d component frame π cycle heffective hcover m w

/-- A family of fibre classes compatible with transport along projected paths
is locally constant in a transport-invariant frame on the base.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry II, §3.3.2;
`d1_LocalSystem.transport` and `IsOpen.pathComponent`. -/
theorem relativeCycleClass_locallyConstant_of_transport
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (L : HodgeLean.Foundations.Program.d1_LocalSystem M)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π : P → M) (hπ : Continuous π) (frame : ∀ m, L.fiber m ≃ₗ[ℚ] V)
    (hframe : ∀ {m m'} (γ : Path.Homotopic.Quotient m m'),
      (L.transport γ).trans (frame m') = frame m)
    (cls : ∀ p, L.fiber (π p))
    (htransport : ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q) :
    IsLocallyConstant (fun p ↦ frame (π p) (cls p)) :=
  relativeCycleClass_locallyConstant_of_transport_aux L π hπ frame hframe cls htransport

example
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (L : HodgeLean.Foundations.Program.d1_LocalSystem M)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π : P → M) (hπ : Continuous π) (frame : ∀ m, L.fiber m ≃ₗ[ℚ] V)
    (hframe : ∀ {m m'} (γ : Path.Homotopic.Quotient m m'),
      (L.transport γ).trans (frame m') = frame m)
    (cls : ∀ p, L.fiber (π p))
    (htransport : ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q) :
    IsLocallyConstant (fun p ↦ frame (π p) (cls p)) :=
  relativeCycleClass_locallyConstant_of_transport L π hπ frame hframe cls htransport

end HodgeLean.Foundations.Library.Hilbert
