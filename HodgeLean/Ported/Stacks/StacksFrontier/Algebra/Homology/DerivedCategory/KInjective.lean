/-
Licensed under Apache-2.0; see HodgeLean/Ported/Stacks/LICENSE.
Source: https://github.com/AxiomMath/Stacks, commit c496df0d9beea9deaeabcea8492605f9a0a2313b, file StacksFrontier/Algebra/Homology/DerivedCategory/KInjective.lean.
Modified: module path moved under HodgeLean.Ported.Stacks; no other change.
-/
module

public import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.InverseLimit
public import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality

/-!
# K-injective complexes

This file re-exports the following parts.

* `StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality`: K-injective complexes as
  local objects for the quasi-isomorphisms; they compute right derived functors
  (Tags 070Y, 070K); the characterisation of K-injectivity (Tag 070I) and its two-out-of-three
  property (Tag 090X).
* `StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.InverseLimit`: limits of inverse
  systems of K-injective complexes (Tag 070L).
* `StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts`: the adjoint
  criterion for K-injectivity (Tag 08BJ) and products of K-injective complexes (Tag 0BK6).
-/
