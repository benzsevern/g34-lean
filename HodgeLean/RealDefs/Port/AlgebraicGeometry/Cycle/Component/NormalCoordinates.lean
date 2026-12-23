module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Mathlib.AlgebraicGeometry.GenericPoint
public import Mathlib.CategoryTheory.ConcreteCategory.Notation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalGeometry
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeLean.RealDefs.Port.AlgebraicGeometry.Smooth.PointwiseDimension

@[expose] public section

/-! Ported, with modifications (imports rewritten to this repository's modules, the `module`
header dropped, public/expose section markers removed; the upstream licence and notice are in
`HodgeLean/RealDefs/Port/LICENSE` and `NOTICE`), from upstream's `Other/AlgebraicGeometry/Cycle/Component/NormalCoordinates.lean`
at `2ead713`. -/

/-!
# NormalCoordinates, the part the statement does not need

Separated out of
`HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates`:
nothing in the statement's dependency chain uses these results, only material in
`Other` does.
-/

noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace AlgebraicGeometry
attribute [local instance] overSpecAlgebra
section SchemeGeometry
variable {X : Scheme} {f : X ⟶ Spec ↧ℂ} {d p : ℕ}

/-- A component whose generic point has coheight equal to the ambient dimension has dimension
zero. -/
lemma orderKrullDim_cycleComponent_eq_zero_of_coheight_eq_dimension
    [IsIntegral X] [SmoothOfRelativeDimension d f] (x : X)
    (hx : Order.coheight x = d) :
    Order.krullDim (cycleComponent X x) =
      (↑(0 : ℕ∞) : WithBot ℕ∞) := by
  rw [orderKrullDim_cycleComponent]
  have h := SmoothOfRelativeDimension.height_add_coheight_eq_of_coheight_eq_dimension
    (f := f) (d := d) x hx
  rw [hx] at h
  have hheight : Order.height x = 0 :=
    bot_unique ((ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).mp (by simpa using h.le))
  rw [hheight]

end SchemeGeometry
end AlgebraicGeometry
end
