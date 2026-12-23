module

public import HodgeLean.Foundations.Library.AlgebraicTopology.CircleMapWindingProofs

/-!
Winding and free homotopy for circle maps into the punctured complex plane.
Disk extension is B.3.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.CircleMapWinding

/-- Winding of the integer power map.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7 and its lift calculation. -/
theorem wind_powerMap (n : ℤ) : wind (powerMap n) = n :=
  wind_powerMap_aux n

example (n : ℤ) : wind (powerMap n) = n := wind_powerMap n

/-- Pointwise multiplication adds winding and inversion negates winding.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7 and its lift calculation. -/
theorem wind_mul_inv (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    wind (mulMap f g) = wind f + wind g ∧ wind (invMap f) = -wind f :=
  wind_mul_inv_aux f g

example (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    wind (mulMap f g) = wind f + wind g ∧ wind (invMap f) = -wind f := wind_mul_inv f g

/-- Free homotopy of circle maps into the punctured plane is classified by winding.
Source: Hatcher, Algebraic Topology (2002), §1.1, Theorem 1.7 and its lift calculation. -/
theorem homotopic_iff_wind_eq (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    ContinuousMap.Homotopic f g ↔ wind f = wind g :=
  homotopic_iff_wind_eq_aux f g

example (f g : C(Circle, {z : ℂ // z ≠ 0})) :
    ContinuousMap.Homotopic f g ↔ wind f = wind g := homotopic_iff_wind_eq f g

end HodgeLean.Foundations.CircleMapWinding
