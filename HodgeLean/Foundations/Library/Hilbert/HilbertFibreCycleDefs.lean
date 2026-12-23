module

public import HodgeLean.Adapters.NormalConeB2Defs
public import Other.AlgebraicGeometry.Cycle.Codimension

/-! # Integral fundamental cycles in a fixed ambient codimension -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeLean.Adapters

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- Retain the generic points in the indicated ambient codimension, with their
scheme-theoretic local lengths.
Source: Stacks Project, Tag 02QS; `a3b2_genericLength`. -/
def codimensionFundamentalCycle {X : Scheme.{u}} [IsNoetherian X]
    (J : X.IdealSheafData) (d : ℕ) : codimensionCycleSubgroup X d := by
  classical
  exact ∑ y ∈ (genericPoints.finite (a3b2_components_finite_of_isNoetherian J)).toFinset.attach,
    if h : Order.coheight (J.subschemeι y.1) = d then
      codimensionCycleSubgroup.single (J.subschemeι y.1) h
        (a3b2_genericLength J (a3b2_length_ne_top_of_isLocallyNoetherian J)
          ⟨y.1, (Set.Finite.mem_toFinset _).mp y.2⟩ : ℤ)
    else 0

example {X : Scheme.{u}} [IsNoetherian X] (J : X.IdealSheafData) (d : ℕ) :
    codimensionCycleSubgroup X d :=
  codimensionFundamentalCycle J d

end HodgeLean.Foundations.Library.Hilbert
