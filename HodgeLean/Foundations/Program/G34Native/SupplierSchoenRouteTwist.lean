module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.CyclotomicCoordinates

/-!
# The Galois twist unit of the Schoen route (G7inv)

`cycAlgebraicTwistInvariant_holds` supplies `SupplierSchoenRoute.CycAlgebraicTwistInvariant`:
`cyc_Algebraic` does not change when cyclotomic coordinates are twisted by a field automorphism
of `ℚ(ζ_m)` in every coordinate. The twisted coordinates of the statement,
`e.trans (piCongrRight σ)`, are the body of `cyc_twist σ e`, so the statement is
`cyc_Algebraic_twist_iff` read through that definition. The term binds the implicit `m k` by
`@fun`: a plain `fun μ σ e` does not introduce implicit binders that follow the explicit `cup`.

Claimed: the statement for every smooth projective integral variety over `ℂ`, cup product,
`m`, `k`, automorphism and coordinate system.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.SupplierSchoenRoute

/-- **G7inv.** Algebraicity of the cyclotomic Weil classes does not depend on a Galois twist of the
coordinates. Source: Schoen, Compositio Math. 65 (1988), §1 and Corollary 3.1 (the determinant
classes of all embeddings together), citation not checked against the text; G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, line 230 (`W_F(P) ⊗ ℂ = ⊕_t det V_t`); `cyc_Algebraic_twist_iff` and
the definition of `cyc_twist`. -/
theorem cycAlgebraicTwistInvariant_holds : CycAlgebraicTwistInvariant :=
  @fun _ _ _ _ μ _ _ σ e => cyc_Algebraic_twist_iff μ σ e

#print axioms cycAlgebraicTwistInvariant_holds

end HodgeLean.Foundations.Program.SupplierSchoenRoute
