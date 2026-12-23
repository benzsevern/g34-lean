module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle

/-! # Definitions for `ProjectiveFibreHSuccVanishing`

The reversed transition cocycle `UnitCocycle.reversed`, `(i, j) ↦ u j i`, which is the
pointwise inverse of a unit cocycle (`UnitCocycle.mul_reversed_u`), so its gluing is the dual
line bundle. It is used to build the non-vacuity witness `𝒪(-2)` on `ℙ¹_ℚ` from the
`𝒪(1)` cocycle `ProjSpace.twistingCocycle`. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.UnitCocycle
universe u
variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}

/-- The reversed transition cocycle: its entry at `(i, j)` is the entry of `c` at `(j, i)`,
moved along `U i ⊓ U j = U j ⊓ U i`. It is the pointwise inverse of `c`
(`mul_reversed_u`), so the line bundle it glues is the dual of the one `c` glues.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. II §6, Prop. 6.12 (an
invertible sheaf has an inverse `L⁻¹` with `L ⊗ L⁻¹ ≅ 𝒪_X`; read through transition functions,
the inverse transition functions glue `L⁻¹`), citation not checked against the text. -/
def reversed (c : UnitCocycle U) : UnitCocycle U where
  u i j := GlueOfCocycle.rO (le_of_eq (inf_comm (U i) (U j))) (c.u j i)
  refl i := by rw [c.refl, map_one]
  cocycle i j k := by
    rw [GlueOfCocycle.rO_rO, GlueOfCocycle.rO_rO, GlueOfCocycle.rO_rO, mul_comm]
    exact c.cocycle_le k j i _ _ _

/-- The reversed cocycle is the pointwise inverse: `u i j * u' i j = 1`. -/
theorem mul_reversed_u (c : UnitCocycle U) (i j : ι) : c.u i j * c.reversed.u i j = 1 :=
  c.mul_symm i j

/-- The entry of the reversed cocycle, read off the definition. -/
example (c : UnitCocycle U) (i j : ι) :
    c.reversed.u i j = GlueOfCocycle.rO (le_of_eq (inf_comm (U i) (U j))) (c.u j i) :=
  rfl

/-- Reversing the product of a cocycle with itself gives the inverse of every entry of the
product: the entries of `(c * c)` and of its reversal multiply to `1`. -/
example (c : UnitCocycle U) (i j : ι) : (c.mul c).u i j * (c.mul c).reversed.u i j = 1 :=
  mul_reversed_u (c.mul c) i j

end AlgebraicGeometry.Scheme.Modules.UnitCocycle
