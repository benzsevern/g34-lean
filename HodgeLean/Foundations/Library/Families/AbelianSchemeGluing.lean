module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.AbelianSchemeGluingProofs

/-! # Gluing affine-local abelian schemes (H-mod A2u-1)

Affine-local data of a relative abelian scheme over a scheme `S` (`AffineLocalAbelianData`, on the
directed cover of `S` by all its affine opens) glue to a relative abelian scheme over `S`, whose
group law restricts to the pieces' group laws. Claimed: existence of the glued group law with that
restriction property, and of a `RelativeAbelianScheme S` with total space the glued scheme. Not
claimed: uniqueness, or any statement about a moduli space; the FLT-specific inputs are later units
(A2u-2F, A2u-2P).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- The glued total space carries a commutative group structure over `S` restricting to each piece's.
Source: Stacks Project, Tag 01LH (gluing morphisms along a cover); Mathlib
`Scheme.Cover.glueMorphismsOfLocallyDirected` (checked against Mathlib source). -/
theorem AffineLocalAbelianData.exists_grpObj {S : Scheme.{0}} (D : AffineLocalAbelianData S) :
    ∃ (G : GrpObj (Over.mk D.glue.toBase)), letI := G; IsCommMonObj (Over.mk D.glue.toBase) ∧
      ∀ U, letI := G; letI := D.group U;
        (μ[Over.mk (D.glue.natTrans.app U)]).left ≫ colimit.ι D.glue.functor U =
          pullback.map _ _ _ _ (colimit.ι D.glue.functor U) (colimit.ι D.glue.functor U) (U.1.ι)
            (D.glue.isPullback_natTrans_ι_toBase U).w (D.glue.isPullback_natTrans_ι_toBase U).w ≫
            (μ[Over.mk D.glue.toBase]).left :=
  D.exists_grpObj_aux

/-- **Gluing affine-local abelian schemes (HM-A2u, generic).** The glued scheme over `S` is a relative abelian scheme.
Source: Stacks Project, Tag 01LH (checked against Mathlib source); Mumford, *Geometric Invariant Theory*, 3rd ed.
(1994), §6.1 (abelian schemes, citation not checked against the text); `AffineLocalAbelianData.exists_grpObj`. -/
theorem AffineLocalAbelianData.exists_relativeAbelianScheme {S : Scheme.{0}} (D : AffineLocalAbelianData S) :
    ∃ A : RelativeAbelianScheme S, Nonempty (A.total ≅ Over.mk D.glue.toBase) :=
  D.exists_relativeAbelianScheme_aux

#print axioms AffineLocalAbelianData.exists_grpObj
#print axioms AffineLocalAbelianData.exists_relativeAbelianScheme

end HodgeLean.Foundations.Library.Families
