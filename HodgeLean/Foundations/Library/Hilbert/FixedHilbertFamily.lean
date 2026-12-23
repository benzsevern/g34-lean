module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyProofs

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Fixed Hilbert polynomial families and their structure quotients

Implication from a flat finitely presented closed subscheme with prescribed
geometric-fibre section dimensions to the same condition after base change.
The structure-sheaf comparison uses the actual ideal over the entire base.
-/

/-- The pullback of a fixed-polynomial family is a family with the same polynomial.
Source: Stacks Project, Tag 0CZX; Mathlib, `Scheme.IdealSheafData.comap_comp`. -/
theorem fixedHilbertFamily_comap {X T U : Over (Spec ↧ℂ)} {twist : ℕ → X.left.Modules}
    {P : Polynomial ℚ} {I : (Product X T).IdealSheafData} (f : U ⟶ T)
    (h : IsFixedHilbertFamily X T twist P I) :
    IsFixedHilbertFamily X U twist P (I.comap (productMap X f)) :=
  fixedHilbertFamily_comap_aux f h

example {X T U : Over (Spec ↧ℂ)} {twist : ℕ → X.left.Modules}
    {P : Polynomial ℚ} {I : (Product X T).IdealSheafData} (f : U ⟶ T)
    (h : IsFixedHilbertFamily X T twist P I) :
    IsFixedHilbertFamily X U twist P (I.comap (productMap X f)) :=
  fixedHilbertFamily_comap f h

/-- The restriction of the structure sheaf to a closed subscheme is an epimorphism.
Source: Stacks Project, Tag 0CZX, Hilbert-to-Quot comparison. -/
theorem closedSubschemeStructureMap_epi {X : Scheme.{0}} (I : X.IdealSheafData) :
    Epi (closedSubschemeStructureMap I) :=
  closedSubschemeStructureMap_epi_aux I

example {X : Scheme.{0}} (I : X.IdealSheafData) :
    Epi (closedSubschemeStructureMap I) :=
  closedSubschemeStructureMap_epi I

/-- Pulling back the structure-sheaf quotient gives the quotient by the
pulled-back ideal, with the source identified via pullback of the unit sheaf.
Source: Stacks Project, Lemma 30.5.1, affine base change. -/
theorem closedSubschemeStructureMap_comap {X Y : Scheme.{0}} (I : X.IdealSheafData) (f : Y ⟶ X) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback f).map (closedSubschemeStructureMap I))
      (f5sheaf_pullbackUnit f ≫ closedSubschemeStructureMap (I.comap f)) :=
  closedSubschemeStructureMap_comap_aux I f

example {X Y : Scheme.{0}} (I : X.IdealSheafData) (f : Y ⟶ X) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback f).map (closedSubschemeStructureMap I))
      (f5sheaf_pullbackUnit f ≫ closedSubschemeStructureMap (I.comap f)) :=
  closedSubschemeStructureMap_comap I f

end HodgeLean.Foundations.Library.Hilbert
