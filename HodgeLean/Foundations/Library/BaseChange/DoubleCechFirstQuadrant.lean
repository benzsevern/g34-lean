module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechColumnQuasiIso
public import HodgeLean.Foundations.Library.BaseChange.ExtendedColumns
public import Mathlib.Algebra.Category.ModuleCat.Limits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Extending a natural-degree bicomplex by zero in both directions
annihilates every term outside the first quadrant.
Source: Hartshorne, Algebraic Geometry, III.4.5, first-quadrant double complex. -/
theorem extend_bicomplex_firstQuadrant
    {R : Type u} [CommRing R]
    (B : HomologicalComplex₂ (ModuleCat.{u} R)
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (a b : ℤ)
    (h : a < 0 ∨ b < 0) :
    let E := (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj B).extend ComplexShape.embeddingUpNat
    Limits.IsZero ((E.X a).X b) := by
  let T := ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj B
  by_cases ha : a < 0
  · have hz : Limits.IsZero ((T.extend ComplexShape.embeddingUpNat).X a) := by
      apply HomologicalComplex.isZero_extend_X
      intro n
      change (n : ℤ) ≠ a
      omega
    exact (HomologicalComplex.eval _ _ b).map_isZero hz
  · have hb : b < 0 := h.resolve_left ha
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    have hz : Limits.IsZero (((B.X n).extend ComplexShape.embeddingUpNat).X b) := by
      apply HomologicalComplex.isZero_extend_X
      intro m
      change (m : ℤ) ≠ b
      omega
    exact hz.of_iso ((HomologicalComplex.eval _ _ b).mapIso
      (T.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl))

#print axioms extend_bicomplex_firstQuadrant
end HodgeLean.Foundations.Library.BaseChange

namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K L : Y.OrderedAffineCover)

/-- The actual double Čech bicomplex is supported in the first quadrant. -/
theorem doubleCechBicomplex_firstQuadrant (a b : ℤ) (h : a < 0 ∨ b < 0) :
    Limits.IsZero (((doubleCechBicomplex g M K L).X a).X b) :=
  HodgeLean.Foundations.Library.BaseChange.extend_bicomplex_firstQuadrant
    (doubleCechBicomplexNat g M K L) a b h

/-- The concentrated row, extended by zero, is supported in the first quadrant. -/
theorem orderedCechRowBicomplex_firstQuadrant (a b : ℤ) (h : a < 0 ∨ b < 0) :
    Limits.IsZero (((orderedCechRowBicomplex g M K).X a).X b) :=
  HodgeLean.Foundations.Library.BaseChange.extend_bicomplex_firstQuadrant
    (orderedCechRowBicomplexNat g M K) a b h

/-- Coproducts of modules supply the actual total complex of the double Čech bicomplex. -/
instance doubleCechBicomplex_hasTotal :
    (doubleCechBicomplex g M K L).HasTotal (ComplexShape.up ℤ) := by infer_instance

/-- Coproducts of modules supply the actual total complex of the concentrated row. -/
instance orderedCechRowBicomplex_hasTotal :
    (orderedCechRowBicomplex g M K).HasTotal (ComplexShape.up ℤ) := by infer_instance

/-- Every integer column of the original augmentation is a quasi-isomorphism.
Source: Hartshorne, Algebraic Geometry, III.3.5 and III.4.5. -/
theorem doubleCechAugmentation_column_quasiIso [IsSeparated g] [M.IsQuasicoherent] (a : ℤ) :
    QuasiIso ((doubleCechAugmentation g M K L).f a) := by
  apply HodgeLean.Foundations.Library.BaseChange.extend_columns_quasiIso
  intro n
  change QuasiIso (HomologicalComplex.extendMap
    (doubleCechColumnAugmentationNat g M K L n) ComplexShape.embeddingUpNat)
  have := doubleCechColumnAugmentationNat_quasiIso g M K L n
  infer_instance

#print axioms doubleCechBicomplex_firstQuadrant
#print axioms orderedCechRowBicomplex_firstQuadrant
#print axioms doubleCechBicomplex_hasTotal
#print axioms orderedCechRowBicomplex_hasTotal
#print axioms doubleCechAugmentation_column_quasiIso
end AlgebraicGeometry.Scheme.Modules
