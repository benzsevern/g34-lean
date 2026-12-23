module

public import HodgeLean.Foundations.Library.BaseChange.MappingConeExact
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- A zero square induces the zero map of actual mapping cones. -/
theorem mappingCone_map_zero {R : Type u} [CommRing R]
    {B D B' D' : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : B ⟶ D) (ψ : B' ⟶ D') :
    CochainComplex.mappingCone.map φ ψ 0 0 (by simp) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp [CochainComplex.mappingCone.ext_from_iff φ (n + 1) n rfl,
    CochainComplex.mappingCone.map]

variable {R : Type u} [CommRing R]
  {B D : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  (φ : B ⟶ D)

/-- Horizontal restriction squares induce maps between the original column cones. -/
def columnMappingConeMap (a a' : ℤ) :
    CochainComplex.mappingCone (φ.f a) ⟶ CochainComplex.mappingCone (φ.f a') :=
  CochainComplex.mappingCone.map (φ.f a) (φ.f a') (B.d a a') (D.d a a') (φ.comm a a')

/-- The actual column mapping cones, with their functorial horizontal maps.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6, cone comparison. -/
def columnMappingConeBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  X a := CochainComplex.mappingCone (φ.f a)
  d := columnMappingConeMap φ
  shape a a' ha := by
    dsimp only [columnMappingConeMap]
    simp only [B.shape a a' ha, D.shape a a' ha]
    exact mappingCone_map_zero _ _
  d_comp_d' a a' a'' _ _ := by
    dsimp only [columnMappingConeMap]
    rw [← CochainComplex.mappingCone.map_comp]
    simp only [HomologicalComplex.d_comp_d]
    exact mappingCone_map_zero _ _

/-- Columnwise quasi-isomorphisms make every actual column cone exact.
Source: Weibel, An Introduction to Homological Algebra, §1.5, mapping-cone criterion. -/
theorem columnMappingConeBicomplex_exact (hφ : ∀ a, QuasiIso (φ.f a)) (a b : ℤ) :
    ((columnMappingConeBicomplex φ).X a).ExactAt b :=
  (mappingCone_exact_iff_quasiIso (φ.f a)).mpr (hφ a) b

/-- The column cone of a first-quadrant map has vertical lower bound minus one. -/
theorem columnMappingConeBicomplex_lowerBound
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b))
    (hD : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((D.X a).X b))
    (a b : ℤ) (h : a < 0 ∨ b < -1) :
    Limits.IsZero (((columnMappingConeBicomplex φ).X a).X b) := by
  apply (CochainComplex.mappingCone.isZero_X_iff (φ.f a) b).mpr
  exact ⟨hB a (b + 1) (by omega), hD a b (by omega)⟩

instance columnMappingConeBicomplex_hasTotal :
    (columnMappingConeBicomplex φ).HasTotal (ComplexShape.up ℤ) := by infer_instance

#print axioms mappingCone_map_zero
#print axioms columnMappingConeMap
#print axioms columnMappingConeBicomplex
#print axioms columnMappingConeBicomplex_exact
#print axioms columnMappingConeBicomplex_lowerBound
#print axioms columnMappingConeBicomplex_hasTotal
end HodgeLean.Foundations.Library.BaseChange
