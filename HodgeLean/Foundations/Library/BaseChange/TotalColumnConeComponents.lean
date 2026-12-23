module

public import HodgeLean.Foundations.Library.BaseChange.ColumnConeTotalExact

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open CochainComplex
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  {B D : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  [B.HasTotal (ComplexShape.up ℤ)] [D.HasTotal (ComplexShape.up ℤ)] (φ : B ⟶ D)

/-- The forward total/cone comparison on an original column-cone summand.
The source part carries the horizontal-degree sign. -/
def totalColumnConeForwardSummand (n a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) :
    ((columnMappingConeBicomplex φ).X a).X b ⟶
      (mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).X n :=
  a.negOnePow • ((mappingCone.fst (φ.f a)).1.v b (n + 1 - a)
      (by change a + b = n at hab; omega) ≫
    B.ιTotal (ComplexShape.up ℤ) a (n + 1 - a) (n + 1)
      (by change a + (n + 1 - a) = n + 1; omega) ≫
    (mappingCone.inl (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v
      (n + 1) n (by omega)) +
  (mappingCone.snd (φ.f a)).v b b (by omega) ≫
    D.ιTotal (ComplexShape.up ℤ) a b n hab ≫
    (mappingCone.inr (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).f n

/-- The actual signed forward comparison in a fixed total degree.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
def totalColumnConeForward (n : ℤ) :
    ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).X n ⟶
      (mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).X n :=
  (columnMappingConeBicomplex φ).totalDesc (totalColumnConeForwardSummand φ n)

/-- Insert the original source-total summands into their column cones. -/
def totalColumnConeSourceInverse (n : ℤ) :
    (B.total (ComplexShape.up ℤ)).X (n + 1) ⟶
      ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).X n :=
  B.totalDesc fun a b hab => a.negOnePow •
    ((mappingCone.inl (φ.f a)).v b (n - a)
      (by change a + b = n + 1 at hab; omega) ≫
    (columnMappingConeBicomplex φ).ιTotal (ComplexShape.up ℤ) a (n - a) n
      (by change a + (n - a) = n; omega))

/-- Insert the original target-total summands into their column cones. -/
def totalColumnConeTargetInverse (n : ℤ) :
    (D.total (ComplexShape.up ℤ)).X n ⟶
      ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).X n :=
  D.totalDesc fun a b hab => (mappingCone.inr (φ.f a)).f b ≫
    (columnMappingConeBicomplex φ).ιTotal (ComplexShape.up ℤ) a b n hab

/-- The actual inverse construction in a fixed total degree.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
def totalColumnConeInverse (n : ℤ) :
    (mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).X n ⟶
      ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).X n :=
  (mappingCone.fst (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).1.v n (n + 1) rfl ≫
      totalColumnConeSourceInverse φ n +
    (mappingCone.snd (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))).v n n (add_zero n) ≫
      totalColumnConeTargetInverse φ n

#print axioms totalColumnConeForwardSummand
#print axioms totalColumnConeForward
#print axioms totalColumnConeSourceInverse
#print axioms totalColumnConeTargetInverse
#print axioms totalColumnConeInverse
end HodgeLean.Foundations.Library.BaseChange
