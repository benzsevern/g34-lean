module

public import Mathlib.CategoryTheory.Whiskering
public import HodgeLean.Foundations.Library.BaseChange.ConcentratedTotal
public import HodgeLean.Foundations.Library.BaseChange.OrderedCechRowSupport

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]

/-- Evaluation of the auxiliary extension terms, including the chosen zero object. -/
def evalExtendAuxIso
    (T : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ))
    (j : ℤ) : ∀ k : Option ℕ,
    (HomologicalComplex.extend.X T k).X j ≅
      HomologicalComplex.extend.X
        (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) j).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj T) k
  | none => ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) j).map_isZero
      (Limits.isZero_zero _)).iso (Limits.isZero_zero _)
  | some _ => Iso.refl _

/-- Evaluation of a complex of modules commutes with extension by zero. -/
def evalExtendXIso
    (T : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ))
    (j n : ℤ) :
    ((T.extend ComplexShape.embeddingUpNat).X n).X j ≅
      ((((HomologicalComplex.eval _ _ j).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj T).extend ComplexShape.embeddingUpNat).X n :=
  evalExtendAuxIso T j (ComplexShape.embeddingUpNat.r n)

/-- Evaluation commutes with extension by zero, including the differentials. -/
def evalExtendIso
    (T : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ))
    (j : ℤ) :
    ((HomologicalComplex.eval _ _ j).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (T.extend ComplexShape.embeddingUpNat) ≅
    (((HomologicalComplex.eval _ _ j).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj T).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (evalExtendXIso T j) (by
    intro n m _
    dsimp only [evalExtendXIso, HomologicalComplex.extend, Functor.mapHomologicalComplex]
    generalize ComplexShape.embeddingUpNat.r n = rn
    generalize ComplexShape.embeddingUpNat.r m = rm
    cases rn <;> cases rm <;>
      simp [evalExtendAuxIso, HomologicalComplex.extend.d, HomologicalComplex.extend.X])

end HodgeLean.Foundations.Library.BaseChange

namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K : Y.OrderedAffineCover)

/-- The concentrated row total retains the original ordered Čech complex.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
def orderedCechRowTotalIso
    [(orderedCechRowBicomplex g M K).HasTotal (ComplexShape.up ℤ)] :
    (orderedCechRowBicomplex g M K).total (ComplexShape.up ℤ) ≅
      orderedCechComplex g M K := by
  let V := ModuleCat.{u} A
  let C := orderedCechComplexNat g M K
  let E := ComplexShape.embeddingUpNat.extendFunctor V
  let S := HomologicalComplex.single V (ComplexShape.up ℕ) 0
  let ev := HomologicalComplex.eval V (ComplexShape.up ℤ) 0
  let T := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (orderedCechRowBicomplexNat g M K)
  let e : S ⋙ E ⋙ ev ≅ 𝟭 V :=
    Functor.isoWhiskerLeft S (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso V
      (i := 0) (i' := 0) rfl) ≪≫
      HomologicalComplex.singleCompEvalIsoSelf V (ComplexShape.up ℕ) 0
  let i : ((ev.mapHomologicalComplex (ComplexShape.up ℕ)).obj T) ≅ C :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ E ⋙ ev))
      (ComplexShape.up ℕ)).app C ≪≫
    (NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app C ≪≫
    (Functor.mapHomologicalComplexIdIso V (ComplexShape.up ℕ)).app C
  exact HodgeLean.Foundations.Library.BaseChange.concentratedTotalIso _
      (orderedCechRowBicomplex_vertical_zero g M K) ≪≫
    HodgeLean.Foundations.Library.BaseChange.evalExtendIso T 0 ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor V).mapIso i

#print axioms orderedCechRowTotalIso
end AlgebraicGeometry.Scheme.Modules
