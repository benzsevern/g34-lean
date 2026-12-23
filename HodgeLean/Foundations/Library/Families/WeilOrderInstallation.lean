module

public import HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs

/-! # Pointwise installation of the retained quadratic order

From the analytic group, square and Lie data of a given algebraic endomorphism on one
complex polarised abelian scheme, the dimension and symmetry, and the signed algebraic
Mumford-line comparisons, obtain the Weil structure with that endomorphism as its generator. The tangent and Rosati
steps give the corresponding fields on the same scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open NeronModelInfra (overHomToSchemeHomOver schemeHomOverToOverHom)
open HodgeLean.Foundations

namespace HodgeLean.Foundations.Library.Families.WeilOrderInstallation

open WeilAnalyticGenerator WeilModuli
open ComplexLatticeRepresentation (IsGroupEnd)
open WeilModuliU2LChartSteps (EndTrace)

local notation "O" => QuadraticAlgebra ℤ (-3) 0

/-- The analytic trace-zero Lie action gives trace zero on the corresponding FLT tangent
space at every geometric point of the complex base.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
theorem geometricTrace_eq_zero_of_exponential {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (hgroup : IsGroupEnd X a.left)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hexp : letI := X.L.grpObjOverMk
      ∀ v, Point.map a (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (htrace : LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0) :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k), EndTrace X.L a.left (Over.w a) k sk 0 :=
  WeilOrderInstallationProofs.geometricTrace_eq_zero_of_exponential_aux X a hgroup A hexp htrace

example {g d n sig : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (hgroup : IsGroupEnd X a.left)
    (h : AnalyticGenerator sig X (Point.map a)) :
    EndTrace X.L a.left (Over.w a) ℂ (RingHom.id ℂ) 0 :=
  geometricTrace_eq_zero_of_exponential X a hgroup h.lieAction h.exponential h.trace_zero ℂ (RingHom.id ℂ)

/-- Signed compatibility for the generator of the retained order extends to every order element.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
theorem rosatiCompatible_of_signedGenerator {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (i : WeilAction O X.f X.L)
    (hR : GeneratorRosati X (Over.homMk (i.act QuadraticAlgebra.omega) (i.act_over QuadraticAlgebra.omega))) :
    Polarisation.RosatiCompatible X.f X.L X.pol i.act i.act_over star :=
  WeilOrderInstallationProofs.rosatiCompatible_of_signedGenerator_aux X i hR

example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (i : WeilAction O X.f X.L)
    (hR : GeneratorRosati X (Over.homMk (i.act QuadraticAlgebra.omega) (i.act_over QuadraticAlgebra.omega))) :
    Polarisation.LocIsoOnBase (Limits.pullback.fst X.f X.f ≫ X.f)
      (rosatiSecondLine X (Over.homMk (i.act (1 + QuadraticAlgebra.omega)) (i.act_over _)))
      (rosatiFirstLine X (Over.homMk (i.act (star (1 + QuadraticAlgebra.omega))) (i.act_over _))) :=
  rosatiCompatible_of_signedGenerator X i hR (1 + QuadraticAlgebra.omega)

/-- Install the retained quadratic Weil structure with the given algebraic generator.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
theorem exists_weilStructure_of_generatorRosati {g d n sig : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (hmul : ∀ p q,
      overHomToSchemeHomOver (Point.map a (schemeHomOverToOverHom
        (X.L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
      X.L.mul (𝟙 (Spec (CommRingCat.of ℂ)))
        (overHomToSchemeHomOver (Point.map a p)) (overHomToSchemeHomOver (Point.map a q)))
    (hsquare : SquareRelation X (Point.map a))
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hexp : letI := X.L.grpObjOverMk
      ∀ v, Point.map a (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (htrace : LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0)
    (hdim : dim (Over.mk X.f).left = 2 * sig)
    (hsymmetric : Polarisation.IsSymmetric X.f X.L X.pol)
    (hR : GeneratorRosati X a) :
    ∃ w : WeilStructure O star sig X, generator w = a :=
  WeilOrderInstallationProofs.exists_weilStructure_of_generatorRosati_aux
    X a hmul hsquare A hexp htrace hdim hsymmetric hR

example {g d n sig : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f))
    (h : AnalyticGenerator sig X j) (a : Over.mk X.f ⟶ Over.mk X.f)
    (ha : Point.map a = j) (hR : GeneratorRosati X a) :
    ∃ w : WeilStructure O star sig X, generator w = a := by
  have h' : AnalyticGenerator sig X (Point.map a) := ha.symm ▸ h
  exact exists_weilStructure_of_generatorRosati X a h'.map_mul h'.square h'.lieAction
    h'.exponential h'.trace_zero h'.dim_eq h'.symmetric hR

end HodgeLean.Foundations.Library.Families.WeilOrderInstallation

#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallation.geometricTrace_eq_zero_of_exponential
#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallation.rosatiCompatible_of_signedGenerator
#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallation.exists_weilStructure_of_generatorRosati
