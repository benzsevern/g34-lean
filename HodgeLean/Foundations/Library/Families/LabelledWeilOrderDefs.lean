module

public import HodgeLean.Foundations.Library.Families.AffineOrderRefinement
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs

/-! # A coefficient chart with a selected order action -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.LabelledWeilOrder

open WeilAnalyticGenerator

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "spec(" f ")" => Spec.map (CommRingCat.ofHom f)

variable {g d n sig : ℕ} {R E B : Type}
variable [CommRing R] [CommRing E] [CommRing B] [Algebra ℂ R] [Algebra ℂ E] [Algebra ℂ B]

/-- A finite étale torsion-label parameter over the coefficient ring, with a closed
order locus representing the retained Weil actions. The quotient is supplied by the
finite unramified torsion restriction once complex-point injectivity is known.
Source: G34 v1.5, §2.1; SGA 1 (1971), Exposé I, Prop. 5.1;
FLT at 6e837e75 (2026), Thm. `RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections`. -/
structure OrderLocus (X : PolarisedAbelianScheme g d n R) (sig : ℕ)
    (p : R →ₐ[ℂ] E) (q : E →ₐ[ℂ] B) where
  finiteLabels : p.toRingHom.Finite
  etaleLabels : p.toRingHom.Etale
  quotient : Function.Surjective q
  point : ∀ (C : Type) [CommRing C] (r : R →+* C) (Y : PolarisedAbelianScheme g d n C),
    PolarisedAbelianScheme.IsPullback r X Y → WeilStructure O star sig Y →
      SchemeHomOver (spec(r)) (spec((q.comp p).toRingHom))
  represents : WeilStructure.Represents O star sig X (spec((q.comp p).toRingHom)) point

/-- A supported analytic coefficient chart with its selected torsion labels.
At each evaluation the analytic generator belongs to the specified projective
fibre. Its algebraic realization must have the recorded labels.
Source: G34 v1.5, Definition 2.1 and §2.1; Serre, GAGA (1956), §3, Prop. 13;
SGA 1 (1971), Exposé XII, §1. -/
structure Evaluations {X : PolarisedAbelianScheme g d n R} {p : R →ₐ[ℂ] E} {q : E →ₐ[ℂ] B}
    (Z : OrderLocus X sig p q) {M : Type*} [TopologicalSpace M]
    (S : an_ReducedSpace M) (U : Set M) where
  coefficient : U → R →ₐ[ℂ] ℂ
  holomorphic : ∀ r : R, S.IsHolFun (fun x : U => coefficient x r)
  fibre : U → PolarisedAbelianScheme g d n ℂ
  pullback : ∀ x, PolarisedAbelianScheme.IsPullback (coefficient x).toRingHom X (fibre x)
  analyticAction : ∀ x, ComplexPoint (Over.mk (fibre x).f) → ComplexPoint (Over.mk (fibre x).f)
  generator : ∀ x, AnalyticGenerator sig (fibre x) (analyticAction x)
  labels : U → E →ₐ[ℂ] ℂ
  labels_continuous : ∀ r : E, Continuous (fun x : U => labels x r)
  labels_over : ∀ x, (labels x).comp p = coefficient x
  action_labels : ∀ x (w : WeilStructure O star sig (fibre x)),
    Point.map (WeilAnalyticGenerator.generator w) = analyticAction x →
    (Z.point ℂ (coefficient x).toRingHom (fibre x) (pullback x) w).1 ≫ spec(q.toRingHom) =
      spec((labels x).toRingHom)

/-- The chosen affine refinement of the order locus and its specialized order
action. Each specialization is structured on the prescribed fibre, so the same
morphism transports every ordered section.
Source: G34 v1.5, §2.1; SGA 1 (1971), Exposé XII, Thm. 5.1. -/
structure Lift {X : PolarisedAbelianScheme g d n R}
    {p : R →ₐ[ℂ] E} {q : E →ₐ[ℂ] B} {Z : OrderLocus X sig p q}
    {M : Type*} [TopologicalSpace M] {S : an_ReducedSpace M} {U : Set M}
    (a : Evaluations Z S U) where
  C : Type
  [ring : CommRing C]
  [algebra : Algebra ℂ C]
  [finiteType : Algebra.FiniteType ℂ C]
  map : B →ₐ[ℂ] C
  finite : map.toRingHom.Finite
  etale : map.toRingHom.Etale
  family : PolarisedAbelianScheme g d n C
  baseChange : PolarisedAbelianScheme.IsPullback (map.comp (q.comp p)).toRingHom X family
  order : WeilStructure O star sig family
  evaluation : U → C →ₐ[ℂ] ℂ
  labels : ∀ x, ((evaluation x).comp map).comp q = a.labels x
  holomorphic : ∀ r : C, S.IsHolFun (fun x : U => evaluation x r)
  realizes : ∀ x, ∃ w : WeilStructure O star sig (a.fibre x),
    Point.map (WeilAnalyticGenerator.generator w) = a.analyticAction x
  specializes : ∀ x (w : WeilStructure O star sig (a.fibre x)),
    Point.map (WeilAnalyticGenerator.generator w) = a.analyticAction x →
    WeilStructure.IsPullback (evaluation x).toRingHom order w

attribute [instance] Lift.ring Lift.algebra Lift.finiteType

#print axioms OrderLocus
#print axioms Evaluations
#print axioms Lift

end HodgeLean.Foundations.Library.Families.LabelledWeilOrder
