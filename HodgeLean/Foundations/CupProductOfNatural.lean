module

public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Foundations.SingularComparisonNatural
public import HodgeLean.Foundations.Library.Singular.TorusExterior
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial

@[expose] public section

/-!
# The constructed cup product is natural under pullback of complex points (P-d unit PD4, input)

`Adapters.cupProductOf X` transports the singular cup product along `cupComparison X`, the upstream
comparison `rationalCohomologyLinearEquivSingular X` rescaled by the scalar `cupScalar X` that
sends the constant class `unitClass X` to the singular unit. This file shows that the construction
is natural for every continuous map `f : Y(ℂ) → X(ℂ)` of complex points of integral smooth
projective complex varieties, with the constant-sheaf pullback `RationalSheafComparison.sheafPullback`
on cohomology:

* `sheafPullback_unitClass`: constant-sheaf pullback keeps the constant class `1`;
* `sheafPullbackLinear`: the same pullback as a `ℚ`-linear map `HQ X n →ₗ[ℚ] HQ Y n`;
* `cupScalar_eq`: the rescaling scalars of `X` and `Y` agree;
* `cupComparison_sheafPullback`: `cupComparison` intertwines constant-sheaf and singular pullback;
* `sheafPullback_cupMulti`, `sheafPullback_cupWedgeMap`: pullback commutes with iterated cup
  products of degree-one classes and with the cup–wedge map.

Nothing is claimed about other cup products on `HQ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Topology.RationalSheafComparison (sheafPullback pullbackConstantsIso)

namespace HodgeLean.Foundations.CupProductOfNatural

/-- The isomorphism `pullbackConstantsIso f A` is natural in the coefficient group `A`.
Source: Mathlib `Adjunction.leftAdjointUniq` (an isomorphism of functors); Bredon, *Sheaf Theory*,
2nd ed. (GTM 170, 1997), II.4 (citation not checked against the text). -/
theorem pullbackConstantsIso_hom_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A A' : AddCommGrpCat.{0}} (g : A ⟶ A') :
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} f).map ((TopCat.Sheaf.constantFunctor Y).map g) ≫
        (pullbackConstantsIso f A').hom =
      (pullbackConstantsIso f A).hom ≫ (TopCat.Sheaf.constantFunctor X).map g := by
  have key : ∀ α : TopCat.Sheaf.constantFunctor Y ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{0} f ≅
      TopCat.Sheaf.constantFunctor X,
      (TopCat.Sheaf.pullback AddCommGrpCat.{0} f).map ((TopCat.Sheaf.constantFunctor Y).map g) ≫
          α.hom.app A' = α.hom.app A ≫ (TopCat.Sheaf.constantFunctor X).map g :=
    fun α => α.hom.naturality g
  exact key (((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
    isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f)).leftAdjointUniq
      (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop))

/-- Constant-sheaf pullback of a degree-zero class given by a map of constant sheaves is the
degree-zero class of the same coefficient map.
Source: the definition of `sheafPullback`; Mathlib `Abelian.Ext.mapExactFunctor_mk₀`,
`Abelian.Ext.mk₀_comp_mk₀`; `pullbackConstantsIso_hom_naturality`. -/
theorem sheafPullback_mk₀_constantMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    (g : AddCommGrpCat.of (ULift ℤ) ⟶ AddCommGrpCat.of ℚ) :
    sheafPullback f 0 (Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor Y).map g)) =
      Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor X).map g) := by
  change ((Abelian.Ext.mk₀ (pullbackConstantsIso f (AddCommGrpCat.of (ULift ℤ))).inv).comp
    ((Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor Y).map g)).mapExactFunctor
      (TopCat.Sheaf.pullback AddCommGrpCat.{0} f)) (zero_add 0)).comp
      (Abelian.Ext.mk₀ (pullbackConstantsIso f (AddCommGrpCat.of ℚ)).hom) (add_zero 0) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀,
    Category.assoc, pullbackConstantsIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Constant-sheaf pullback along any continuous map of complex points keeps the constant class
`1`.
Source: upstream `fieldCohomologyClass` (`HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/
Filtration.lean`) at `2ead713`; `sheafPullback_mk₀_constantMap`. -/
theorem sheafPullback_unitClass (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) :
    sheafPullback f 0 (unitClass X) = unitClass Y := by
  unfold unitClass fieldCohomologyClass uliftIntegerToIntegerConstantSheaf
    integerToFieldConstantSheaf
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact sheafPullback_mk₀_constantMap f _

/-- Constant-sheaf pullback as a `ℚ`-linear map between the `HQ` spaces.
Source: Mathlib `AddMonoidHom.toRatLinearMap` at `sheafPullback`. -/
def sheafPullbackLinear {X Y : Over (Spec ↧ℂ)}
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (n : ℕ) :
    HQ X n →ₗ[ℚ] HQ Y n :=
  AddMonoidHom.toRatLinearMap (M := HQ X n) (M₂ := HQ Y n) (sheafPullback f n)

/-- Source: the definition `sheafPullbackLinear`. -/
theorem sheafPullbackLinear_apply {X Y : Over (Spec ↧ℂ)}
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (n : ℕ) (v : HQ X n) :
    sheafPullbackLinear f n v = sheafPullback f n v :=
  rfl

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The upstream comparison `rationalCohomologyLinearEquivSingular X n` on `HQ X n`.
Source: `RealDefs.HQ.linearEquiv`, `Foundations.rationalCohomologyLinearEquivSingular`. -/
def hqComparison (n : ℕ) :
    HQ X n ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n :=
  (HQ.linearEquiv X n).trans (rationalCohomologyLinearEquivSingular X n)

/-- The scalar by which `cupComparison X` rescales the upstream comparison: the value of
`hqComparison X 0` on `cupUnit X`, read against the singular unit.
Source: `Foundations.Singular.normalizationScalar` at the data of `Adapters.cupComparison`. -/
def cupScalar : ℚ :=
  letI := pathConnectedSpace_complexPoint X
  Singular.normalizationScalar (TopCat.of (ComplexPoint X)) (hqComparison X) (cupUnit X)

/-- `cupComparison X` is the upstream comparison divided by `cupScalar X`.
Source: the definitions `Adapters.cupComparison` and `Foundations.Singular.normalizedEquiv`. -/
theorem cupComparison_apply (n : ℕ) (v : HQ X n) :
    cupComparison X n v = (cupScalar X)⁻¹ • hqComparison X n v :=
  rfl

/-- The defining identity of `cupScalar X`.
Source: `Foundations.Singular.normalizationScalar_spec`. -/
theorem cupScalar_spec :
    cupScalar X • Singular.unit (R := ℚ) (TopCat.of (ComplexPoint X)) =
      hqComparison X 0 (cupUnit X) :=
  letI := pathConnectedSpace_complexPoint X
  Singular.normalizationScalar_spec (TopCat.of (ComplexPoint X)) (hqComparison X) (cupUnit X)

variable {X} (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- Constant-sheaf pullback keeps the constant class `1`, on `HQ`.
Source: `sheafPullback_unitClass`. -/
theorem sheafPullbackLinear_cupUnit
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) :
    sheafPullbackLinear f 0 (cupUnit X) = cupUnit Y :=
  sheafPullback_unitClass X Y f

set_option maxRecDepth 4000 in
/-- The upstream comparison intertwines constant-sheaf pullback and singular pullback along a
continuous map of complex points. Source: `comparisonSing_natural`; Bredon, *Sheaf Theory*, 2nd ed.
(GTM 170, 1997), III.1, Theorem 1.1 (checked against source). -/
theorem hqComparison_sheafPullback
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (n : ℕ) (v : HQ X n) :
    hqComparison Y n (sheafPullbackLinear f n v) =
      AlgebraicTopology.Singular.cohomologyMap ℚ n f (hqComparison X n v) := by
  have h := comparisonSing_natural Y X f n (hqComparison X n v)
  exact (congrArg (rationalCohomologyLinearEquivSingular Y n)
    (h.trans (congrArg (sheafPullback f n) ((hqComparison X n).symm_apply_apply v)))).symm.trans
      ((rationalCohomologyLinearEquivSingular Y n).apply_symm_apply _)

/-- The rescaling scalars agree along any continuous map of complex points.
Source: `cupScalar_spec` at both ends, `Foundations.Singular.cohomologyMap_unit`,
`hqComparison_sheafPullback`, `sheafPullbackLinear_cupUnit`. -/
theorem cupScalar_eq (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) :
    cupScalar X = cupScalar Y := by
  letI := pathConnectedSpace_complexPoint Y
  have h1 := congrArg (AlgebraicTopology.Singular.cohomologyMap ℚ 0 f) (cupScalar_spec X)
  rw [map_smul, Singular.cohomologyMap_unit, ← hqComparison_sheafPullback Y f 0 (cupUnit X),
    sheafPullbackLinear_cupUnit Y f, ← cupScalar_spec Y] at h1
  exact smul_left_injective ℚ (Singular.unit_ne_zero (R := ℚ) (TopCat.of (ComplexPoint Y))) h1

/-- `cupComparison` intertwines constant-sheaf pullback and singular pullback.
Source: `cupComparison_apply`, `cupScalar_eq`, `hqComparison_sheafPullback`. -/
theorem cupComparison_sheafPullback
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (n : ℕ) (v : HQ X n) :
    cupComparison Y n (sheafPullbackLinear f n v) =
      AlgebraicTopology.Singular.cohomologyMap ℚ n f (cupComparison X n v) := by
  rw [cupComparison_apply, cupComparison_apply, map_smul, cupScalar_eq Y f,
    hqComparison_sheafPullback Y f n v]

/-- Constant-sheaf pullback commutes with iterated cup products of degree-one classes.
Source: `cupComparison_sheafPullback`, `Adapters.cupComparison_cupMulti`,
`Foundations.Singular.cohomologyMap_cupMulti`. -/
theorem sheafPullback_cupMulti
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (m : ℕ) (v : Fin m → HQ X 1) :
    sheafPullbackLinear f m ((cupProductOf X).cupMulti m v) =
      (cupProductOf Y).cupMulti m (fun i => sheafPullbackLinear f 1 (v i)) := by
  apply (cupComparison Y m).injective
  rw [cupComparison_sheafPullback, cupComparison_cupMulti, cupComparison_cupMulti,
    Singular.cohomologyMap_cupMulti]
  congr 1
  funext i
  exact (cupComparison_sheafPullback Y f 1 (v i)).symm

variable {Y}

/-- Constant-sheaf pullback commutes with the cup–wedge maps of the constructed cup products.
Source: `sheafPullback_cupMulti` on pure wedges; Mathlib `exteriorPower.linearMap_ext`. -/
theorem sheafPullback_cupWedgeMap
    (f : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint X)) (m : ℕ) :
    sheafPullbackLinear f m ∘ₗ (cupProductOf X).cupWedgeMap m =
      (cupProductOf Y).cupWedgeMap m ∘ₗ exteriorPower.map m (sheafPullbackLinear f 1) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
    CupProduct.cupWedgeMap_ιMulti, exteriorPower.map_apply_ιMulti]
  exact sheafPullback_cupMulti Y f m v

end HodgeLean.Foundations.CupProductOfNatural

#print axioms HodgeLean.Foundations.CupProductOfNatural.sheafPullback_unitClass
#print axioms HodgeLean.Foundations.CupProductOfNatural.cupScalar_eq
#print axioms HodgeLean.Foundations.CupProductOfNatural.cupComparison_sheafPullback
#print axioms HodgeLean.Foundations.CupProductOfNatural.sheafPullback_cupWedgeMap
