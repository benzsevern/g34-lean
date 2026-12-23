module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCoordinatesProofs

/-!
# Translation coordinates for marked abelian lifts

Two statements. The first is the implication from a group law on a scheme
locally of finite type over a field to a translation trivialization of its
derivation presheaf: derivations are structure sections tensored with the
Lie space, compatibly with restriction. The second gives, for an abelian
variety with a marked endomorphism and a line bundle, one linear coordinate
equivalence on degree-one derivation cohomology in which both the generator
equation and the wedge equation characterize the two extensions on every
marked lift.

The class map `ξ` is fixed by its hypotheses only up to a linear automorphism
of the cohomology, so the coordinate equivalence depends on `ξ`. Both criteria
are therefore stated with one shared equivalence.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open CerednikDrinfeld.QM (pushPt)

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

set_option maxHeartbeats 400000 in
/-- For a group law on a scheme locally of finite type over a field, the
presheaf of derivations is isomorphic to the structure sections tensored with
the Lie space, compatibly with restriction. The isomorphism comes from
translation-invariant derivations.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011 draft),
Ch. III, Prop. 3.15 (invariant differentials, checked against source). -/
theorem translation_trivializes_derivationPresheaf
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) :
    Nonempty (derivationPresheaf X.hom k ≅
      structureSections X ⋙ MonoidalCategory.tensorRight (ModuleCat.of k (Lie X G))) :=
  translation_trivializes_derivationPresheaf_aux X G

set_option maxHeartbeats 400000 in
/-- One linear coordinate equivalence on degree-one derivation cohomology,
with values in structure cohomology tensored with the Lie space, in which the
generator equation characterizes extension of the marked endomorphism and
the wedge equation characterizes extension of the line, on every marked lift.
Source: G34 v1.5 §2.1 (checked against source). -/
theorem markedAbelianLift_generator_wedge_coordinates
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (G : RelativeGroupLaw k X.hom) (hcomm : G.IsCommutative)
    (j : X ⟶ X)
    (hj : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of k)) (p q : SchemeHomOver t X.hom),
      pushPt j.left (Over.w j) (G.mul t p q) =
        G.mul t (pushPt j.left (Over.w j) p) (pushPt j.left (Over.w j) q))
    {K L : X.left.OrderedAffineCover} (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
    (M : X.left.Modules) (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ M)) (C : TranslationCocycle X G g)
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left)
    (κ : Lie X G ≃ₗ[k] (structureCech X K).homology 1) (hκ : κ.toLinearMap = C.onH)
    (ξ : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I],
      MarkedSmoothLift X.hom (π[k, I]) → (derivationCech X.hom k K).homology 1 ⊗[k] I)
    (hbase : ∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
      [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
      (x : MarkedSmoothLift X.hom (π[k, I])) (y : MarkedSmoothLift X.hom (π[k, J])),
      (∃ c : y.Y ⟶ x.Y,
        IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction) →
      ξ J y = TensorProduct.map LinearMap.id φ (ξ I x))
    (hcocycle : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
      [Module kᵐᵒᵖ I] [IsCentralScalar k I],
      let H := (derivationCech X.hom k K).homology 1
      let E := derivationCech (X.hom ≫ Spec.map (CommRingCat.ofHom (π[k, I])))
        (RingHom.ker (π[k, I])) K
      ∃ (A : LiftAtlas (π[k, I]) X.hom K) (e : A.Transitions)
        (x₀ : MarkedSmoothLift X.hom (π[k, I])) (p : x₀.Y ⟶ X.left)
        (compare : (H ⊗[k] I) ≃+ E.homology 1),
        IsPullback p x₀.g X.hom (SquareZero.toBase k I) ∧ x₀.reduction ≫ p = 𝟙 X.left ∧
        ξ I x₀ = 0 ∧ e.IsCocycle ∧ e.Realizes x₀ ∧
        ∀ x : MarkedSmoothLift X.hom (π[k, I]), ∃ (e' : A.Transitions) (z : E.cycles 1),
          e'.IsCocycle ∧ e'.Realizes x ∧ e.ChangesBy e' z ∧ compare (ξ I x) = (E.homologyπ 1).hom z) :
    let H := (derivationCech X.hom k K).homology 1
    let W := (structureCech X K).homology 1
    let T := Lie X G
    ∃ e : H ≃ₗ[k] W ⊗[k] T,
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] (x : MarkedSmoothLift X.hom (π[k, I])),
        let z := TensorProduct.map e.toLinearMap LinearMap.id (ξ I x)
        ((TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z =
            TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z) ↔
          ∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j.left ≫ x.reduction = x.reduction ≫ j') ∧
        (AbelianDeformJointLift.wedgeTwist κ.toLinearMap z = 0 ↔
          ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
            Polarisation.LocIsoOnBase X.hom ((Scheme.Modules.pullback x.reduction).obj M') M) :=
  markedAbelianLift_generator_wedge_coordinates_aux X G hcomm j hj F R M g hg C U hU D hD κ hκ ξ
    hbase hcocycle

#print axioms translation_trivializes_derivationPresheaf
#print axioms markedAbelianLift_generator_wedge_coordinates

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
