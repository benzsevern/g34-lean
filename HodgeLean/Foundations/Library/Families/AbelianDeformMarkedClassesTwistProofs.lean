module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCoordinates
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective

/-! # Proof target for the Čech coordinates of the two abelian lift criteria

Split out of `AbelianDeformMarkedClassesProofs` so that the marked smooth lift
classes do not import the open generator and wedge coordinates. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open CerednikDrinfeld.QM (pushPt)

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

namespace AbelianDeformMarkedClassesTwistProofs

/-- A marked smooth lift of a proper scheme over a split square-zero extension
of a field is proper: the base map is a surjective closed immersion. -/
private theorem isProper_markedSmoothLift_of_isProper
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (x : MarkedSmoothLift f (π[k, I])) : IsProper x.g := by
  have hπ : Function.Surjective (π[k, I]) := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π[k, I]))) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have : Surjective (Spec.map (CommRingCat.ofHom (π[k, I]))) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ]
    change Set.range (PrimeSpectrum.comap (π[k, I])) = Set.univ
    rw [range_comap_of_surjective _ (π[k, I]) hπ, Set.eq_univ_iff_forall]
    intro q
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    have ha0 : a.fst = 0 := RingHom.mem_ker.1 ha
    have hsq : a * a = 0 := by
      ext
      · simp [ha0]
      · simp [ha0]
    exact (q.isPrime.mem_or_mem (by rw [hsq]; exact q.asIdeal.zero_mem)).elim id id
  exact (AlgebraicGeometry.isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
    _ x.pullback).2.2.2.2 inferInstance inferInstance

end AbelianDeformMarkedClassesTwistProofs

#print axioms AbelianDeformMarkedClassesTwistProofs.isProper_markedSmoothLift_of_isProper

set_option maxHeartbeats 400000 in
theorem split_markedAbelianLift_twist_coordinates_aux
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
    let S := structureSections X ⋙ MonoidalCategory.tensorRight (ModuleCat.of k T)
    ∃ (e : H ≃ₗ[k] W ⊗[k] T) (θ : derivationPresheaf X.hom k ≅ S)
      (μ : ((cechComplexFunctor K.U).obj S).homology 1 ≃ₗ[k] W ⊗[k] T),
      e.toLinearMap = μ.toLinearMap.comp
        (HomologicalComplex.homologyMap ((cechComplexFunctor K.U).map θ.hom) 1).hom ∧
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] (x : MarkedSmoothLift X.hom (π[k, I])),
        let z := TensorProduct.map e.toLinearMap LinearMap.id (ξ I x)
        IsProper x.g ∧
        ((TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id z =
            TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id z) ↔
          ∃ j' : x.Y ⟶ x.Y, j' ≫ x.g = x.g ∧ j.left ≫ x.reduction = x.reduction ≫ j') ∧
        (AbelianDeformJointLift.wedgeTwist κ.toLinearMap z = 0 ↔
          ∃ M' : x.Y.Modules, Scheme.Modules.IsInvertible M' ∧
            Polarisation.LocIsoOnBase X.hom ((Scheme.Modules.pullback x.reduction).obj M') M) := by
  intro H W T S
  obtain ⟨θ⟩ := translation_trivializes_derivationPresheaf X G
  obtain ⟨e, he⟩ := markedAbelianLift_generator_wedge_coordinates X G hcomm j hj F R M g hg C U hU
    D hD κ hκ ξ hbase hcocycle
  let φ := (HomologicalComplex.homologyFunctor _ _ 1).mapIso ((cechComplexFunctor K.U).mapIso θ)
  refine ⟨e, θ, φ.toLinearEquiv.symm.trans e, ?_, fun I _ _ _ _ _ x =>
    ⟨AbelianDeformMarkedClassesTwistProofs.isProper_markedSmoothLift_of_isProper X.hom I x, he I x⟩⟩
  refine LinearMap.ext fun h => ?_
  change e h = e (φ.toLinearEquiv.symm (φ.toLinearEquiv h))
  rw [LinearEquiv.symm_apply_apply]

#print axioms split_markedAbelianLift_twist_coordinates_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
