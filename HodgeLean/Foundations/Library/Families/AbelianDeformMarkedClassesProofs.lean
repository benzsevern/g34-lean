module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC6Fill

/-! # Proof target for marked smooth lifts over split square-zero extensions -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

set_option maxHeartbeats 400000 in
theorem split_markedSmoothLift_classes_aux
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] [IsSeparated f] [QuasiCompact f] (K : X.OrderedAffineCover) :
    let H := (derivationCech f k K).homology 1
    ∃ ξ : ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I], MarkedSmoothLift f (π[k, I]) → H ⊗[k] I,
      (∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I], Function.Surjective (ξ I)) ∧
      (∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] (x y : MarkedSmoothLift f (π[k, I])),
        ξ I x = ξ I y ↔
          ∃ e : x.Y ≅ y.Y, e.hom ≫ y.g = x.g ∧ x.reduction ≫ e.hom = y.reduction) ∧
      (∀ (I J : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I] [AddCommGroup J] [Module k J]
        [Module.Finite k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
        (x : MarkedSmoothLift f (π[k, I])) (y : MarkedSmoothLift f (π[k, J])),
        (∃ c : y.Y ⟶ x.Y,
          IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction) →
        ξ J y = TensorProduct.map LinearMap.id φ (ξ I x)) ∧
      ∀ (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
        [Module kᵐᵒᵖ I] [IsCentralScalar k I],
        let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom (π[k, I])))
          (RingHom.ker (π[k, I])) K
        ∃ (A : LiftAtlas (π[k, I]) f K) (e : A.Transitions) (x₀ : MarkedSmoothLift f (π[k, I]))
          (p : x₀.Y ⟶ X) (compare : (H ⊗[k] I) ≃+ C.homology 1),
          IsPullback p x₀.g f (SquareZero.toBase k I) ∧ x₀.reduction ≫ p = 𝟙 X ∧ ξ I x₀ = 0 ∧
          e.IsCocycle ∧ e.Realizes x₀ ∧
          ∀ x : MarkedSmoothLift f (π[k, I]), ∃ (e' : A.Transitions) (z : C.cycles 1),
            e'.IsCocycle ∧ e'.Realizes x ∧ e.ChangesBy e' z ∧ compare (ξ I x) = (C.homologyπ 1).hom z := by
  intro H
  refine ⟨fun I _ _ _ _ _ x => AbelianDeformMarkedClassesC6Fill.classOf
      (AbelianDeformMarkedClassesC6Fill.refData f K I) x,
    fun I _ _ _ _ _ => AbelianDeformMarkedClassesC6Fill.classOf_surjective
      (AbelianDeformMarkedClassesC6Fill.refData f K I),
    fun I _ _ _ _ _ x y => AbelianDeformMarkedClassesC6Fill.classOf_eq_iff
      (AbelianDeformMarkedClassesC6Fill.refData f K I) x y,
    fun I J _ _ _ _ _ _ _ _ _ _ φ x y hc => AbelianDeformMarkedClassesC6Fill.classOf_baseChange
      (AbelianDeformMarkedClassesC6Fill.refData f K I)
      (AbelianDeformMarkedClassesC6Fill.refData f K J) φ x y hc,
    fun I _ _ _ _ _ => ?_⟩
  intro C
  let R := AbelianDeformMarkedClassesC6Fill.refData f K I
  refine ⟨R.A, R.e, R.x₀, R.p, R.compare, R.hp, R.hpr,
    AbelianDeformMarkedClassesC6Fill.classOf_reference R, R.he, R.hre, fun x => ?_⟩
  obtain ⟨he', hre', hz⟩ := AbelianDeformMarkedClassesC6Fill.change_spec R x
  exact ⟨(AbelianDeformMarkedClassesC6Fill.change R x).1,
    (AbelianDeformMarkedClassesC6Fill.change R x).2, he', hre', hz,
    AbelianDeformMarkedClassesC6Fill.compare_classOf R x⟩

#print axioms split_markedSmoothLift_classes_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
