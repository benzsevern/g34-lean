module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesProofs

/-!
# Marked smooth lift classes

The implication from smooth separated schemes over a field gives Čech
coordinates for split finite square-zero coefficients. The coordinates use
the supplied affine cover and the split reference lift.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

set_option maxHeartbeats 400000 in
/-- A marked smooth lift has a Čech derivation class relative to the split
reference. Those classes classify the lifts and commute with coefficient maps.
Source: Stacks Project (2026), Lemmas 92.21.1 (Tag 08UZ) and 37.11.7 (Tag 02H6),
and §90.17 (Tag 06JD), checked against source. -/
theorem split_markedSmoothLift_classes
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
            e'.IsCocycle ∧ e'.Realizes x ∧ e.ChangesBy e' z ∧ compare (ξ I x) = (C.homologyπ 1).hom z :=
  split_markedSmoothLift_classes_aux f K

#print axioms split_markedSmoothLift_classes

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
