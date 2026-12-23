module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductInvariantLift

/-! # Proofs for fixedness from decomposable wedges -/

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_class_fixed_of_decomposable_aux
    {r n : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (C : ⋀[ℂ]^n V →ₗ[ℂ] ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hgen : ∀ u ∈ S, ∀ (v : Fin n → V)
      (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)),
      orderedProduct_class A c w = C (exteriorPower.ιMulti ℂ n v) →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) =
          C (exteriorPower.ιMulti ℂ n v)) :
    ∀ t : ⋀[ℂ]^n V, ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c w = C t →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ _) = C t := by
  let P := (orderedProductVariety A).X
  letI := (torusCohomology_cupProductOf P).finite
  let cup := ((cupProductOf P).cupWedgeMap (2 * c)).baseChange ℂ
  let compare :=
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ P 1) (2 * c)).symm
  let realize := cup.comp (compare.toLinearMap.comp
    (exteriorPower.map (2 * c) (orderedProduct_one A)))
  have hrealize (w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
      orderedProduct_class A c w = realize w := by
    unfold orderedProduct_class
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
    rfl
  let equiv := LinearEquiv.ofBijective realize
    (funext hrealize ▸ orderedProduct_homogeneous_class_bijective A c)
  intro t u hu w hw
  let action := exteriorPower.map (2 * c) (act u)
  let transported := equiv.toLinearMap.comp (action.comp equiv.symm.toLinearMap)
  have hlift (x : ℂ ⊗[ℚ] HQ P (2 * c)) :
      orderedProduct_class A c (equiv.symm x) = x :=
    (hrealize (equiv.symm x)).trans (equiv.apply_symm_apply x)
  have htransported : transported.comp C = C := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let x := C (exteriorPower.ιMulti ℂ n v)
    change realize (action (equiv.symm x)) = x
    rw [← hrealize]
    exact hgen u hu v (equiv.symm x) (hlift x)
  have hw' : equiv w = C t := (hrealize w).symm.trans hw
  have heq : equiv.symm (C t) = w :=
    (congrArg equiv.symm hw').symm.trans (equiv.symm_apply_apply w)
  have hvalue := LinearMap.congr_fun htransported t
  change realize (action (equiv.symm (C t))) = C t at hvalue
  rw [heq, ← hrealize] at hvalue
  exact hvalue

#print axioms orderedProduct_class_fixed_of_decomposable_aux

end HodgeLean.Foundations
