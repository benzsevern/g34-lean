module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMilne
import HodgeLean.Foundations.Program.CycleFoundationsFiniteCohomology
import HodgeLean.Foundations.Program.CompensationAssemblyContraction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Proofs for ordered-product invariant lifts -/

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations

open Program

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem orderedProduct_one_bijective
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) :
    Function.Bijective (orderedProduct_one A) := by
  let X := fun j => (A j).X
  let f := cfd_oneMap r X (cfd_product r X) (cfd_proj r X)
  let e := TensorProduct.piRight ℚ ℂ ℂ (fun j => HQ (X j) 1)
  have hcomp : orderedProduct_one A ∘ₗ e.toLinearMap = f.baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, orderedProduct_one, f, X, cfd_oneMap,
      LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sum]
  let eQ := LinearEquiv.ofBijective f (cfd_oneMap_product_bijective r X)
  have hbase : Function.Bijective (f.baseChange ℂ) :=
    (LinearEquiv.baseChange ℚ ℂ _ _ eQ).bijective
  rw [← hcomp] at hbase
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp hbase

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_homogeneous_class_bijective_aux
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ) :
    Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))) := by
  let P := (orderedProductVariety A).X
  let T := torusCohomology_cupProductOf P
  letI := T.finite
  let n := 2 * c
  have hwedge : Function.Bijective (exteriorPower.map n (orderedProduct_one A)) :=
    ⟨exteriorPower.map_injective_field (orderedProduct_one_bijective A).injective,
      exteriorPower.map_surjective (orderedProduct_one_bijective A).surjective⟩
  have hcup : Function.Bijective (((cupProductOf P).cupWedgeMap n).baseChange ℂ) := by
    have heq : (T.cupWedgeEquiv n).toLinearMap = (cupProductOf P).cupWedgeMap n :=
      LinearMap.ext fun v => TorusCohomology.cupWedgeEquiv_apply T n v
    rw [← heq]
    exact (LinearEquiv.baseChange ℚ ℂ _ _ (T.cupWedgeEquiv n)).bijective
  let cup := ((cupProductOf P).cupWedgeMap n).baseChange ℂ
  let compare := (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ P 1) n).symm
  let wedge := exteriorPower.map n (orderedProduct_one A)
  have hrealize :
      (fun w : ⋀[ℂ]^n (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
        orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))) =
      (cup : _ → _) ∘ ((compare : _ → _) ∘ (wedge : _ → _)) := by
    funext w
    unfold orderedProduct_class
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
    rfl
  rw [hrealize]
  exact hcup.comp (compare.bijective.comp hwedge)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProduct_fixed_lift_of_class_fixed_aux
    {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (c : ℕ)
    {U : Type*} (S : Set U) (act : U → Module.End ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (ξ : ℂ ⊗[ℚ] HQ (orderedProductVariety A).X (2 * c))
    (hclass : Function.Bijective (fun w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1) =>
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))))
    (hfixed : ∀ u ∈ S, ∀ w : ⋀[ℂ]^(2 * c) (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      orderedProduct_class A c (w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ →
      orderedProduct_class A c
        (exteriorPower.map (2 * c) (act u) w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = ξ) :
    ∃ t : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1),
      (∀ u ∈ S, ExteriorAlgebra.map (act u) t = t) ∧ orderedProduct_class A c t = ξ := by
  obtain ⟨w, hw⟩ := hclass.surjective ξ
  refine ⟨w, ?_, hw⟩
  intro u hu
  have heq : exteriorPower.map (2 * c) (act u) w = w :=
    hclass.injective ((hfixed u hu w hw).trans hw.symm)
  rw [← cq_exteriorPower_map_coe, heq]

#print axioms orderedProduct_homogeneous_class_bijective_aux
#print axioms orderedProduct_fixed_lift_of_class_fixed_aux

end HodgeLean.Foundations
