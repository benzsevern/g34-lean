module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46
public import HodgeLean.Foundations.Library.Abelian.OrderedProductKunneth
import all HodgeLean.Papers.G34.Assembly.Prop46

/-! # Proofs for P-1: the rational external product as a torus class (`Prop46Kunneth`) -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- The complexified ordered cup of classes that are torus classes is the torus class of the
ordered product. -/
private theorem cupInOrder_eq_classOf {r : ℕ} (Q : Fin r → AbelianQuotient.Variety) :
    ∀ {n : ℕ} (p : Fin n → ℕ) (c : ∀ j, HQ (orderedProductVariety Q).X (p j))
      (y : Fin n → ExteriorAlgebra ℂ (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1)),
      (∀ j, y j ∈ ⋀[ℂ]^(p j) (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1)) →
      (∀ j, (1 : ℂ) ⊗ₜ[ℚ] c j = orderedProduct_classOf Q (p j) (y j)) →
      (1 : ℂ) ⊗ₜ[ℚ] cupInOrder (orderedProductVariety Q).X
          (cupProductOf (orderedProductVariety Q).X) p c =
        orderedProduct_classOf Q (∑ j, p j) (List.ofFn y).prod
  | 0, p, c, y, _, _ => by
    change (1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (orderedProductVariety Q).X (Fin.sum_univ_zero p).symm
        (unitClass (orderedProductVariety Q).X) = _
    rw [List.ofFn_zero, List.prod_nil,
      ← OrderedProductKunneth.orderedProduct_classOf_cast Q (Fin.sum_univ_zero p).symm 1,
      OrderedProductKunneth.orderedProduct_classOf_one]
    exact (LinearMap.baseChange_tmul _ _ _).symm
  | n + 1, p, c, y, hy, hc => by
    change (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (orderedProductVariety Q).X).cup
        (Fin.sum_univ_succ p).symm (c 0)
          (cupInOrder (orderedProductVariety Q).X (cupProductOf (orderedProductVariety Q).X)
            (fun j => p j.succ) (fun j => c j.succ)) = _
    have ih := cupInOrder_eq_classOf Q (fun j => p j.succ) (fun j => c j.succ)
      (fun j => y j.succ) (fun j => hy _) (fun j => hc _)
    have hrest : (List.ofFn fun j => y j.succ).prod ∈
        ⋀[ℂ]^(∑ j : Fin n, p j.succ) (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1) := by
      have h := SetLike.list_prod_ofFn_mem_graded
        (A := fun k : ℕ => ⋀[ℂ]^k (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1))
        (fun j => p j.succ) (fun j => y j.succ) (fun j => hy _)
      rwa [List.sum_ofFn] at h
    have e := CupProduct.cupC_tmul (cupProductOf (orderedProductVariety Q).X)
      (Fin.sum_univ_succ p).symm 1 1 (c 0)
        (cupInOrder (orderedProductVariety Q).X (cupProductOf (orderedProductVariety Q).X)
          (fun j => p j.succ) (fun j => c j.succ))
    rw [one_mul] at e
    rw [← e, hc 0, ih, OrderedProductKunneth.orderedProduct_classOf_cupC Q _ _ _ (hy 0) hrest,
      List.ofFn_succ, List.prod_cons]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
public theorem rationalExternal_eq_classOf_aux {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (p : Fin r → ℕ) (a : ∀ j, HQ (Q j).X (p j))
    (x : ∀ j, ⋀[ℂ]^(p j) (ℂ ⊗[ℚ] HQ (Q j).X 1))
    (hx : ∀ j, f1575ExteriorCohomology (torusCohomology_cupProductOf (Q j).X) (p j) (x j) =
      (1 : ℂ) ⊗ₜ[ℚ] a j) :
    (1 : ℂ) ⊗ₜ[ℚ] rationalExternal Q p a =
      orderedProduct_classOf Q (∑ j, p j)
        (List.ofFn fun j => ExteriorAlgebra.map
          (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))).prod := by
  have hmem : ∀ j, ExteriorAlgebra.map (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
      (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1)) ∈
        ⋀[ℂ]^(p j) (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1) := by
    intro j
    have hj := (exteriorPower.map (p j)
      (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j) (x j)).2
    rw [exteriorPower.coe_map] at hj
    exact hj
  have hc : ∀ j, (1 : ℂ) ⊗ₜ[ℚ] homPullback (cfd_proj r (fun i => (Q i).X) j) (p j) (a j) =
      orderedProduct_classOf Q (p j) (ExteriorAlgebra.map
        (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
          (x j : ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (Q j).X 1))) := by
    intro j
    have hsub : (⟨_, hmem j⟩ : ⋀[ℂ]^(p j) (∀ i, ℂ ⊗[ℚ] HQ (Q i).X 1)) =
        exteriorPower.map (p j) (LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (Q i).X 1) j) (x j) :=
      Subtype.ext (exteriorPower.coe_map _ _).symm
    have hpush : exteriorPower.map (p j)
        ((homPullback (cfd_proj r (fun i => (Q i).X) j) 1).baseChange ℂ) (x j) =
          exteriorPower.map (p j) (orderedProduct_one Q) ⟨_, hmem j⟩ := by
      rw [hsub, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
        OrderedProductKunneth.orderedProduct_one_comp_single]
    refine ((LinearMap.baseChange_tmul _ _ _).symm.trans ?_).trans
      (OrderedProductKunneth.orderedProduct_classOf_eq_torus Q (p j) _ (hmem j)).symm
    rw [← hx j, OrderedProductKunneth.f1575ExteriorCohomology_homPullback]
    exact congrArg (f1575ExteriorCohomology
      (torusCohomology_cupProductOf (orderedProductVariety Q).X) (p j)) hpush
  exact cupInOrder_eq_classOf Q p _ _ hmem hc

end HodgeLean.Foundations.Program.G34Native.Prop46
