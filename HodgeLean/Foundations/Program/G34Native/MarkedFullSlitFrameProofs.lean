module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameDefs

import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplit

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame

set_option maxHeartbeats 400000 in
theorem split_of_common_columns_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (hcols : HasColumns D)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hne : hp_embed QuadraticAlgebra.omega ≠ -hp_embed QuadraticAlgebra.omega)
    (hstable : ∀ (t : marked_smoothing_domain W) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (t : marked_smoothing_domain W) left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain W) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val))) :
    let frame := fun left ↦ boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
    ∀ t : marked_smoothing_domain W, plane D t.val (hscale t) =
      (LinearMap.range (frame true t.val).toLinearMap).map (embed D true) ⊔
      (LinearMap.range (frame false t.val).toLinearMap).map (embed D false) := by
  intro frame t
  let P := plane D t.val (hscale t)
  let A : Module.End ℂ (D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :=
    marked_diagonal_operator D
  let a := hp_embed QuadraticAlgebra.omega
  let S := synthesis D hcols t.val
  let σ := hcols.choose_spec.2.2.choose
  let z := boundary_principalLift ⟨pullback D t.val, hscale t⟩
  have hz : (boundary_cover 17 z).val = pullback D t.val :=
    congrArg Subtype.val (boundary_cover_principalLift ⟨_, hscale t⟩)
  have hspan : Submodule.span ℂ (Set.range fun i ↦ σ i (pullback D t.val)) = P := by
    have hmem : (boundary_cover 17 z).val ∈ hcols.choose := by
      rw [hz]
      exact hcols.choose_spec.2.1 t
    have heq := hcols.choose_spec.2.2.choose_spec.2.2 z hmem
    rw [hz] at heq
    exact heq
  have hS (c : _) : S c = ∑ i, c i • σ i (pullback D t.val) := by
    simp only [S, synthesis, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, σ]
  have hsource : LinearMap.range S = P := by
    rw [← hspan]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [hS]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      classical
      refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
      simp only [hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hstableP : ∀ x ∈ P, A x ∈ P := hstable t
  have hsplit := submodule_eq_sup_inf_eigenspaces_of_quadratic A a (-a) hne P hstableP
    (fun x _ ↦ marked_root_reference_quadratic D hp_embed x)
  have hsigned (left : Bool) :
      (LinearMap.range (frame left t.val).toLinearMap).map (embed D left) =
        P ⊓ A.eigenspace (if left then a else -a) := by
    let F := projected D hcols left
    let R := frame left t.val
    let b := if left then a else -a
    let Q := marked_root_limit_projector D b
    have hb : b - (-b) ≠ 0 := by
      apply sub_ne_zero.mpr
      cases left
      · simpa only [b, Bool.false_eq_true, ite_false, neg_neg] using Ne.symm hne
      · exact hne
    have hinj : Function.Injective R.toLinearMap := by
      intro x y hxy
      exact (ContinuousLinearMap.isUnit_iff_bijective.mp (hunit t left)).1
        (congrArg Prod.fst hxy)
    have hle : LinearMap.range R.toLinearMap ≤ LinearMap.range (F t.val).toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have hrange : LinearMap.range R.toLinearMap = LinearMap.range (F t.val).toLinearMap := by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
      simpa only [Module.finrank_self, mul_one, Fintype.card_fin] using hrank t left
    change (LinearMap.range R.toLinearMap).map (embed D left) = P ⊓ A.eigenspace b
    rw [hrange]
    have happly (c : _) : embed D left (F t.val c) = Q (S c) := by
      change ((mark D left) ((mark D left).symm ⟨Q (S c), projector_mem D left (S c)⟩)).val =
        Q (S c)
      rw [LinearEquiv.apply_symm_apply]
    apply le_antisymm
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      change embed D left (F t.val c) ∈ P ⊓ A.eigenspace b
      rw [happly c]
      have hc : S c ∈ P := by
        rw [← hsource]
        exact LinearMap.mem_range_self S c
      exact ⟨P.smul_mem _ (P.sub_mem (hstableP _ hc) (P.smul_mem _ hc)),
        projector_mem D left (S c)⟩
    · intro x hx
      have hxS : x ∈ LinearMap.range S := by
        rw [hsource]
        exact hx.1
      obtain ⟨c, hc⟩ := hxS
      refine ⟨F t.val c, LinearMap.mem_range_self _ _, ?_⟩
      rw [happly c, hc]
      have heig : A x = b • x := Module.End.mem_eigenspace_iff.mp hx.2
      change (b - (-b))⁻¹ • (A x - (-b) • x) = x
      rw [heig, ← sub_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
  calc
    P = (P ⊓ A.eigenspace a) ⊔ (P ⊓ A.eigenspace (-a)) := hsplit
    _ = _ := congrArg₂ (· ⊔ ·) (hsigned true).symm (hsigned false).symm

#print axioms split_of_common_columns_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame
