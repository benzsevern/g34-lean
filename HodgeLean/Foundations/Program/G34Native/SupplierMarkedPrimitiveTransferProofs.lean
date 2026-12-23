module

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTower
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.SchoenTransferDefs
public import HodgeLean.Foundations.Program.SchoenCyclePushDefs
public import HodgeLean.Foundations.Program.CycleFoundationsProjectionSpan
public import HodgeLean.Foundations.Program.PrymWeilLineAssemblyCupSpanInterfaces

import HodgeLean.Foundations.Motives.CorrespondenceFoundations
import HodgeLean.Foundations.Motives.CorrespondenceGraphCohomology
import HodgeLean.Foundations.Motives.CorrespondenceHodgeRange
import HodgeLean.Foundations.Motives.CorrespondenceSmoothActionRealization
import HodgeLean.Foundations.Program.MilneScalarDescent
import HodgeLean.Foundations.Program.PrymContractionCycleSpanInterfaces

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

theorem milne_contracted_class_mem_aux
    (A B : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d p q t k : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hcup : 2 * p + 2 * q = 2 * t) (htotal : 2 * t = 2 * k + 2 * d)
    (z : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * p))
    (dual : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * q))
    (hz : z ∈ (cfd_cycleSpan (A ⊗ B) p).baseChange ℂ)
    (hdual : dual ∈ (cfd_cycleSpan (A ⊗ B) q).baseChange ℂ)
    (x : ℂ ⊗[ℚ] HQ A (2 * k)) (a : ℂ) (ha : a ≠ 0)
    (hpair : ((cfd_projection A B d I (2 * k)).comp
        (HQ.castEquiv (A ⊗ B) htotal).toLinearMap).baseChange ℂ
      ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x) :
    x ∈ (cfd_cycleSpan A k).baseChange ℂ := by
  have hprod : (cupProductOf (A ⊗ B)).cupC hcup z dual ∈
      (cfd_cycleSpan (A ⊗ B) t).baseChange ℂ := by
    rw [g32c_cycleSpan_eq] at hz hdual ⊢
    exact g32c_cupC_span (A ⊗ B) p q t hcup z dual hz hdual
  let projection := (cfd_projection A B d I (2 * k)).comp
    (HQ.castEquiv (A ⊗ B) htotal).toLinearMap
  have hmap : ((cfd_cycleSpan (A ⊗ B) t).baseChange ℂ).map
      (projection.baseChange ℂ) ≤ (cfd_cycleSpan A k).baseChange ℂ := by
    rw [m2_map_baseChange]
    exact Submodule.baseChange_mono ℂ (cfd_projection_span_map_le A B d t k hd I htotal)
  have hm : projection.baseChange ℂ ((cupProductOf (A ⊗ B)).cupC hcup z dual) ∈
      (cfd_cycleSpan A k).baseChange ℂ := hmap (Submodule.mem_map_of_mem hprod)
  change projection.baseChange ℂ ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x at hpair
  rw [hpair] at hm
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using
    ((cfd_cycleSpan A k).baseChange ℂ).smul_mem a⁻¹ hm

theorem cfd_smooth_projective_morphism_pullback_span_aux
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (k : ℕ) :
    (cfd_cycleSpan Z k).map (homPullback f (2 * k)) ≤ cfd_cycleSpan X k := by
  rw [g32c_cycleSpan_eq, g32c_cycleSpan_eq]
  rintro _ ⟨v, hv, rfl⟩
  by_cases hX : k ≤ TopologicalSpace.dim X.left
  · by_cases hZ : k ≤ TopologicalSpace.dim Z.left
    · have hvRange : v ∈ Set.range (fun a : Motives.chowPiece Z.left (k : ℤ) =>
          Motives.realize Z k a.val) := by
        rw [Motives.realize_range Z _ k rfl hZ]
        exact hv
      obtain ⟨a, rfl⟩ := hvRange
      let graph := Motives.cycleQuotient (gagam_product Z X).left
        (a2_transpose (a2_graphCorr f))
      have hgraph : graph ∈ Motives.chowPiece (gagam_product Z X).left
          (TopologicalSpace.dim Z.left : ℤ) :=
        Motives.tgraph_mem_piece X Z _ _ rfl rfl f
      obtain ⟨hpiece, hrealize⟩ :=
        Motives.action_realization_via_smooth_projection Z X _ _ k k _ rfl rfl
          hX rfl graph hgraph a.val a.property
      have haction := Motives.cohomAction_tgraph X Z _ _ rfl rfl f k hX
        (Motives.realize Z k a.val)
      change Motives.cohomAction Z X _ _ k k _ hX rfl graph
        (Motives.realize Z k a.val) = _ at haction
      rw [← haction, ← hrealize]
      have hw : Motives.realize X k (Motives.chowAction Z X graph a.val) ∈
          Set.range (fun b : Motives.chowPiece X.left (k : ℤ) =>
            Motives.realize X k b.val) := ⟨⟨_, hpiece⟩, rfl⟩
      rw [Motives.realize_range X _ k rfl hX] at hw
      exact hw
    · rw [Motives.even_class_eq_zero_above_dimension Z k (Nat.lt_of_not_ge hZ) v, map_zero]
      exact Submodule.zero_mem _
  · rw [Motives.even_class_eq_zero_above_dimension X k (Nat.lt_of_not_ge hX)
      (homPullback f (2 * k) v)]
    exact Submodule.zero_mem _

namespace SupplierDeterminant

theorem supplier_primitive_transfer_of_signed_products_aux
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A B : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A)
    (himage : (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k)) ≤
      (cyc_classSpace (cupProductOf A) coords).map
        (homPullback (s4_sum f (h + 1)) (2 * k)))
    (d p q t : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hcup : 2 * p + 2 * q = 2 * t) (htotal : 2 * t = 2 * k + 2 * d)
    (hproducts : ∀ x ∈ (cyc_classSpace (cupProductOf A) coords).baseChange ℂ,
      ∃ (z : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * p))
        (dual : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * q)) (a : ℂ),
        z ∈ (cfd_cycleSpan (A ⊗ B) p).baseChange ℂ ∧
        dual ∈ (cfd_cycleSpan (A ⊗ B) q).baseChange ℂ ∧ a ≠ 0 ∧
        ((cfd_projection A B d I (2 * k)).comp
        (HQ.castEquiv (A ⊗ B) htotal).toLinearMap).baseChange ℂ
          ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x) :
    (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k)) ≤
      cfd_cycleSpan (g3_power R.Y (h + 1)) k := by
  have hclasses : cyc_classSpace (cupProductOf A) coords ≤ cfd_cycleSpan A k := by
    intro v hv
    have hvC : (1 : ℂ) ⊗ₜ[ℚ] v ∈ (cyc_classSpace (cupProductOf A) coords).baseChange ℂ :=
      Submodule.tmul_mem_baseChange_of_mem 1 hv
    obtain ⟨z, dual, a, hz, hdual, ha, hpair⟩ := hproducts _ hvC
    have hm := milne_contracted_class_mem_aux A B d p q t k hd I hcup htotal
      z dual hz hdual ((1 : ℂ) ⊗ₜ[ℚ] v) a ha hpair
    let cycles := cfd_cycleSpan A k
    have hker : LinearMap.ker (cycles.mkQ.baseChange ℂ) = cycles.baseChange ℂ := by
      rw [m2_ker_baseChange, Submodule.ker_mkQ]
    have hmKer : v ∈ ((LinearMap.ker (cycles.mkQ.baseChange ℂ)).restrictScalars ℚ).comap
        (TensorProduct.mk ℚ ℂ (HQ A (2 * k)) 1) := by
      rw [hker]
      exact hm
    rwa [m2_ker_baseChange_preimage, Submodule.ker_mkQ] at hmKer
  exact himage.trans ((Submodule.map_mono hclasses).trans
    (cfd_smooth_projective_morphism_pullback_span_aux (s4_sum f (h + 1)) k))

end SupplierDeterminant

end HodgeLean.Foundations.Program

#print axioms HodgeLean.Foundations.Program.milne_contracted_class_mem_aux
#print axioms HodgeLean.Foundations.Program.cfd_smooth_projective_morphism_pullback_span_aux
#print axioms HodgeLean.Foundations.Program.SupplierDeterminant.supplier_primitive_transfer_of_signed_products_aux
