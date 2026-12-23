module

public import HodgeLean.Foundations.Program.G34Native.SupplierMarkedPrimitiveTransferProofs
import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

/-!
# Signed Milne contraction and marked primitive transfer

This is an implication from algebraic signed product and dual classes with
a nonzero contraction comparison for the retained determinant space. The
transfer applies to any supplier cyclic chart tower with the stated image comparison.
The construction of the product and dual classes is a separate input.
-/

/-- A cup product with the algebraic dual, followed by top integration and
normalization by the nonzero pairing, gives algebraicity on the target.
Source: Fulton, Intersection Theory, §§8.1, 16.1 and Corollary 19.2; G34 v1.5, Proposition 4.6. -/
theorem milne_contracted_class_mem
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
    x ∈ (cfd_cycleSpan A k).baseChange ℂ :=
  milne_contracted_class_mem_aux A B d p q t k hd I hcup htotal z dual hz hdual x a ha hpair

example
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
    (x : ℂ ⊗[ℚ] HQ A (2 * k)) (hx : x ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hpair : ((cfd_projection A B d I (2 * k)).comp
        (HQ.castEquiv (A ⊗ B) htotal).toLinearMap).baseChange ℂ
      ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x) :
    x ∈ (cfd_cycleSpan A k).baseChange ℂ ∧ a • x ≠ 0 :=
  ⟨milne_contracted_class_mem A B d p q t k hd I hcup htotal z dual hz hdual x a ha hpair,
    smul_ne_zero ha hx⟩

/-- Pullback along a morphism of smooth projective varieties preserves the
cycle span.
Source: Fulton, Intersection Theory, §8.1 and Corollary 19.2; Stacks Project, Tag 0B0H. -/
theorem cfd_smooth_projective_morphism_pullback_span
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (k : ℕ) :
    (cfd_cycleSpan Z k).map (homPullback f (2 * k)) ≤ cfd_cycleSpan X k :=
  cfd_smooth_projective_morphism_pullback_span_aux f k

example
    {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) (r : Z ⟶ X) (hr : f ≫ r = 𝟙 X) (hf : ¬ Smooth f.left)
    (k : ℕ) (v : HQ X (2 * k)) (hv : v ≠ 0)
    (hcycle : homPullback r (2 * k) v ∈ cfd_cycleSpan Z k) :
    ¬ Smooth f.left ∧
      homPullback f (2 * k) (homPullback r (2 * k) v) ∈ cfd_cycleSpan X k ∧
      homPullback f (2 * k) (homPullback r (2 * k) v) ≠ 0 := by
  refine ⟨hf, cfd_smooth_projective_morphism_pullback_span f k ⟨_, hcycle, rfl⟩, ?_⟩
  rw [← LinearMap.comp_apply, spec_homPullback_section r f hr, LinearMap.id_apply]
  exact hv

namespace SupplierDeterminant

/-- Product and dual classes contracting to the retained determinant classes
supply the primitive quotient transfer for a supplier cyclic chart tower.
Source: G34 v1.5, Proposition 4.6, step 3; Schoen, Compositio Math. 65 (1988), Remark 1.4. -/
theorem supplier_primitive_transfer_of_signed_products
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
      cfd_cycleSpan (g3_power R.Y (h + 1)) k :=
  supplier_primitive_transfer_of_signed_products_aux R k A B coords f himage d p q t hd I hcup htotal hproducts

example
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
          ((cupProductOf (A ⊗ B)).cupC hcup z dual) = a • x)
    (x : HQ (g3_power R.Y (h + 1)) (2 * k))
    (hx : x ∈ (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k)))
    (hx0 : x ≠ 0) :
    x ∈ cfd_cycleSpan (g3_power R.Y (h + 1)) k ∧ x ≠ 0 :=
  ⟨supplier_primitive_transfer_of_signed_products R k A B coords f himage d p q t hd I
    hcup htotal hproducts hx, hx0⟩

end SupplierDeterminant

end HodgeLean.Foundations.Program
