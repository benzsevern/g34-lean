module

public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparisonProofs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped BigOperators CategoryTheory.MonObj TensorProduct
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.SupplierDeterminant

attribute [local instance] SupplierCyclicChartTower.integralY SupplierCyclicChartTower.smoothY
  SupplierCyclicChartTower.projectiveY SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW

/-!
# Retained primitive image comparison

This is an implication from the retained quotient tower and an equivariant
identification of degree-one cohomology of the retained factor. The equality is
on the retained curve power and is an intermediate input to cycle transfer.
The projection statement gives a nonzero component at each primitive root.
The algebraicity statement is an implication from the same data and the
primitive quotient transfer inclusion. Establishing that inclusion and the
signed complementary product are subsequent steps.
-/

/-- The primitive quotient image equals the determinant image under the sum of
the specified curve map.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 1.1–1.2 and Remark 1.4;
G34 v1.5, Lemma 4.3 and Proposition 4.6, step 3. -/
theorem supplier_retained_primitive_image
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v)) :
    (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k)) =
      (cyc_classSpace (cupProductOf A) coords).map
        (homPullback (s4_sum f (h + 1)) (2 * k)) :=
  supplier_retained_primitive_image_aux R k hk hdegree A coords f hf himage hscalar

/-- Each primitive residual character detects a common nonzero projection.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 1.1–1.2 and Remark 1.4;
G34 v1.5, Lemma 4.3 and Proposition 4.6, step 3. -/
theorem supplier_retained_primitive_projection_exists
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ S.m) :
    let deck := supplierChart_s2_action S R.Y R.a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
      (supplierChart_s2_delta S (h + 1) (by omega) 1) 1
    let T := (homPullback deck (2 * k)).baseChange ℂ
    let project := fun v => (S.m : ℂ)⁻¹ •
      ∑ j : Fin S.m, (ζ⁻¹ ^ j.val) • (T ^ j.val) v
    ∃ x ∈ cyc_classSpace (cupProductOf A) coords,
      ∃ y ∈ LinearMap.ker
          (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
            (Polynomial.cyclotomic S.m ℚ)),
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) =
          project ((1 : ℂ) ⊗ₜ[ℚ] homPullback (s4_sum f (h + 1)) (2 * k) x) ∧
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) ≠ 0 :=
  supplier_retained_primitive_projection_exists_aux R k hk hdegree A coords f hf himage hscalar ζ hζ

example
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ S.m) :
    let deck := supplierChart_s2_action S R.Y R.a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
      (supplierChart_s2_delta S (h + 1) (by omega) 1) 1
    let T := (homPullback deck (2 * k)).baseChange ℂ
    let project := fun v => (S.m : ℂ)⁻¹ •
      ∑ j : Fin S.m, (ζ⁻¹ ^ j.val) • (T ^ j.val) v
    ∃ x ∈ cyc_classSpace (cupProductOf A) coords,
      ∃ y ∈ LinearMap.ker
          (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
            (Polynomial.cyclotomic S.m ℚ)),
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) =
          project ((1 : ℂ) ⊗ₜ[ℚ] homPullback (s4_sum f (h + 1)) (2 * k) x) ∧
        project ((1 : ℂ) ⊗ₜ[ℚ] s4_quotientPullback R.q₀ (2 * k) y) ≠ 0 :=
  supplier_retained_primitive_projection_exists R k hk hdegree A coords f hf himage hscalar ζ hζ

example
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ S.m) :
    let K := (LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ))).map
        (s4_quotientPullback R.q₀ (2 * k))
    let L := (cyc_classSpace (cupProductOf A) coords).map
      (homPullback (s4_sum f (h + 1)) (2 * k))
    K = L ∧ K ≠ ⊥ := by
  refine ⟨supplier_retained_primitive_image R k hk hdegree A coords f hf himage hscalar, ?_⟩
  obtain ⟨_, _, y, hy, _, hnonzero⟩ :=
    supplier_retained_primitive_projection_exists R k hk hdegree A coords f hf himage hscalar ζ hζ
  intro hbot
  have hyMap : s4_quotientPullback R.q₀ (2 * k) y ∈
      (LinearMap.ker
        (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
          (Polynomial.cyclotomic S.m ℚ))).map
          (s4_quotientPullback R.q₀ (2 * k)) := ⟨y, hy, rfl⟩
  rw [hbot] at hyMap
  have hyZero : s4_quotientPullback R.q₀ (2 * k) y = 0 := by
    simpa using hyMap
  exact hnonzero (by simp [hyZero])

/-- The primitive quotient transfer inclusion gives algebraicity on the retained factor.
Source: Schoen, Compositio Math. 65 (1988), Remark 1.4 and Corollary 3.1;
G34 v1.5, Proposition 4.6, step 3. -/
theorem supplier_retained_primitive_algebraic_of_transfer
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (htransfer :
      (LinearMap.ker
        (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
          (Polynomial.cyclotomic S.m ℚ))).map
          (s4_quotientPullback R.q₀ (2 * k)) ≤
        cfd_cycleSpan (g3_power R.Y (h + 1)) k) :
    cyc_Algebraic (cupProductOf A) coords :=
  supplier_retained_primitive_algebraic_of_transfer_aux R k hk hdegree A coords f hf himage hscalar htransfer

example
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (f : R.Y ⟶ A) (hf : Function.Injective (homPullback f 1))
    (himage : LinearMap.range (homPullback f 1) = LinearMap.ker
      (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (htransfer :
      (LinearMap.ker
        (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
          (Polynomial.cyclotomic S.m ℚ))).map
          (s4_quotientPullback R.q₀ (2 * k)) ≤
        cfd_cycleSpan (g3_power R.Y (h + 1)) k)
    (x : HQ A (2 * k)) (hx : x ∈ cyc_classSpace (cupProductOf A) coords) :
    HQ.linearEquiv A (2 * k) x ∈ algebraicCycleClassSpan A k :=
  (supplier_retained_primitive_algebraic_of_transfer R k hk hdegree A coords f hf himage hscalar htransfer) hx

end HodgeLean.Foundations.Program.SupplierDeterminant
