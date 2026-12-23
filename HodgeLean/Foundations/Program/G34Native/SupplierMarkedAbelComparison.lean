module

public import HodgeLean.Foundations.Program.G34Native.SupplierMarkedAbelComparisonProofs
import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.SupplierDeterminant

attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY

/-! # Primitive pullback along a marked cyclic quotient

The implication from the marked Abel square and the original character
relations identifies the pullback on the tower curve with the primitive
kernel. The marked character data and the geometric cycle transfer remain
inputs.
-/

/-- Lift the original factor's cohomology to the primitive kernel of the tower's
residual deck generator with its inverse-character scalar action.
Source: G34 v1.5, Lemma 4.3; Schoen, Compositio Math. 65 (1988), Remark 1.4. -/
theorem supplier_primitive_lift_on_tower
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (A : Over (Spec ↧ℂ))
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC : Over (Spec ↧ℂ)) [IsIntegral JC.left] [Smooth JC.hom] [IsProjective JC.hom]
    (jC : R.C₀ ⟶ JC) (π : JC ⟶ A)
    (hjC : Function.Bijective (homPullback jC 1))
    (hπ : Function.Injective (homPullback π 1))
    (hq : Function.Injective (homPullback R.qC 1))
    (deck : S.H → Module.End ℚ (HQ JC 1))
    (hInvariant : ∀ x : HQ JC 1,
      homPullback jC 1 x ∈ LinearMap.range (homPullback R.qC 1) ↔
        ∀ u, S.χ u = 1 → deck u x = x)
    (hDeck : ∀ (u : S.H) y (x : HQ JC 1),
      homPullback R.qC 1 y = homPullback jC 1 x →
      homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y) = homPullback jC 1 (deck u x))
    (hPrimitive : LinearMap.range (homPullback π 1) =
      (⨅ u, ⨅ (_ : S.χ u = 1), LinearMap.eqLocus (deck u) LinearMap.id) ⊓
        ⨅ u, ⨅ (_ : S.χ u = Multiplicative.ofAdd 1),
          LinearMap.ker (Polynomial.aeval (deck u) (Polynomial.cyclotomic S.m ℚ)))
    (hScalar : ∀ (u : S.H) v, deck u (homPullback π 1 v) =
      homPullback π 1 (cyc_scalar coords (supplier_fieldValue S u) v)) :
    ∃ E : HQ A 1 ≃ₗ[ℚ] (LinearMap.ker (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ))),
      (∀ v, homPullback R.qC 1 (E v) =
      homPullback jC 1 (homPullback π 1 v)) ∧
      ∀ (u : S.H) v, homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (E v) =
      (E (cyc_scalar coords (supplier_fieldValue S u) v) : HQ R.Y 1) :=
  supplier_primitive_lift_on_tower_aux R k A coords JC jC π hjC hπ hq deck
    hInvariant hDeck hPrimitive hScalar

-- The order-three test uses the chosen eigenspace on the source factor.
set_option maxRecDepth 2048 in
example
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (A : Over (Spec ↧ℂ))
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC : Over (Spec ↧ℂ)) [IsIntegral JC.left] [Smooth JC.hom] [IsProjective JC.hom]
    (jC : R.C₀ ⟶ JC) (π : JC ⟶ A)
    (hjC : Function.Bijective (homPullback jC 1))
    (hπ : Function.Injective (homPullback π 1))
    (hq : Function.Injective (homPullback R.qC 1))
    (deck : S.H → Module.End ℚ (HQ JC 1))
    (hInvariant : ∀ x : HQ JC 1,
      homPullback jC 1 x ∈ LinearMap.range (homPullback R.qC 1) ↔
        ∀ u, S.χ u = 1 → deck u x = x)
    (hDeck : ∀ (u : S.H) y (x : HQ JC 1),
      homPullback R.qC 1 y = homPullback jC 1 x →
      homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y) = homPullback jC 1 (deck u x))
    (hPrimitive : LinearMap.range (homPullback π 1) =
      (⨅ u, ⨅ (_ : S.χ u = 1), LinearMap.eqLocus (deck u) LinearMap.id) ⊓
        ⨅ u, ⨅ (_ : S.χ u = Multiplicative.ofAdd 1),
          LinearMap.ker (Polynomial.aeval (deck u) (Polynomial.cyclotomic S.m ℚ)))
    (hScalar : ∀ (u : S.H) v, deck u (homPullback π 1 v) =
      homPullback π 1 (cyc_scalar coords (supplier_fieldValue S u) v))
    (u : S.H) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (v : ℂ ⊗[ℚ] HQ A 1) (hv : v ≠ 0)
    (hEigen : (cyc_scalar coords (supplier_fieldValue S u)).baseChange ℂ v = ζ • v) :
    ∃ w : ℂ ⊗[ℚ] HQ R.Y 1, w ≠ 0 ∧
      (homPullback R.qC 1).baseChange ℂ w =
        (homPullback jC 1).baseChange ℂ ((homPullback π 1).baseChange ℂ v) ∧
      (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ w = ζ • w ∧
      (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ w ≠ ζ⁻¹ • w := by
  obtain ⟨E, hLift, hAction⟩ :=
    supplier_primitive_lift_on_tower R k A coords JC jC π hjC hπ hq deck
      hInvariant hDeck hPrimitive hScalar
  let i : HQ A 1 →ₗ[ℚ] HQ R.Y 1 := (LinearMap.ker _).subtype.comp E.toLinearMap
  have hi : Function.Injective (i.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap i (Subtype.val_injective.comp E.injective)
  have hComm :
      (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1).comp i =
        i.comp (cyc_scalar coords (supplier_fieldValue S u)) := by
    apply LinearMap.ext
    intro x
    change homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (E x) =
      (E (cyc_scalar coords (supplier_fieldValue S u) x) : HQ R.Y 1)
    exact hAction u x
  let w := i.baseChange ℂ v
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    apply hi
    exact hz.trans (map_zero _).symm
  have hAct : (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ w = ζ • w := by
    change (((homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ).comp
      (i.baseChange ℂ)) v = _
    rw [← LinearMap.baseChange_comp, hComm, LinearMap.baseChange_comp, LinearMap.comp_apply,
      hEigen, map_smul]
  have hSquare : (homPullback R.qC 1).comp i =
      (homPullback jC 1).comp (homPullback π 1) :=
    LinearMap.ext hLift
  have hImage : (homPullback R.qC 1).baseChange ℂ w =
      (homPullback jC 1).baseChange ℂ ((homPullback π 1).baseChange ℂ v) := by
    change ((homPullback R.qC 1).baseChange ℂ) (i.baseChange ℂ v) = _
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hSquare,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
  refine ⟨w, hw, hImage, hAct, ?_⟩
  intro hInv
  have hEq := smul_left_injective ℂ hw (hAct.symm.trans hInv)
  have hSq : ζ ^ 2 = 1 := by
    calc
      ζ ^ 2 = ζ * ζ := pow_two ζ
      _ = ζ * ζ⁻¹ := congrArg (ζ * ·) hEq
      _ = 1 := mul_inv_cancel₀ (hζ.ne_zero (by decide))
  exact (by decide : ¬ 3 ∣ 2) ((hζ.pow_eq_one_iff_dvd 2).mp hSq)

/-- Realize the primitive lift by a curve map to the original factor using
the marked Abel square and one positive integral multiple.
Source: s4_selected_square_realization and b60c_hom_of_holomorphic for clearing
denominators; G34 v1.5, Lemma 4.3. -/
theorem supplier_abel_pullback_of_primitive_lift
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC JY : Over (Spec ↧ℂ)) [GrpObj JC] [GrpObj JY]
    [IsIntegral JC.left] [Smooth JC.hom] [IsProjective JC.hom]
    [IsIntegral JY.left] [Smooth JY.hom] [IsProjective JY.hom]
    (jC : R.C₀ ⟶ JC) (jY : R.Y ⟶ JY)
    (qJ : JC ⟶ JY) [IsMonHom qJ] (π : JC ⟶ A) [IsMonHom π]
    (hSquare : jC ≫ qJ = R.qC ≫ jY)
    (hjC : Function.Injective (homPullback jC 1))
    (hjY : Function.Bijective (homPullback jY 1))
    (E : HQ A 1 ≃ₗ[ℚ] (LinearMap.ker (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ))))
    (hLift : ∀ v, homPullback R.qC 1 (E v) =
      homPullback jC 1 (homPullback π 1 v))
    (hAction : ∀ (u : S.H) v, homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (E v) =
      (E (cyc_scalar coords (supplier_fieldValue S u) v) : HQ R.Y 1)) :
    ∃ (N : ℕ) (f : R.Y ⟶ A), 0 < N ∧
      (∀ v, homPullback f 1 v = (N : ℚ) • (E v : HQ R.Y 1)) ∧
      Function.Injective (homPullback f 1) ∧
      LinearMap.range (homPullback f 1) = (LinearMap.ker (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ))) ∧
      ∀ (u : S.H) v, homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
        homPullback f 1 (cyc_scalar coords (supplier_fieldValue S u) v) :=
  supplier_abel_pullback_of_primitive_lift_aux R k A coords JC JY jC jY qJ π hSquare hjC hjY E hLift hAction

example
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC JY : Over (Spec ↧ℂ)) [GrpObj JC] [GrpObj JY]
    [IsIntegral JC.left] [Smooth JC.hom] [IsProjective JC.hom]
    [IsIntegral JY.left] [Smooth JY.hom] [IsProjective JY.hom]
    (jC : R.C₀ ⟶ JC) (jY : R.Y ⟶ JY)
    (qJ : JC ⟶ JY) [IsMonHom qJ] (π : JC ⟶ A) [IsMonHom π]
    (hSquare : jC ≫ qJ = R.qC ≫ jY)
    (hjC : Function.Injective (homPullback jC 1))
    (hjY : Function.Bijective (homPullback jY 1))
    (E : HQ A 1 ≃ₗ[ℚ] (LinearMap.ker (Polynomial.aeval (homPullback (R.a
        ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
          (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ))))
    (hLift : ∀ v, homPullback R.qC 1 (E v) =
      homPullback jC 1 (homPullback π 1 v))
    (hAction : ∀ (u : S.H) v, homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (E v) =
      (E (cyc_scalar coords (supplier_fieldValue S u) v) : HQ R.Y 1))
    (v : HQ A 1) (hv : (E v : HQ R.Y 1) ≠ 0) :
    ∃ (N : ℕ) (f : R.Y ⟶ A), 0 < N ∧
      homPullback f 1 v = (N : ℚ) • (E v : HQ R.Y 1) ∧
      homPullback f 1 v ≠ 0 ∧
      LinearMap.range (homPullback f 1) = LinearMap.range
        ((LinearMap.ker _).subtype.comp E.toLinearMap) := by
  obtain ⟨N, f, hN, hScale, _, hRange, _⟩ :=
    supplier_abel_pullback_of_primitive_lift R k A coords JC JY jC jY qJ π hSquare hjC hjY
      E hLift hAction
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨N, f, hN, hScale v, ?_, ?_⟩
  · rw [hScale v]
    exact smul_ne_zero hNQ hv
  · rw [hRange]
    apply le_antisymm
    · intro x hx
      exact ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)⟩
    · rintro _ ⟨x, rfl⟩
      exact (E x).property

end HodgeLean.Foundations.Program.SupplierDeterminant
