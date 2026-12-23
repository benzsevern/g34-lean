module

public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparisonDefs
public import HodgeLean.Adapters.AbelianHomPullback

import HodgeLean.Foundations.Program.SchoenSelectedGeometryActionInverse
import HodgeLean.Foundations.Program.SchoenSelectedGeometryPrimitiveComparison
import HodgeLean.Foundations.Program.SchoenSelectedGeometryPrimitiveTransport
import HodgeLean.Foundations.Program.SchoenTransferJ12FinitePullback
import HodgeLean.Foundations.Program.SchoenTransferJ12SquareRealization

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.SupplierDeterminant

attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
theorem supplier_primitive_lift_on_tower_aux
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
  by
    let j := LinearEquiv.ofBijective (homPullback jC 1) hjC
    let q := homPullback R.qC 1
    let p := j.toLinearMap.comp (homPullback π 1)
    let e := QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
    let generator := e.symm (Multiplicative.ofAdd 1)
    let B := homPullback (R.a generator) 1
    let U := homPullback (R.a generator⁻¹) 1
    let V := LinearMap.ker (Polynomial.aeval B (Polynomial.cyclotomic S.m ℚ))
    let actionC (u : S.H) := j.toLinearMap.comp ((deck u).comp j.symm.toLinearMap)
    let actionY (u : S.H) := homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1
    have hCompare (u : S.H) (x : HQ JC 1) : actionC u (j x) = j (deck u x) := by
      change j (deck u (j.symm (j x))) = j (deck u x)
      rw [j.symm_apply_apply]
    have hIntertwine (u : S.H) : q.comp (actionY u) = (actionC u).comp q := by
      apply LinearMap.ext
      intro y
      have hy : j (j.symm (q y)) = q y := j.apply_symm_apply (q y)
      change q (actionY u y) = actionC u (q y)
      exact (hDeck u y (j.symm (q y)) hy.symm).trans
        ((hCompare u (j.symm (q y))).symm.trans (congrArg (actionC u) hy))
    have hFixed (c : HQ R.C₀ 1) :
        c ∈ LinearMap.range q ↔ ∀ u, S.χ u = 1 → actionC u c = c := by
      obtain ⟨x, rfl⟩ := j.surjective c
      change homPullback jC 1 x ∈ LinearMap.range q ↔
        ∀ u, S.χ u = 1 → actionC u (j x) = j x
      rw [hInvariant x]
      constructor
      · intro hx u hu
        rw [hCompare, hx u hu]
      · intro hc u hu
        apply j.injective
        exact (hCompare u x).symm.trans (hc u hu)
    have hGen (u : S.H) (hu : S.χ u = Multiplicative.ofAdd 1) :
        q.comp U = (actionC u).comp q := by
      have he : e (QuotientGroup.mk u) = Multiplicative.ofAdd 1 := hu
      have hg : QuotientGroup.mk u = generator := by
        apply e.injective
        exact he.trans (e.apply_symm_apply (Multiplicative.ofAdd 1)).symm
      have ha : actionY u = U :=
        congrArg (fun t ↦ homPullback (R.a t⁻¹) 1) hg
      rw [← ha]
      exact hIntertwine u
    obtain ⟨hBU, hUB⟩ := s0_algebraic_action_inverse R.Y R.a R.a_one R.a_mul generator 1
    have hr := s0_primitive_transport_range S.χ S.surjective j q hq deck actionC B U
      hBU hUB (fun u ↦ LinearMap.ext fun x ↦ (hCompare u x).symm) hFixed hGen
    have hRange : LinearMap.range (q.comp V.subtype) = LinearMap.range p := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      change V.map q = LinearMap.range (j.toLinearMap.comp (homPullback π 1))
      rw [LinearMap.range_comp, hPrimitive]
      exact hr
    exact s0_equivariant_primitive_lift V p q (j.injective.comp hπ) hq hRange
      (fun u ↦ cyc_scalar coords (supplier_fieldValue S u)) actionC actionY
      (fun u ↦ LinearMap.ext fun v ↦ by
        change j (homPullback π 1 (cyc_scalar coords (supplier_fieldValue S u) v)) =
          actionC u (j (homPullback π 1 v))
        rw [hCompare, hScalar]) hIntertwine

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
theorem supplier_abel_pullback_of_primitive_lift_aux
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
  by
    letI := R.finiteCurveQuotient
    have hSurj : Function.Surjective (Point.map R.qC) := by
      intro y
      obtain ⟨z, hz⟩ := Quotient.exists_rep (R.eY.symm y)
      change rsq_proj S.χ.ker D.C z = R.eY.symm y at hz
      exact ⟨R.eC z, (R.q_square z).trans ((congrArg R.eY hz).trans (R.eY.apply_symm_apply y))⟩
    have hq := s4_selected_finite_curve_pullback R.C₀ R.Y R.dimY R.qC hSurj
    have hComp : (homPullback jC 1).comp (homPullback qJ 1) =
        (homPullback R.qC 1).comp (homPullback jY 1) := by
      rw [← spec_homPullback_comp, hSquare, spec_homPullback_comp]
    have hqJ : Function.Injective (homPullback qJ 1) := by
      intro x y hxy
      apply hjY.injective
      apply hq
      calc
        homPullback R.qC 1 (homPullback jY 1 x) =
          homPullback jC 1 (homPullback qJ 1 x) := (LinearMap.congr_fun hComp x).symm
        _ = homPullback jC 1 (homPullback qJ 1 y) := congrArg (homPullback jC 1) hxy
        _ = homPullback R.qC 1 (homPullback jY 1 y) := LinearMap.congr_fun hComp y
    let j := LinearEquiv.ofBijective (homPullback jY 1) hjY
    let T : HQ A 1 →ₗ[ℚ] HQ JY 1 := j.symm.toLinearMap.comp (Submodule.subtype _ ∘ₗ E.toLinearMap)
    have hT (v : HQ A 1) : homPullback jY 1 (T v) = (E v : HQ R.Y 1) :=
      j.apply_symm_apply (E v : HQ R.Y 1)
    have hRational : (homPullback qJ 1).comp T = homPullback π 1 := by
      apply LinearMap.ext
      intro v
      apply hjC
      change homPullback jC 1 (homPullback qJ 1 (T v)) =
        homPullback jC 1 (homPullback π 1 v)
      calc
        homPullback jC 1 (homPullback qJ 1 (T v)) =
          homPullback R.qC 1 (homPullback jY 1 (T v)) := LinearMap.congr_fun hComp (T v)
        _ = homPullback jC 1 (homPullback π 1 v) := by rw [hT, hLift]
    obtain ⟨N, f, hN, hf⟩ := s4_selected_square_realization JY JC A qJ π hqJ T hRational R.Y jY
    have hFormula (v : HQ A 1) : homPullback f 1 v = (N : ℚ) • (E v : HQ R.Y 1) :=
      (hf v).trans (congrArg ((N : ℚ) • ·) (hT v))
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    refine ⟨N, f, hN, hFormula, ?_, ?_, ?_⟩
    · intro x y hxy
      apply E.injective
      apply Subtype.ext
      apply smul_right_injective _ hNq
      exact (hFormula x).symm.trans (hxy.trans (hFormula y))
    · apply le_antisymm
      · rintro y ⟨v, rfl⟩
        rw [hFormula]
        exact Submodule.smul_mem _ _ (E v).property
      · intro y hy
        let V := LinearMap.ker (Polynomial.aeval (homPullback (R.a
          ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
            (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ))
        let z : V := (N : ℚ)⁻¹ • (⟨y, hy⟩ : V)
        refine ⟨E.symm z, ?_⟩
        rw [hFormula, E.apply_symm_apply]
        change (N : ℚ) • ((N : ℚ)⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ hNq, one_smul]
    · intro u v
      rw [hFormula v, map_smul, hAction]
      exact (hFormula _).symm

#print axioms supplier_primitive_lift_on_tower_aux
#print axioms supplier_abel_pullback_of_primitive_lift_aux

end HodgeLean.Foundations.Program.SupplierDeterminant
