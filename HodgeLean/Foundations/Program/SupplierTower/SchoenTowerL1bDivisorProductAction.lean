module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCoordinateActionLaws
public import HodgeLean.Foundations.Program.SchoenCycleGeometryChecks
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerFinite
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerAction
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorProductFunction
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorFieldPullbackCongr
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorGenericStalk
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorLabelResidue
public import HodgeLean.Foundations.Program.SchoenTowerL1bDivisorUnbranchedResidue
public import HodgeLean.Foundations.Program.SchoenFiniteMorphisms
public import HodgeLean.Foundations.Program.SchoenCycleFixedStalkAction
public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotientDefs
public import HodgeLean.Foundations.Library.Curves.CurvePoints
public import HodgeLean.Foundations.Library.Curves.CurveFunctionField

/-! # Supplier-chart retype of the L1b divisor product action, original curve and full coordinate group
Group-generic copies, over `S : SupplierChartData G` of any finite group `G`, of
`s2v_l1b_divisor_product_function_action` (`SchoenTowerL1bDivisorProductAction`),
`s2v_l1b_divisor_original_curve` (wrapper `SchoenTowerL1bDivisorSplit`, body
`SchoenTowerL1bDivisorSplitProofs`) and `s2v_l1b_fullCoordinateGroup` (`SchoenTowerL1bKummerFullAction`).
Substitutions: `S : g32p_Supplier ↦ S : SupplierChartData G`,
`[MulAction g32p_G C] ↦ [MulAction G C]`, `g32p_exponents S ↦ supplier_chart_exponents S`,
`s2_action ↦ supplierChart_s2_action`, `s2_coordinateActionIso` and `s2_coordinateAction_laws` ↦ their
`SupplierTower` copies. The proofs are the originals; the originals are unchanged. Retype unit T4.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Pullback of a coordinate product along an actual coordinate action is computed factorwise.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_product_function_action` over a supplier chart
`S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_product_function_action
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (n : ℕ) [IsIntegral (g3_power Y n).left]
    [∀ g, IsDominant (a g).left]
    (v : Fin n → ZMod S.m) (σ : Equiv.Perm (Fin n))
    [IsDominant (supplierChart_s2_action S Y a e n v σ).left] (u : Y.left.functionField) :
    letI : ∀ j : Fin n, IsDominant (g3_proj Y n j).left :=
      s2v_l1b_divisor_projection_dominant Y n
    s2v_l1b_functionFieldPullback (supplierChart_s2_action S Y a e n v σ).left
      (s2v_l1b_divisor_product_function Y n u) =
        ∏ j, s2v_l1b_functionFieldPullback (g3_proj Y n (σ.symm j)).left
          (s2v_l1b_functionFieldPullback (a (e.symm (.ofAdd (v j)))).left u) := by
  letI : ∀ j : Fin n, IsDominant (g3_proj Y n j).left :=
    s2v_l1b_divisor_projection_dominant Y n
  unfold s2v_l1b_divisor_product_function
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  have hj : (supplierChart_s2_action S Y a e n v σ).left ≫ (g3_proj Y n j).left =
      (g3_proj Y n (σ.symm j)).left ≫ (a (e.symm (.ofAdd (v j)))).left :=
    congrArg Over.Hom.left (s2_check_lift_proj n _ j)
  have H := s2v_l1b_divisor_functionFieldPullback_congr _ _ hj
  rw [s2v_l1b_functionFieldPullback_comp, s2v_l1b_functionFieldPullback_comp] at H
  exact congrArg (fun k : Y.left.functionField ⟶ (g3_power Y n).left.functionField => k u) H

/-- The subgroup of all retained coordinate translations and permutations.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_fullCoordinateGroup` over a supplier chart
`S : SupplierChartData G` of any finite group. -/
def s2v_l1b_fullCoordinateGroup {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (n : ℕ) :
    Subgroup (Aut (g3_power Y n)) where
  carrier := {f | ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
    f.asIso.hom = supplierChart_s2_action S Y a e n v τ}
  one_mem' := ⟨0, 1, (s2_coordinateAction_laws S Y a e ha1 hamul n).1.symm⟩
  mul_mem' := by
    rintro f g ⟨v, σ, hf⟩ ⟨w, τ, hg⟩
    refine ⟨(fun i => v i + w (σ.symm i)), σ * τ, ?_⟩
    change g.asIso.hom ≫ f.asIso.hom = _
    rw [hg, hf, (s2_coordinateAction_laws S Y a e ha1 hamul n).2]
  inv_mem' := by
    rintro f ⟨v, σ, hf⟩
    refine ⟨(fun i => -v (σ i)), σ⁻¹, ?_⟩
    have heq : f = Aut.of (s2_coordinateActionIso S Y a e ha1 hamul n v σ) := by
      apply Aut.ext
      apply Iso.ext
      exact hf
    subst f
    rfl

section OriginalCurve

/- The options of the original module `SchoenTowerL1bDivisorSplit(Proofs)`, kept exactly. -/
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory.Limits
open scoped Manifold ContDiff OnePoint Classical

/-- The selected signed character on the original curve gives the base branch orders modulo m.
Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13 and 15.
Generic retype of `HodgeLean.Foundations.Program.s2v_l1b_divisor_original_curve` over a supplier chart
`S : SupplierChartData G` of any finite group. -/
theorem s2v_l1b_divisor_original_curve
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (hpsurj : Function.Surjective (Point.map p₀))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p₀ x = Point.map p₀ y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S).get (t) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S).get (t) ∧ (supplier_chart_exponents S).get (t) < S.m)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcomparison :
    ∀ j : Fin (supplier_chart_exponents S).length,
      let p := (eY (y j)).left (IsLocalRing.closedPoint ℂ)
      ∃ (hp : (a (rot j)).left p = p)
        (ι : Y.left.presheaf.stalk p →+* PowerSeries ℂ),
        Function.Injective ι ∧
        (∃ u : Y.left.presheaf.stalk p, ι u = PowerSeries.X) ∧
        (∀ c : ℂ, ι (HodgeLean.Foundations.Curves.stalkC p c) = PowerSeries.C c) ∧
        ∀ v : Y.left.presheaf.stalk p,
          ι (s2e_fixed_point_stalkPullback Y.left (a (rot j)).left p hp v) =
            PowerSeries.rescale
              (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) /
                (orderOf (rot j) : ℂ))) (ι v))
 :
    ∀ (κZ : Z.left.functionField ⟶ Y.left.functionField)
      (τY : Y.left.functionField ≃+* Y.left.functionField)
      (u : Y.left.functionField) (v : Z.left.functionField),
      Spec.map κZ ≫ Z.left.fromSpecStalk (genericPoint Z.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫ p₀.left →
      Spec.map (CommRingCat.ofHom τY.toRingHom) ≫
          Y.left.fromSpecStalk (genericPoint Y.left) =
        Y.left.fromSpecStalk (genericPoint Y.left) ≫
          (a (e.symm (Multiplicative.ofAdd (1 : ZMod S.m)))).left →
      u ≠ 0 → u ^ S.m = κZ.hom v →
      τY u = ((Scheme.ΓSpecIso ↧ℂ).inv ≫ Y.hom.appTop ≫
        Y.left.germToFunctionField ⊤).hom
          (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))) * u →
      ∀ (z₀ : ComplexPoint Z) (A B : Z.left.presheaf.stalk z₀.underlying),
        A ≠ 0 → B ≠ 0 →
        v = algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField A /
          algebraMap (Z.left.presheaf.stalk z₀.underlying) Z.left.functionField B →
        ∀ π : Z.left.presheaf.stalk z₀.underlying, _root_.Prime π →
        Int.ModEq (S.m : ℤ)
          (((emultiplicity π A).toNat : ℤ) - ((emultiplicity π B).toNat : ℤ))
          (∑ j, if Point.map p₀ (eY (y j)) = z₀
            then ((supplier_chart_exponents S).get j : ℤ) else 0) := by
  letI : SmoothOfRelativeDimension 1 Y.hom := by
    simpa only [hdimY] using
      (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom)
  letI : SmoothOfRelativeDimension 1 Z.hom := by
    simpa only [hdimZ] using
      (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Z.left) Z.hom)
  letI : Surjective p₀.left := ⟨s2_surjective_of_point_surjective p₀ hpsurj⟩
  letI : IsDominant p₀.left := inferInstance
  letI : Algebra ℂ Y.left.functionField := HodgeLean.Foundations.Curves.functionFieldAlgebra Y
  have hm : S.m ≠ 0 := by have := S.three_le; omega
  intro κZ τY u v hκ hτ hu hpow heigen z₀ A B hA hB hv π hπ
  have hκeq := s2v_l1b_divisor_generic_map p₀.left κZ hκ
  rw [hκeq] at hpow
  have hpresentation : u ^ S.m = s2v_l1b_functionFieldPullback p₀.left
      (algebraMap _ Z.left.functionField A / algebraMap _ Z.left.functionField B) := by
    rw [← hv]
    exact hpow
  by_cases hj : ∃ j, Point.map p₀ (eY (y j)) = z₀
  · obtain ⟨j, rfl⟩ := hj
    have hsum : (∑ i, if Point.map p₀ (eY (y i)) = Point.map p₀ (eY (y j))
        then ((supplier_chart_exponents S).get i : ℤ) else 0) = ((supplier_chart_exponents S).get j : ℤ) := by
      simp only [hy.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum]
    obtain ⟨hp, ι, hι, hX, hc, hcomp⟩ := hcomparison j
    apply s2v_l1b_divisor_label_residue Y Z (S.H ⧸ S.χ.ker) hm a ha1 hamul e p₀ hp₀ hpsurj
      hporbit (rsq_Quot S.χ.ker C) eY hpointAction (y j) (rot j) (hrot j).1.1
      (hrot j).1.2.1 ((supplier_chart_exponents S).get j) (hrot j).2 s hs hp ι hι hX hc hcomp
      τY hτ u hu ?_ A B hA hB hpresentation π hπ
    change τY u = Y.left.germToFunctionField ⊤
      (Y.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso ↧ℂ).inv.hom
        (Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) / (S.m : ℂ))))) * u
    simpa [CommRingCat.hom_comp, Scheme.Hom.appLE] using heigen
  · have hsum : (∑ j, if Point.map p₀ (eY (y j)) = z₀
        then ((supplier_chart_exponents S).get j : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun h => hj ⟨j, h⟩)
    rw [hsum]
    obtain ⟨x, rfl⟩ := hpsurj z₀
    have hstab : MulAction.stabilizer (S.H ⧸ S.χ.ker) (eY.symm x) = ⊥ := by
      by_contra hn
      obtain ⟨j, hj'⟩ := (hbranch (eY.symm x)).mp hn
      apply hj
      refine ⟨j, ?_⟩
      simpa only [eY.apply_symm_apply] using hj'.symm
    have hfree (g : S.H ⧸ S.χ.ker) : Point.map (a g) x = x ↔ g = 1 := by
      have hp := hpointAction g (eY.symm x)
      rw [eY.apply_symm_apply] at hp
      constructor
      · intro h
        have h' : g • eY.symm x = eY.symm x :=
          eY.injective ((hp.symm.trans h).trans (eY.apply_symm_apply x).symm)
        change g ∈ MulAction.stabilizer (S.H ⧸ S.χ.ker) (eY.symm x) at h'
        rw [hstab] at h'
        exact h'
      · rintro rfl
        rw [ha1, Point.map_id]
    exact s2v_l1b_divisor_unbranched_residue Y Z (S.H ⧸ S.χ.ker) hm a ha1 hamul p₀ hp₀
      hpsurj hporbit x hfree u hu A B hA hB hpresentation π hπ

end OriginalCurve

end HodgeLean.Foundations.Program.SupplierTower
