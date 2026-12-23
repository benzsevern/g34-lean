module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferQuotientLinear
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferDefs

/-! # Supplier-chart retype of `SchoenTransferQuotientLinear`
Group-generic copies, over `S : SupplierChartData G`, of `s4_quotient_primitive_image_le`, `s4_quotient_primitive_image_eq` (stated over
`g32p_Supplier` in `HodgeLean.Foundations.Program.SchoenTransferQuotientLinear`). The proofs are the originals with the supplier
retyped (G34 Schoen step b, batch RT-6b); the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

theorem s4_quotient_primitive_image_le {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) (h : ℕ) (hh : 0 < h)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (W : Over (Spec ↧ℂ)) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
      (∑ i, v i) = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q)
    (d : W ⟶ W)
    (hd : supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1 ≫ q = q ≫ d) :
    (LinearMap.ker (Polynomial.aeval (s4_singularPullback d h)
      (Polynomial.cyclotomic S.m ℚ))).map (s4_quotientPullback q h) ≤
      SupplierTower.s4_invariantPrimitive S Y a e h hh := by
  intro z hz
  refine ⟨s4_quotientPullback_polynomial_kernel q _ d hd h _ hz, ?_⟩
  obtain ⟨x, _, rfl⟩ := hz
  change s4_quotientPullback q h x ∈
    ⨅ v : {v : Fin h → ZMod S.m // ∑ i, v i = 0},
      ⨅ σ : Equiv.Perm (Fin h),
        LinearMap.ker (homPullback (supplierChart_s2_action S Y a e h v.val σ) h - LinearMap.id)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  intro v σ
  exact s4_quotientPullback_fixed q _ (hqinv v.val σ v.property) h x

theorem s4_quotient_primitive_image_eq {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) (h : ℕ) (hh : 0 < h)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (W : Over (Spec ↧ℂ)) (q : g3_power Y h ⟶ W)
    (hqinv : ∀ (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)),
      (∑ i, v i) = 0 → supplierChart_s2_action S Y a e h v σ ≫ q = q)
    (d : W ⟶ W)
    (hd : supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1 ≫ q = q ≫ d)
    (hinj : Function.Injective (s4_quotientPullback q h))
    (hrange : LinearMap.range (s4_quotientPullback q h) =
      ⨅ v : {v : Fin h → ZMod S.m // ∑ i, v i = 0},
        ⨅ σ : Equiv.Perm (Fin h),
          LinearMap.ker (homPullback (supplierChart_s2_action S Y a e h v.val σ) h - LinearMap.id)) :
    (LinearMap.ker (Polynomial.aeval (s4_singularPullback d h)
      (Polynomial.cyclotomic S.m ℚ))).map (s4_quotientPullback q h) =
      SupplierTower.s4_invariantPrimitive S Y a e h hh := by
  apply le_antisymm (SupplierTower.s4_quotient_primitive_image_le S Y h hh a e W q hqinv d hd)
  intro z hz
  have hzr : z ∈ LinearMap.range (s4_quotientPullback q h) := by
    rw [hrange]
    exact hz.2
  obtain ⟨x, rfl⟩ := hzr
  refine Submodule.mem_map.mpr ⟨x, ?_, rfl⟩
  change Polynomial.aeval (s4_singularPullback d h) (Polynomial.cyclotomic S.m ℚ) x = 0
  apply hinj
  have hn := g32y_aeval_intertwine (s4_quotientPullback q h)
    (s4_singularPullback d h)
    (homPullback (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1) h)
    (s4_quotientPullback_naturality q _ d hd h).symm (Polynomial.cyclotomic S.m ℚ)
  have hx := LinearMap.congr_fun hn x
  have hk := hz.1
  change Polynomial.aeval (homPullback (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1) h)
    (Polynomial.cyclotomic S.m ℚ) (s4_quotientPullback q h x) = 0 at hk
  simpa only [LinearMap.comp_apply, hk, map_zero] using hx

end HodgeLean.Foundations.Program.SupplierTower
