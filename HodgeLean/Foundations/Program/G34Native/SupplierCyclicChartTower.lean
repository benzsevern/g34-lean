module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import HodgeLean.Foundations.Program.G34Native.SupplierPairedNormalization
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.G34Native.CyclicSchoenCycleGeometryDefs

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff
namespace HodgeLean.Foundations.Program

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The actual cyclic quotient, ordered branch points, power quotient and paired
normalization tower on one retained cover. Fields specify geometric objects and
maps; no field asserts a cohomological or cycle conclusion.
Source: G34 v1.5, §4.1 and Lemma 4.4; Schoen (1988), Lemmas 2.4–2.5. -/
structure SupplierCyclicChartTower
    {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) (h : ℕ) where
  [chartY : ChartedSpace ℂ (rsq_Quot S.χ.ker cover.C)]
  [manifoldY : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker cover.C)]
  [chartZ : ChartedSpace ℂ (rsq_Quot S.H cover.C)]
  [manifoldZ : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H cover.C)]
  C₀ : Over (Spec ↧ℂ)
  Y : Over (Spec ↧ℂ)
  Z : Over (Spec ↧ℂ)
  W₀ : Over (Spec ↧ℂ)
  B₀ : Over (Spec ↧ℂ)
  [integralC : IsIntegral C₀.left]
  [smoothC : Smooth C₀.hom]
  [projectiveC : IsProjective C₀.hom]
  [integralY : IsIntegral Y.left]
  [smoothY : Smooth Y.hom]
  [projectiveY : IsProjective Y.hom]
  [integralZ : IsIntegral Z.left]
  [smoothZ : Smooth Z.hom]
  [projectiveZ : IsProjective Z.hom]
  [integralW : IsIntegral W₀.left]
  [projectiveW : IsProjective W₀.hom]
  [integralB : IsIntegral B₀.left]
  [smoothB : Smooth B₀.hom]
  [projectiveB : IsProjective B₀.hom]
  dimC : TopologicalSpace.dim C₀.left = 1
  eC : cover.C ≃ₜ ComplexPoint C₀
  dimY : TopologicalSpace.dim Y.left = 1
  dimZ : TopologicalSpace.dim Z.left = 1
  eY : rsq_Quot S.χ.ker cover.C ≃ₜ ComplexPoint Y
  eZ : rsq_Quot S.H cover.C ≃ₜ ComplexPoint Z
  eC_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ) ω eC
  eC_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ)
    𝓘(ℂ, ℂ) ω eC.symm
  eY_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ) ω eY
  eY_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ)
    𝓘(ℂ, ℂ) ω eY.symm
  eZ_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω eZ
  eZ_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ)
    𝓘(ℂ, ℂ) ω eZ.symm
  qC : C₀ ⟶ Y
  [finiteCurveQuotient : IsFinite qC.left]
  q_square : ∀ x, Point.map qC (eC x) = eY (rsq_proj S.χ.ker cover.C x)
  a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y)
  a_one : a 1 = 𝟙 Y
  a_mul : ∀ u v, a (u * v) = a v ≫ a u
  a_injective : Function.Injective a
  point_action : ∀ u y, Point.map (a u) (eY y) = eY (u • y)
  p₀ : Y ⟶ Z
  [finiteP : IsFinite p₀.left]
  a_over : ∀ u, a u ≫ p₀ = p₀
  p_square : ∀ y, Point.map p₀ (eY y) = eZ (rsq_coarsen S.χ.ker y)
  r : ℕ
  σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length
  y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker cover.C
  rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker
  branch_injective : Function.Injective (fun i ↦ Point.map p₀ (eY (y i)))
  rotation : ∀ i, b4_IsRotGen ℂ (y i) (rot i) ∧
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective (rot i) =
      Multiplicative.ofAdd ((supplier_chart_exponents S)[i] : ZMod S.m)
  branch : ∀ z, MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
    ∃ i, Point.map p₀ (eY z) = Point.map p₀ (eY (y i))
  pair_sum : ∀ i : Fin r,
    (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m
  q₀ : g3_power Y (h + 1) ⟶ W₀
  γ : g3_power Z (h + 1) ⟶ B₀
  β₀ : W₀ ⟶ B₀
  d₀ : W₀ ≅ W₀
  [finiteQ : IsFinite q₀.left]
  [finiteGamma : IsFinite γ.left]
  [finiteBeta : IsFinite β₀.left]
  q_surjective : Function.Surjective (Point.map q₀)
  gamma_surjective : Function.Surjective (Point.map γ)
  q_invariant : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
    ∑ t, v t = 0 → supplierChart_s2_action S Y a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1) v τ ≫ q₀ = q₀
  q_universal : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
    (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a
        (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1) v τ ≫ f = f) →
    ∃! u : W₀ ⟶ T, q₀ ≫ u = f
  gamma_invariant : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ
  gamma_universal : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
    (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) → ∃! u : B₀ ⟶ T, γ ≫ u = f
  beta_square : q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ
  deck_over : d₀.hom ≫ β₀ = β₀
  generator : q₀ ≫ d₀.hom = supplierChart_s2_action S Y a
    (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
    (supplierChart_s2_delta S (h + 1) (by omega) 1) 1 ≫ q₀
  tower : SupplierPairedNormalization S.m h r Z W₀ B₀ γ
    (fun t ↦ Point.map p₀ (eY (y (σ t)))) β₀ d₀.hom

end HodgeLean.Foundations.Program
