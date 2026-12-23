module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.Library.Families.WeilTangentDerivationDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector
public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
public import HodgeLean.Foundations.Library.Families.PointDerivationChart
public import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
public import HodgeLean.Adapters.HolomorphicFormValues
public import HodgeLean.Foundations.Library.Algebra.FieldDimension
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian TopologicalSpace
open CerednikDrinfeld.QM
open HodgeLean.Foundations
open HodgeLean.Foundations.Library.Analytic
open scoped CategoryTheory.MonObj Manifold ContDiff
open Filter Topology

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs

open WeilAnalyticGenerator

/-- The unit of the complex points for the group law of `grpObjOverMk` is the origin.
Source: FLT at 6e837e75, `RelativeGroupLaw.overHomToSchemeHomOver_one` (checked against source). -/
theorem one_eq_origin {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    (letI := X.L.grpObjOverMk; (1 : ComplexPoint (Over.mk X.f))) = WeilTangentDerivation.origin X := by
  letI := X.L.grpObjOverMk
  apply Over.OverMorphism.ext
  have h := congrArg Subtype.val (X.L.overHomToSchemeHomOver_one (𝟙 (Spec (CommRingCat.of ℂ))))
  exact h

/-- **Point-derivation families agreeing on one affine open agree.** Two families of point
derivations at a complex point `x` that agree on the sections over one affine open containing `x`
agree on every open: on a principal open of that affine open inside a given open the sections are a
localization, where both dual-number maps agree.
Source: Mathlib `IsLocalization.ringHom_ext`, `exists_basicOpen_le_affine_inter`;
`PointDerivationChart.exists_dualNumberHom`. -/
theorem eq_of_isPointDerivationFamily {Y : Over (Spec (CommRingCat.of ℂ))} {x : ComplexPoint Y}
    {δ₁ δ₂ : ∀ U : Y.left.Opens, Γ(Y.left, U) → ℂ}
    (h₁ : WeilTangentDerivation.IsPointDerivationFamily x δ₁)
    (h₂ : WeilTangentDerivation.IsPointDerivationFamily x δ₂)
    {W : Y.left.Opens} (hW : IsAffineOpen W) (hxW : x ∈ Point.overOpen W) (h : δ₁ W = δ₂ W) :
    δ₁ = δ₂ := by
  funext U s
  by_cases hU : x ∈ Point.overOpen U
  swap
  · rw [h₁.1 U hU s, h₂.1 U hU s]
  obtain ⟨U', hU', hxU', hU'U⟩ := ComplexPointTangent.exists_affine_le Y x hU
  obtain ⟨f₀, g₀, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hW hU' x.underlying ⟨hxW, hxU'⟩
  have hW'W : Y.left.basicOpen f₀ ≤ W := Y.left.basicOpen_le f₀
  have hW'U : Y.left.basicOpen f₀ ≤ U := by
    rw [hfg]
    exact (Y.left.basicOpen_le g₀).trans hU'U
  have hxW' : x ∈ Point.overOpen (Y.left.basicOpen f₀) := hxf
  obtain ⟨ρ₁, hρ₁⟩ := PointDerivationChart.exists_dualNumberHom hxW'
    (AddMonoidHom.mk' (δ₁ _) (h₁.2.1 _ hxW')) (h₁.2.2.2.1 _ hxW')
  obtain ⟨ρ₂, hρ₂⟩ := PointDerivationChart.exists_dualNumberHom hxW'
    (AddMonoidHom.mk' (δ₂ _) (h₂.2.1 _ hxW')) (h₂.2.2.2.1 _ hxW')
  let : Algebra Γ(Y.left, W) Γ(Y.left, Y.left.basicOpen f₀) :=
    (Y.left.presheaf.map (homOfLE hW'W).op).hom.toAlgebra
  have : IsLocalization.Away f₀ Γ(Y.left, Y.left.basicOpen f₀) :=
    hW.isLocalization_of_eq_basicOpen f₀ (homOfLE hW'W) rfl
  have hρ : ρ₁ = ρ₂ := by
    refine IsLocalization.ringHom_ext (M := Submonoid.powers f₀) (RingHom.ext fun a ↦ ?_)
    change ρ₁ (Y.left.presheaf.map (homOfLE hW'W).op a) = ρ₂ (Y.left.presheaf.map (homOfLE hW'W).op a)
    refine TrivSqZeroExt.ext ((hρ₁ _).1.trans (hρ₂ _).1.symm) ?_
    rw [(hρ₁ _).2, (hρ₂ _).2]
    change δ₁ _ (Y.left.presheaf.map (homOfLE hW'W).op a) = δ₂ _ (Y.left.presheaf.map (homOfLE hW'W).op a)
    rw [h₁.2.2.2.2 W _ hW'W hxW' a, h₂.2.2.2.2 W _ hW'W hxW' a, h]
  have hW' : δ₁ (Y.left.basicOpen f₀) = δ₂ (Y.left.basicOpen f₀) := by
    funext b
    have h1 := (hρ₁ b).2
    have h2 := (hρ₂ b).2
    rw [hρ] at h1
    exact h1.symm.trans h2
  rw [← h₁.2.2.2.2 U _ hW'U hxW' s, ← h₂.2.2.2.2 U _ hW'U hxW' s, hW']

open Classical in
/-- The derivative at the origin, read in the chart at the origin, of the sections over each open in
the direction `v` (zero over the opens missing the origin).
Source: HodgeConjecture `ComplexPoint.localChart` (at `2ead713`);
`ComplexPointTangent.chartDerivative_pointDerivation`. -/
def chartDerivFamily {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) : ∀ U : X.A.Opens, Γ(X.A, U) → ℂ :=
  fun U s ↦ if WeilTangentDerivation.origin X ∈ Point.overOpen U then
    fderiv ℂ (fun u ↦ Point.evaluate U s
        ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X)).symm u))
      (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X)) v
  else 0

theorem chartDerivFamily_of_mem {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) {U : X.A.Opens}
    (hU : WeilTangentDerivation.origin X ∈ Point.overOpen U) (s : Γ(X.A, U)) :
    chartDerivFamily X v U s =
      fderiv ℂ (fun u ↦ Point.evaluate U s
          ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
            (WeilTangentDerivation.origin X)).symm u))
        (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X)) v :=
  if_pos hU

theorem chartDerivFamily_of_not_mem {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) {U : X.A.Opens}
    (hU : WeilTangentDerivation.origin X ∉ Point.overOpen U) (s : Γ(X.A, U)) :
    chartDerivFamily X v U s = 0 :=
  if_neg hU

/-- The chart derivatives at the origin form a family of point derivations.
Source: `ComplexPointTangent.chartDerivative_pointDerivation`, `ComplexPointTangent.eventually_symm_mem`;
HodgeConjecture `Point.evaluate_res` (at `2ead713`). -/
theorem isPointDerivationFamily_chartDerivFamily {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) :
    WeilTangentDerivation.IsPointDerivationFamily (WeilTangentDerivation.origin X)
      (chartDerivFamily X v) := by
  refine ⟨fun U hU s ↦ chartDerivFamily_of_not_mem X v hU s, fun U hU a b ↦ ?_,
    fun U hU c ↦ ?_, fun U hU a b ↦ ?_, fun U V h hV s ↦ ?_⟩
  · obtain ⟨δ, hδ, -, -⟩ := ComplexPointTangent.chartDerivative_pointDerivation
      (dim (Over.mk X.f).left) (WeilTangentDerivation.origin X) hU v
    rw [chartDerivFamily_of_mem X v hU, chartDerivFamily_of_mem X v hU,
      chartDerivFamily_of_mem X v hU, ← hδ, ← hδ, ← hδ, map_add]
  · obtain ⟨δ, hδ, hc, -⟩ := ComplexPointTangent.chartDerivative_pointDerivation
      (dim (Over.mk X.f).left) (WeilTangentDerivation.origin X) hU v
    rw [chartDerivFamily_of_mem X v hU, ← hδ]
    exact hc c
  · obtain ⟨δ, hδ, -, hm⟩ := ComplexPointTangent.chartDerivative_pointDerivation
      (dim (Over.mk X.f).left) (WeilTangentDerivation.origin X) hU v
    rw [chartDerivFamily_of_mem X v hU, chartDerivFamily_of_mem X v hU,
      chartDerivFamily_of_mem X v hU, ← hδ, ← hδ, ← hδ]
    exact hm a b
  · rw [chartDerivFamily_of_mem X v hV, chartDerivFamily_of_mem X v (h hV)]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [ComplexPointTangent.eventually_symm_mem (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X) hV] with u hu
    exact (Point.evaluate_res h s _ hu).symm

/-- The chart derivatives at the origin, as a linear map from `ℂ^dim` to families.
Source: Mathlib `ContinuousLinearMap.map_add`, `ContinuousLinearMap.map_smul`. -/
def chartDerivLinear {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (∀ U : X.A.Opens, Γ(X.A, U) → ℂ) where
  toFun := chartDerivFamily X
  map_add' v w := by
    funext U s
    by_cases hU : WeilTangentDerivation.origin X ∈ Point.overOpen U
    · simp only [Pi.add_apply, chartDerivFamily_of_mem X _ hU, map_add]
    · simp only [Pi.add_apply, chartDerivFamily_of_not_mem X _ hU, add_zero]
  map_smul' c v := by
    funext U s
    by_cases hU : WeilTangentDerivation.origin X ∈ Point.overOpen U
    · simp only [Pi.smul_apply, chartDerivFamily_of_mem X _ hU, map_smul, smul_eq_mul,
        RingHom.id_apply]
    · simp only [Pi.smul_apply, chartDerivFamily_of_not_mem X _ hU, smul_zero]

/-- The exponential of `0` is the origin.
Source: `HodgeLean.Foundations.complexExponential_zero`; FLT at 6e837e75,
`RelativeGroupLaw.overHomToSchemeHomOver_one` (checked against source). -/
theorem exp_zero_eq_origin {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    (letI := X.L.grpObjOverMk;
      (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) 0).toMul) =
      WeilTangentDerivation.origin X := by
  letI := X.L.grpObjOverMk
  rw [complexExponential_zero, toMul_zero]
  exact one_eq_origin X

/-- The exponential of a complex polarised abelian scheme is holomorphic.
Source: `HodgeLean.Adapters.spec_mdifferentiable_complexExponential`;
`GoodReductionJacobian.RelativeGroupLaw.isCommMonObj_grpObjOverMk`. -/
theorem mdifferentiable_exp {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    letI := X.L.grpObjOverMk
    MDifferentiable 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) := by
  letI := X.L.grpObjOverMk
  haveI := X.L.isCommMonObj_grpObjOverMk X.comm
  exact HodgeLean.Adapters.spec_mdifferentiable_complexExponential (Over.mk X.f)
    (dim (Over.mk X.f).left)

/-- The differential of the exponential at `0` is the identity.
Source: `HodgeLean.Adapters.spec_mfderiv_complexExponential_zero`;
`GoodReductionJacobian.RelativeGroupLaw.isCommMonObj_grpObjOverMk`. -/
theorem mfderiv_exp_zero_apply {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (u : Fin (dim (Over.mk X.f).left) → ℂ) :
    letI := X.L.grpObjOverMk
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) 0 u = u := by
  letI := X.L.grpObjOverMk
  haveI := X.L.isCommMonObj_grpObjOverMk X.comm
  exact HodgeLean.Adapters.spec_mfderiv_complexExponential_zero (Over.mk X.f)
    (dim (Over.mk X.f).left) u

/-- Chain rule for the exponential followed by the map of complex points of an endomorphism.
Source: Mathlib `mfderiv_comp`. -/
theorem mfderiv_pointMap_comp_exp {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f) (v : Fin (dim (Over.mk X.f).left) → ℂ) :
    letI := X.L.grpObjOverMk
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) ((Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) ∘ (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul)) 0 v =
      mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) (WeilTangentDerivation.origin X) (mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) 0 v) := by
  letI := X.L.grpObjOverMk
  have hMd : MDifferentiableAt 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) (WeilTangentDerivation.origin X) :=
    ((HodgeLean.Adapters.spec_contMDiff_pointMap _ _ _ _
      (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) _).mdifferentiableAt (by simp)
  rw [← exp_zero_eq_origin X] at hMd
  rw [mfderiv_comp (0 : Fin (dim (Over.mk X.f).left) → ℂ) hMd (mdifferentiable_exp X 0),
    exp_zero_eq_origin X]
  rfl

/-- The differential of the exponential at any point equal to `0` is the identity.
Source: `mfderiv_exp_zero_apply`. -/
theorem mfderiv_exp_apply_of_eq_zero {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (x : Fin (dim (Over.mk X.f).left) → ℂ) (hx : x = 0) (u : Fin (dim (Over.mk X.f).left) → ℂ) :
    letI := X.L.grpObjOverMk
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) x u = u := by
  subst hx
  exact mfderiv_exp_zero_apply X u

/-- A linear map of `ℂ^dim`, as a continuous linear map.
Source: Mathlib `LinearMap.continuous_of_finiteDimensional`. -/
def lieActionCLM {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)) :
    (Fin (dim (Over.mk X.f).left) → ℂ) →L[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ) :=
  ⟨A, A.continuous_of_finiteDimensional⟩

/-- Chain rule for a linear map followed by the exponential, as continuous linear maps.
Source: Mathlib `HasMFDerivAt.comp`, `hasMFDerivAt_iff_hasFDerivAt`. -/
theorem mfderiv_exp_comp_linear_eq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)) :
    letI := X.L.grpObjOverMk
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) ((fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) ∘ A) 0 =
      (mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) (A 0)).comp (lieActionCLM X A) := by
  letI := X.L.grpObjOverMk
  have hAm : HasMFDerivAt 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (A : _ → _) 0 (lieActionCLM X A) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (lieActionCLM X A).hasFDerivAt
  exact ((mdifferentiable_exp X (A 0)).hasMFDerivAt.comp
    (0 : Fin (dim (Over.mk X.f).left) → ℂ) hAm).mfderiv

/-- Chain rule for a linear map followed by the exponential.
Source: `mfderiv_exp_comp_linear_eq`, `mfderiv_exp_apply_of_eq_zero`. -/
theorem mfderiv_exp_comp_linear {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (v : Fin (dim (Over.mk X.f).left) → ℂ) :
    letI := X.L.grpObjOverMk
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) ((fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) ∘ A) 0 v = A v := by
  letI := X.L.grpObjOverMk
  rw [mfderiv_exp_comp_linear_eq X A]
  exact mfderiv_exp_apply_of_eq_zero X (A 0) (map_zero A) (A v)

/-- An endomorphism over the base whose map of complex points intertwines the exponential with `A`
has differential `A` at the origin: `exp` has differential the identity at `0`.
Source: Mathlib `mfderiv_comp`, `HasMFDerivAt.comp`; `HodgeLean.Adapters.spec_mfderiv_complexExponential_zero`,
`HodgeLean.Adapters.spec_mdifferentiable_complexExponential`, `HodgeLean.Adapters.spec_contMDiff_pointMap`. -/
theorem mfderiv_pointMap_origin {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hA : letI := X.L.grpObjOverMk
      ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
          (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) :
    mfderiv 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) (WeilTangentDerivation.origin X) v = A v := by
  letI := X.L.grpObjOverMk
  have hfun : (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) ∘ (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) = (fun w ↦ (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) w).toMul) ∘ A := funext hA
  have h1 := mfderiv_pointMap_comp_exp X e he v
  rw [hfun, mfderiv_exp_comp_linear X A v, mfderiv_exp_zero_apply X v] at h1
  exact h1.symm

/-- The chart derivatives at the origin are natural for an endomorphism over the base with Lie
action `A`.
Source: Mathlib `HasFDerivAt.comp`, `Filter.EventuallyEq.fderiv_eq`;
`ComplexPointTangent.mfderiv_pointMap_eq`, `ComplexPointTangent.differentiableAt_chartRep`,
`ComplexPointTangent.differentiableAt_evaluate`, `PointDerivationLift.evaluate_appLE`. -/
theorem chartDerivFamily_naturality {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hA : letI := X.L.grpObjOverMk
      ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
          (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (v : Fin (dim (Over.mk X.f).left) → ℂ) (U : X.A.Opens) (s : Γ(X.A, U)) :
    chartDerivFamily X (A v) U s = chartDerivFamily X v (e ⁻¹ᵁ U) (e.app U s) := by
  have h0 : Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
      (WeilTangentDerivation.origin X) = WeilTangentDerivation.origin X := by
    letI := X.L.grpObjOverMk
    have h := hA 0
    rw [map_zero, complexExponential_zero, toMul_zero, one_eq_origin] at h
    exact h
  by_cases hU : WeilTangentDerivation.origin X ∈ Point.overOpen U
  swap
  · have hU' : WeilTangentDerivation.origin X ∉ Point.overOpen (e ⁻¹ᵁ U) := fun h ↦
      hU (h0 ▸ (Point.mem_overOpen_map_iff (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) _ U).mpr h)
    rw [chartDerivFamily_of_not_mem X _ hU, chartDerivFamily_of_not_mem X _ hU']
  have hU' : WeilTangentDerivation.origin X ∈ Point.overOpen (e ⁻¹ᵁ U) :=
    (Point.mem_overOpen_map_iff (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) _ U).mp (h0.symm ▸ hU)
  rw [chartDerivFamily_of_mem X _ hU, chartDerivFamily_of_mem X _ hU']
  have hs := ComplexPoint.mem_localChart_source (Over.mk X.f) (dim (Over.mk X.f).left)
    (WeilTangentDerivation.origin X)
  have hR := ComplexPointTangent.differentiableAt_chartRep (dim (Over.mk X.f).left)
    (dim (Over.mk X.f).left) (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
    (WeilTangentDerivation.origin X)
  have hmf := ComplexPointTangent.mfderiv_pointMap_eq (dim (Over.mk X.f).left)
    (dim (Over.mk X.f).left) (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
    (WeilTangentDerivation.origin X)
  rw [h0] at hR hmf
  have hH := ComplexPointTangent.differentiableAt_evaluate (dim (Over.mk X.f).left)
    (WeilTangentDerivation.origin X) hU s
  have hRo : ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)
      (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
        ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X)).symm
          (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
            (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X)))) =
      ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X) := by
    rw [(ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X)).left_inv hs, h0]
  have hcomp := (hRo.symm ▸ hH.hasFDerivAt).comp
    (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X)) hR.hasFDerivAt
  have hcont : ContinuousAt (fun u ↦ Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
      ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)).symm u))
      (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X)) :=
    (Point.continuous_map _).continuousAt.comp
      ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)).continuousAt_symm
        ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X)).map_source hs))
  have hmem : Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
      ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)).symm
        (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X))) ∈
      (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)).source := by
    rw [(ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X)).left_inv hs, h0]
    exact hs
  have hsrc := hcont ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
    (WeilTangentDerivation.origin X)).open_source.mem_nhds hmem)
  have heq : (fun u ↦ Point.evaluate (e ⁻¹ᵁ U) (e.app U s)
        ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X)).symm u)) =ᶠ[𝓝
        (ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X) (WeilTangentDerivation.origin X))]
      (fun u' ↦ Point.evaluate U s
        ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
          (WeilTangentDerivation.origin X)).symm u')) ∘
      (fun u ↦ ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
        (WeilTangentDerivation.origin X)
        (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
          ((ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
            (WeilTangentDerivation.origin X)).symm u))) := by
    filter_upwards [hsrc, ComplexPointTangent.eventually_symm_mem (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X) hU'] with u hu hu'
    simp only [Function.comp_apply]
    rw [(ComplexPoint.localChart (Over.mk X.f) (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X)).left_inv hu, Scheme.Hom.app_eq_appLE]
    exact PointDerivationLift.evaluate_appLE (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
      le_rfl s _ hu'
  rw [heq.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← hmf, hRo]
  congr 1
  exact (mfderiv_pointMap_origin X e he A hA v).symm

/-- **Derivatives along the exponential are the point derivations.** Differentiating
sections along the exponential at `0` is a linear injection of `ℂ^dim` onto the families of point
derivations at the origin, and an endomorphism over the base with Lie action `A` acts on these
derivatives through `A`. -/
theorem exists_expDerivationFamily {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    ∃ D : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (∀ U : X.A.Opens, Γ(X.A, U) → ℂ),
      Function.Injective D ∧
      (∀ v, WeilTangentDerivation.IsPointDerivationFamily (WeilTangentDerivation.origin X) (D v)) ∧
      (∀ δ, WeilTangentDerivation.IsPointDerivationFamily (WeilTangentDerivation.origin X) δ →
        ∃ v, D v = δ) ∧
      ∀ (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
        (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)),
        (letI := X.L.grpObjOverMk
          ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
              (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
            (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul) →
        ∀ v U s, D (A v) U s = D v (e ⁻¹ᵁ U) (e.app U s) := by
  refine ⟨chartDerivLinear X, fun v w h ↦ ?_, isPointDerivationFamily_chartDerivFamily X,
    fun δ hδ ↦ ?_, fun e he A hA v U s ↦ chartDerivFamily_naturality X e he A hA v U s⟩
  · change chartDerivFamily X v = chartDerivFamily X w at h
    obtain ⟨-, hxC⟩ := ComplexPointTangent.coordinateOpen_isAffine_mem (dim (Over.mk X.f).left)
      (WeilTangentDerivation.origin X)
    funext j
    have hj := congrFun (congrFun h _) ((ComplexPoint.localEtaleCoordinates (Over.mk X.f)
      (dim (Over.mk X.f).left) (WeilTangentDerivation.origin X)).ambientCoordinateSection j)
    rw [chartDerivFamily_of_mem X _ hxC, chartDerivFamily_of_mem X _ hxC,
      ComplexPointTangent.fderiv_coordinate, ComplexPointTangent.fderiv_coordinate] at hj
    exact hj
  · have htop : WeilTangentDerivation.origin X ∈ Point.overOpen (⊤ : X.A.Opens) := trivial
    obtain ⟨W, hW, hxW, -⟩ := ComplexPointTangent.exists_affine_le (Over.mk X.f)
      (WeilTangentDerivation.origin X) htop
    obtain ⟨v, hv⟩ := PointDerivationChart.pointDerivation_eq_chartDerivative
      (dim (Over.mk X.f).left) (WeilTangentDerivation.origin X) W hW hxW
      (AddMonoidHom.mk' (δ W) (hδ.2.1 W hxW)) (hδ.2.2.1 W hxW) (hδ.2.2.2.1 W hxW)
    refine ⟨v, eq_of_isPointDerivationFamily (isPointDerivationFamily_chartDerivFamily X v) hδ
      hW hxW ?_⟩
    funext b
    exact (chartDerivFamily_of_mem X v hxW b).trans (hv b)

/-- An endomorphism over the base fixing the origin pushes first-order points at the origin to
first-order points at the origin.
Source: FLT at 6e837e75, `CerednikDrinfeld.QM.IsTangentVector`, `pushPt` (checked against source). -/
theorem isTangentVector_pushPt {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
    (h0 : Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) (WeilTangentDerivation.origin X) =
      WeilTangentDerivation.origin X)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) :
    IsTangentVector X.L ℂ (RingHom.id ℂ) (pushPt e he P) := by
  have hgeom : geomPoint ℂ (RingHom.id ℂ) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simp only [geomPoint]
    exact Spec.map_id _
  have hfix : (X.L.one (geomPoint ℂ (RingHom.id ℂ))).1 ≫ e =
      (X.L.one (geomPoint ℂ (RingHom.id ℂ))).1 := by
    rw [hgeom]
    exact congrArg (fun z : ComplexPoint (Over.mk X.f) ↦ z.left) h0
  change tangentZero ℂ ≫ P.1 ≫ e = (X.L.one (geomPoint ℂ (RingHom.id ℂ))).1
  rw [← Category.assoc, hP, hfix]

/-- **Evaluation through the global sections of `Spec ℂ`.** At a complex point `z` of `U`, the value
of a section over `U` is its pullback along `z` to `Γ(Spec ℂ, ⊤) ≅ ℂ`.
Source: Mathlib `AlgebraicGeometry.Scheme.germ_stalkClosedPointTo`; HodgeConjecture
`Point.evaluate` (at `2ead713`). -/
theorem evaluate_eq_appLE {Y : Over (Spec (CommRingCat.of ℂ))} (z : ComplexPoint Y)
    {U : Y.left.Opens} (hz : z ∈ Point.overOpen U) (s : Γ(Y.left, U)) :
    Point.evaluate U s z =
      (z.left.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem z.left hz).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) s := by
  rw [Point.evaluate, dif_pos (show Point.underlying z ∈ U from hz)]
  have h := Scheme.germ_stalkClosedPointTo (R := CommRingCat.of ℂ) (X := Y.left) z.left U hz
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s

/-- **Global sections along `Spec.map φ`.** Pulling back global sections along `Spec.map φ` is `φ`
under the identifications `Γ(Spec R, ⊤) ≅ R`.
Source: Mathlib `AlgebraicGeometry.Scheme.ΓSpecIso_naturality`, `Scheme.Hom.appLE_eq_app`. -/
theorem SpecMap_appLE_top_of_eq {R S : CommRingCat} (k : Spec S ⟶ Spec R) (φ : R ⟶ S)
    (hk : k = Spec.map φ) (e : (⊤ : (Spec S).Opens) ≤ k ⁻¹ᵁ ⊤) :
    k.appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ φ := by
  subst hk
  rw [show (Spec.map φ).appLE ⊤ ⊤ e = (Spec.map φ).appTop from Scheme.Hom.appLE_eq_app _]
  exact Scheme.ΓSpecIso_naturality φ

/-- **Pullback to the global sections along a composite with `Spec.map φ`.** For a local
homomorphism `φ : R ⟶ S` of local rings and `f' = Spec.map φ ≫ f`, pulling a section back along
`f'` to `Γ(Spec S, ⊤) ≅ S` is pulling it back along `f` to `Γ(Spec R, ⊤) ≅ R`, then applying `φ`.
Source: Mathlib `AlgebraicGeometry.Scheme.ΓSpecIso_naturality`, `Scheme.Hom.naturality`. -/
theorem appLE_top_SpecMap_comp {R S : CommRingCat} [IsLocalRing R] [IsLocalRing S] (φ : R ⟶ S)
    {X : Scheme} (f : Spec R ⟶ X) (f' : Spec S ⟶ X) (hf : f' = Spec.map φ ≫ f) {U : X.Opens}
    (h : f (IsLocalRing.closedPoint R) ∈ U) (h' : f' (IsLocalRing.closedPoint S) ∈ U) :
    f'.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem f' h').ge ≫ (Scheme.ΓSpecIso S).hom =
      f.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem f h).ge ≫
        (Scheme.ΓSpecIso R).hom ≫ φ := by
  subst hf
  have hc := Scheme.Hom.appLE_comp_appLE (Spec.map φ) f U ⊤ ⊤
    (Scheme.preimage_eq_top_of_closedPoint_mem f h).ge (by intro _ _; trivial)
  rw [← hc, Category.assoc]
  exact congrArg (fun k ↦ f.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem f h).ge ≫ k)
    (SpecMap_appLE_top_of_eq (Spec.map φ) φ rfl _)

/-- On the opens containing the image of the closed point, `tangentDerivation` is the
`ε`-coefficient of the pulled-back section.
Source: `WeilTangentDerivation.tangentDerivation` (definition). -/
theorem tangentDerivation_of_mem {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f) {U : X.A.Opens}
    (h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U) (s : Γ(X.A, U)) :
    WeilTangentDerivation.tangentDerivation X P U s =
      ((P.1.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom) s).snd :=
  dif_pos h

/-- On the other opens, `tangentDerivation` is zero.
Source: `WeilTangentDerivation.tangentDerivation` (definition). -/
theorem tangentDerivation_of_not_mem {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f) {U : X.A.Opens}
    (h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U) (s : Γ(X.A, U)) :
    WeilTangentDerivation.tangentDerivation X P U s = 0 :=
  dif_neg h

/-- The first projection `ℂ[ε] → ℂ` is a local homomorphism.
Source: Mathlib `TrivSqZeroExt.isUnit_iff_isUnit_fst`. -/
theorem isLocalHom_ofHom_fst :
    IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom).hom :=
  ⟨fun _ ha ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha⟩

/-- `tangentScale c` is a local homomorphism on `ℂ[ε]`.
Source: Mathlib `TrivSqZeroExt.isUnit_iff_isUnit_fst`, `TrivSqZeroExt.fst_map`. -/
theorem isLocalHom_ofHom_scale (c : ℂ) :
    IsLocalHom (CommRingCat.ofHom
      (TrivSqZeroExt.map (R' := ℂ) (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).toRingHom).hom :=
  ⟨fun x ha ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (by simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.mp ha)⟩

/-- The origin is the reduction of every first-order point at the origin.
Source: FLT at 6e837e75, `CerednikDrinfeld.QM.IsTangentVector`, `geomPoint` (checked against
source). -/
theorem origin_left_eq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) :
    (WeilTangentDerivation.origin X).left = tangentZero ℂ ≫ P.1 := by
  have hgeom : geomPoint ℂ (RingHom.id ℂ) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simp only [geomPoint]
    exact Spec.map_id _
  have h : tangentZero ℂ ≫ P.1 = (X.L.one (geomPoint ℂ (RingHom.id ℂ))).1 := hP
  rw [h, hgeom]
  rfl

/-- A first-order point at the origin sends the closed point to the origin.
Source: Mathlib `AlgebraicGeometry.Spec_closedPoint`; FLT at 6e837e75,
`CerednikDrinfeld.QM.IsTangentVector` (checked against source). -/
theorem closedPoint_of_isTangentVector {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) :
    P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) =
      (WeilTangentDerivation.origin X).left (IsLocalRing.closedPoint ℂ) := by
  have := isLocalHom_ofHom_fst
  rw [origin_left_eq X P hP]
  change P.1 _ = P.1 (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
    (IsLocalRing.closedPoint ℂ))
  rw [Spec_closedPoint]

/-- The origin lies in an open exactly when the closed point of a first-order point at the origin
does.
Source: `closedPoint_of_isTangentVector`; HodgeConjecture `Point.underlying` (at `2ead713`). -/
theorem origin_mem_iff {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) (U : X.A.Opens) :
    WeilTangentDerivation.origin X ∈ Point.overOpen U ↔
      P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := by
  rw [closedPoint_of_isTangentVector X P hP]
  exact Iff.rfl

/-- **The reduction of a first-order point is evaluation at the origin.** For a first-order point
`P` at the origin and a section `s` over an open containing the origin, the constant term of the
pullback of `s` along `P` is the value of `s` at the origin.
Source: `appLE_top_SpecMap_comp`, `evaluate_eq_appLE`. -/
theorem fst_appLE_of_isTangentVector {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) {U : X.A.Opens}
    (h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U) (s : Γ(X.A, U)) :
    ((P.1.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom) s).fst =
      Point.evaluate U s (WeilTangentDerivation.origin X) := by
  have h0 : WeilTangentDerivation.origin X ∈ Point.overOpen U := (origin_mem_iff X P hP U).2 h
  have hc := appLE_top_SpecMap_comp (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
    P.1 (WeilTangentDerivation.origin X).left (origin_left_eq X P hP) h h0
  rw [evaluate_eq_appLE _ h0, hc]
  rfl

/-- **First-order points at the origin give point derivations.**
Source: `fst_appLE_of_isTangentVector`; Mathlib `TrivSqZeroExt.snd_mul`,
`Scheme.Hom.map_appLE`, `Scheme.Hom.appLE_comp_appLE`. -/
theorem isPointDerivationFamily_tangentDerivation {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) :
    WeilTangentDerivation.IsPointDerivationFamily (WeilTangentDerivation.origin X)
      (WeilTangentDerivation.tangentDerivation X P) := by
  refine ⟨fun U hU s ↦ ?_, fun U hU a b ↦ ?_, fun U hU c ↦ ?_, fun U hU a b ↦ ?_,
    fun U V hVU hV s ↦ ?_⟩
  · exact tangentDerivation_of_not_mem X P (fun h ↦ hU ((origin_mem_iff X P hP U).2 h)) s
  · have h := (origin_mem_iff X P hP U).1 hU
    rw [tangentDerivation_of_mem X P h, tangentDerivation_of_mem X P h,
      tangentDerivation_of_mem X P h, map_add, TrivSqZeroExt.snd_add]
  · have h := (origin_mem_iff X P hP U).1 hU
    rw [tangentDerivation_of_mem X P h]
    have hk := SpecMap_appLE_top_of_eq (P.1 ≫ X.f)
      (CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ))) P.2 (by simp)
    have happ := Scheme.Hom.appLE_comp_appLE P.1 X.f ⊤ U ⊤ (by simp)
      (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge
    have h2 : X.f.appLE ⊤ U (by simp) ≫ P.1.appLE U ⊤
        (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge ≫
          (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ)) := by
      rw [← Category.assoc, happ, hk]
    have h3 := congrArg (fun φ ↦ (φ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)).snd) h2
    refine h3.trans ?_
    exact TrivSqZeroExt.snd_inl (M := ℂ) (algebraMap ℂ ℂ c)
  · have h := (origin_mem_iff X P hP U).1 hU
    rw [tangentDerivation_of_mem X P h, tangentDerivation_of_mem X P h,
      tangentDerivation_of_mem X P h, map_mul, TrivSqZeroExt.snd_mul,
      fst_appLE_of_isTangentVector X P hP h, fst_appLE_of_isTangentVector X P hP h]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  · have h := (origin_mem_iff X P hP V).1 hV
    have hU : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := hVU h
    rw [tangentDerivation_of_mem X P h, tangentDerivation_of_mem X P hU]
    have hm := Scheme.Hom.map_appLE P.1 (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge
      (homOfLE hVU).op
    exact congrArg (fun φ ↦ ((φ ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom) s).snd) hm

/-- **Naturality of `tangentDerivation` under endomorphisms over the base.**
Source: Mathlib `AlgebraicGeometry.Scheme.Hom.comp_appLE`; FLT at 6e837e75,
`CerednikDrinfeld.QM.pushPt` (checked against source). -/
theorem tangentDerivation_pushPt {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f) (P : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (U : X.A.Opens) (s : Γ(X.A, U)) :
    WeilTangentDerivation.tangentDerivation X (pushPt e he P) U s =
      WeilTangentDerivation.tangentDerivation X P (e ⁻¹ᵁ U) (e.app U s) := by
  by_cases h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ e ⁻¹ᵁ U
  · have h' : (pushPt e he P).1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := h
    rw [tangentDerivation_of_mem X _ h', tangentDerivation_of_mem X P h]
    have hc := Scheme.Hom.comp_appLE P.1 e U ⊤
      (Scheme.preimage_eq_top_of_closedPoint_mem (P.1 ≫ e) h').ge
    have := congrArg (fun φ ↦ ((φ ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom) s).snd) hc
    exact this
  · have h' : (pushPt e he P).1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U := h
    rw [tangentDerivation_of_not_mem X _ h', tangentDerivation_of_not_mem X P h]

/-- **`tangentScale c` multiplies `tangentDerivation` by `c`.**
Source: `appLE_top_SpecMap_comp`; Mathlib `TrivSqZeroExt.snd_map`; FLT at 6e837e75,
`CerednikDrinfeld.QM.tangentScale` (checked against source). -/
theorem tangentDerivation_scale {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (c : ℂ)
    (P Q : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hQ : Q.1 = tangentScale ℂ c ≫ P.1) :
    WeilTangentDerivation.tangentDerivation X Q = c • WeilTangentDerivation.tangentDerivation X P := by
  have := isLocalHom_ofHom_scale c
  have hcp : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) =
      P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) := by
    rw [hQ]
    change P.1 (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (R' := ℂ) (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).toRingHom)
        (IsLocalRing.closedPoint (DualNumber ℂ))) = _
    rw [Spec_closedPoint]
  funext U s
  by_cases h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U
  · have h' : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := hcp ▸ h
    rw [Pi.smul_apply, Pi.smul_apply, tangentDerivation_of_mem X Q h',
      tangentDerivation_of_mem X P h]
    have hc := appLE_top_SpecMap_comp (CommRingCat.ofHom
      (TrivSqZeroExt.map (R' := ℂ) (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).toRingHom) P.1 Q.1 hQ h h'
    rw [hc]
    simp
  · have h' : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U := hcp ▸ h
    rw [Pi.smul_apply, Pi.smul_apply, tangentDerivation_of_not_mem X Q h',
      tangentDerivation_of_not_mem X P h, smul_zero]

/-! ### The group law on first-order points

`ℂ[ε₁][ε₂]` (`DualNumber (DualNumber ℂ)`) carries the two first-order points `P ∘ π₁` and
`Q ∘ π₂`; their product `M` restricts along `ε₂ ↦ 0`, `ε₁ ↦ 0` and the diagonal `ε₁, ε₂ ↦ ε` to
`P · 1 = P`, `1 · Q = Q` and `P · Q` (naturality of the group law), and the `ε`-coefficients of
these three restrictions of any element add up. -/

/-- `ε ↦ ε₂`: the second inclusion `ℂ[ε] → ℂ[ε₁][ε₂]`.
Source: Mathlib `TrivSqZeroExt` (ring structure). -/
def twoDualSecond : DualNumber ℂ →+* DualNumber (DualNumber ℂ) where
  toFun x := TrivSqZeroExt.inl (TrivSqZeroExt.inl x.fst) +
    TrivSqZeroExt.inr (TrivSqZeroExt.inl x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [smul_eq_mul, op_smul_eq_smul] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

/-- `ε₂ ↦ 0`, `ε₁ ↦ ε`: the first projection `ℂ[ε₁][ε₂] → ℂ[ε]`.
Source: Mathlib `TrivSqZeroExt.fst_mul`. -/
def twoDualKillSecond : DualNumber (DualNumber ℂ) →+* DualNumber ℂ where
  toFun r := r.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

/-- `ε₁ ↦ 0`, `ε₂ ↦ ε`.
Source: Mathlib `TrivSqZeroExt.fst_mul`, `TrivSqZeroExt.snd_mul`. -/
def twoDualKillFirst : DualNumber (DualNumber ℂ) →+* DualNumber ℂ where
  toFun r := TrivSqZeroExt.inl r.fst.fst + TrivSqZeroExt.inr r.snd.fst
  map_one' := by ext <;> simp
  map_mul' r s := by ext <;> simp [smul_eq_mul, op_smul_eq_smul] <;> ring
  map_zero' := by ext <;> simp
  map_add' r s := by ext <;> simp <;> ring

/-- The diagonal `ε₁, ε₂ ↦ ε`.
Source: Mathlib `TrivSqZeroExt.fst_mul`, `TrivSqZeroExt.snd_mul`. -/
def twoDualDiag : DualNumber (DualNumber ℂ) →+* DualNumber ℂ where
  toFun r := TrivSqZeroExt.inl r.fst.fst + TrivSqZeroExt.inr (r.fst.snd + r.snd.fst)
  map_one' := by ext <;> simp
  map_mul' r s := by ext <;> simp [smul_eq_mul, op_smul_eq_smul] <;> ring
  map_zero' := by ext <;> simp
  map_add' r s := by ext <;> simp <;> ring

/-- `ℂ[ε₁][ε₂]` is a local ring: an element is a unit when its constant term is nonzero.
Source: Mathlib `TrivSqZeroExt.isUnit_iff_isUnit_fst`,
`IsLocalRing.of_isUnit_or_isUnit_one_sub_self`. -/
instance isLocalRing_twoDual : IsLocalRing (DualNumber (DualNumber ℂ)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
      isUnit_iff_ne_zero]
    by_cases h : a.fst.fst = 0
    · right
      rw [h, sub_zero]
      exact one_ne_zero
    · exact Or.inl h

/-- A ring map `ℂ[ε₁][ε₂] → ℂ[ε]` keeping the constant term is local.
Source: Mathlib `TrivSqZeroExt.isUnit_iff_isUnit_fst`. -/
theorem isLocalHom_of_fst_fst (φ : DualNumber (DualNumber ℂ) →+* DualNumber ℂ)
    (hφ : ∀ r, (φ r).fst = r.fst.fst) : IsLocalHom (CommRingCat.ofHom φ).hom :=
  ⟨fun r hr ↦ by
    have h1 := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hr
    rw [CommRingCat.hom_ofHom, hφ] at h1
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h1)⟩

/-- **The `ε`-coefficient of the diagonal is the sum of the two restrictions.**
Source: definitions of `twoDualDiag`, `twoDualKillSecond`, `twoDualKillFirst`. -/
theorem snd_twoDualDiag (r : DualNumber (DualNumber ℂ)) :
    (twoDualDiag r).snd = (twoDualKillSecond r).snd + (twoDualKillFirst r).snd := by
  simp [twoDualDiag, twoDualKillSecond, twoDualKillFirst]

/-- The composites of the inclusions with the restrictions, as maps of rings.
Source: definitions of the maps; Mathlib `TrivSqZeroExt.ext`. -/
theorem twoDual_comp_eqs :
    (CommRingCat.ofHom (TrivSqZeroExt.inlHom (DualNumber ℂ) (DualNumber ℂ)) ≫
        CommRingCat.ofHom twoDualKillSecond = 𝟙 (CommRingCat.of (DualNumber ℂ))) ∧
    (CommRingCat.ofHom twoDualSecond ≫ CommRingCat.ofHom twoDualKillFirst =
        𝟙 (CommRingCat.of (DualNumber ℂ))) ∧
    (CommRingCat.ofHom (TrivSqZeroExt.inlHom (DualNumber ℂ) (DualNumber ℂ)) ≫
        CommRingCat.ofHom twoDualDiag = 𝟙 (CommRingCat.of (DualNumber ℂ))) ∧
    (CommRingCat.ofHom twoDualSecond ≫ CommRingCat.ofHom twoDualDiag =
        𝟙 (CommRingCat.of (DualNumber ℂ))) ∧
    (CommRingCat.ofHom twoDualSecond ≫ CommRingCat.ofHom twoDualKillSecond =
        CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
          CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ))) ∧
    (CommRingCat.ofHom (TrivSqZeroExt.inlHom (DualNumber ℂ) (DualNumber ℂ)) ≫
        CommRingCat.ofHom twoDualKillFirst =
      CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
          CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ))) ∧
    (CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ)) ≫
        CommRingCat.ofHom twoDualSecond =
      CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ)) ≫
        CommRingCat.ofHom (TrivSqZeroExt.inlHom (DualNumber ℂ) (DualNumber ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [twoDualSecond, twoDualKillSecond, twoDualKillFirst, twoDualDiag,
      TrivSqZeroExt.algebraMap_eq_inl']

/-- **Restricting a product of pulled-back points.** For points `P`, `Q` over `t'`, two maps
`π₁, π₂ : T ⟶ T'` with `π₂ ≫ t' = π₁ ≫ t'` and `k : T' ⟶ T`, the restriction along `k` of the
product of `P ∘ π₁` and `Q ∘ π₂` is the product of `P ∘ (k ≫ π₁)` and `Q ∘ (k ≫ π₂)`.
Source: FLT at 6e837e75, `GoodReductionJacobian.RelativeGroupLaw.mul_natural` (checked against
source). -/
theorem comp_mul_restrict {A T T' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of ℂ)}
    (L : RelativeGroupLaw ℂ f) (t' : T' ⟶ Spec (CommRingCat.of ℂ)) (π₁ π₂ : T ⟶ T')
    (hπ : π₂ ≫ t' = π₁ ≫ t') (P Q : SchemeHomOver t' f) (k : T' ⟶ T) (a b : T' ⟶ T')
    (h1 : k ≫ π₁ = a) (h2 : k ≫ π₂ = b) (hk : k ≫ π₁ ≫ t' = t') (ha : a ≫ t' = t')
    (hb : b ≫ t' = t') :
    k ≫ (L.mul (π₁ ≫ t') (schemeHomOverComp π₁ rfl P) (schemeHomOverComp π₂ hπ Q)).1 =
      (L.mul t' (schemeHomOverComp a ha P) (schemeHomOverComp b hb Q)).1 := by
  have hn := L.mul_natural (π₁ ≫ t') t' k hk (schemeHomOverComp π₁ rfl P)
    (schemeHomOverComp π₂ hπ Q)
  have hx : schemeHomOverComp k hk (schemeHomOverComp π₁ rfl P) = schemeHomOverComp a ha P :=
    Subtype.ext (by
      change k ≫ π₁ ≫ P.1 = a ≫ P.1
      rw [← Category.assoc, h1])
  have hy : schemeHomOverComp k hk (schemeHomOverComp π₂ hπ Q) = schemeHomOverComp b hb Q :=
    Subtype.ext (by
      change k ≫ π₂ ≫ Q.1 = b ≫ Q.1
      rw [← Category.assoc, h2])
  rw [hx, hy] at hn
  exact congrArg Subtype.val hn

/-- Pulling a point back along the identity does nothing.
Source: FLT at 6e837e75, `GoodReductionJacobian.schemeHomOverComp` (checked against source). -/
theorem schemeHomOverComp_id {A T : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of ℂ)}
    {t : T ⟶ Spec (CommRingCat.of ℂ)} (h : 𝟙 T ≫ t = t) (P : SchemeHomOver t f) :
    schemeHomOverComp (𝟙 T) h P = P :=
  Subtype.ext (Category.id_comp _)

/-- A first-order point at the origin pulled back along `ℂ[ε] → ℂ → ℂ[ε]` is the unit.
Source: FLT at 6e837e75, `GoodReductionJacobian.RelativeGroupLaw.one_natural`,
`CerednikDrinfeld.QM.IsTangentVector` (checked against source). -/
theorem comp_tangentZero_eq_one {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (Q : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hQ : IsTangentVector X.L ℂ (RingHom.id ℂ) Q)
    (h : (tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ) ≫ tangentBase ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ)) :
    schemeHomOverComp (tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ) h Q =
      X.L.one (tangentBase ℂ (RingHom.id ℂ)) := by
  have hgeom : geomPoint ℂ (RingHom.id ℂ) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simp only [geomPoint]
    exact Spec.map_id _
  have hψ : tangentBase ℂ (RingHom.id ℂ) ≫ geomPoint ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ) := by
    rw [hgeom, Category.comp_id]
  have h1 := X.L.one_natural (geomPoint ℂ (RingHom.id ℂ)) (tangentBase ℂ (RingHom.id ℂ))
    (tangentBase ℂ (RingHom.id ℂ)) hψ
  rw [← h1]
  apply Subtype.ext
  change (tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ) ≫ Q.1 =
    tangentBase ℂ (RingHom.id ℂ) ≫ (X.L.one (geomPoint ℂ (RingHom.id ℂ))).1
  rw [Category.assoc]
  exact congrArg (tangentBase ℂ (RingHom.id ℂ) ≫ ·) hQ

/-- **The group law is addition on first-order points.** For first-order points `P`, `Q` at the
origin, the `ε`-part of the sections pulled back along `X.L.mul P Q` is the sum of the `ε`-parts
along `P` and along `Q`: the product `M` of `P ∘ π₁` and `Q ∘ π₂` over `ℂ[ε₁][ε₂]` restricts to `P`,
`Q` and `P · Q` along `ε₂ ↦ 0`, `ε₁ ↦ 0` and the diagonal. Source: Mumford, *Abelian Varieties*
(1970), §4 (the differential of the group law at the origin is addition; citation not checked
against the text); FLT at 6e837e75, `GoodReductionJacobian.RelativeGroupLaw.mul_natural`, `mul_one`,
`one_mul` (checked against source). -/
theorem tangentDerivation_mul {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P Q : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) (hQ : IsTangentVector X.L ℂ (RingHom.id ℂ) Q) :
    WeilTangentDerivation.tangentDerivation X (X.L.mul (tangentBase ℂ (RingHom.id ℂ)) P Q) =
      WeilTangentDerivation.tangentDerivation X P + WeilTangentDerivation.tangentDerivation X Q := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := twoDual_comp_eqs
  obtain ⟨π₁, hπ₁⟩ : ∃ π : Spec (CommRingCat.of (DualNumber (DualNumber ℂ))) ⟶
      Spec (CommRingCat.of (DualNumber ℂ)),
      π = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (DualNumber ℂ) (DualNumber ℂ))) :=
    ⟨_, rfl⟩
  obtain ⟨π₂, hπ₂⟩ : ∃ π : Spec (CommRingCat.of (DualNumber (DualNumber ℂ))) ⟶
      Spec (CommRingCat.of (DualNumber ℂ)), π = Spec.map (CommRingCat.ofHom twoDualSecond) :=
    ⟨_, rfl⟩
  have htB : tangentBase ℂ (RingHom.id ℂ) =
      Spec.map (CommRingCat.ofHom ((algebraMap ℂ (DualNumber ℂ)).comp (RingHom.id ℂ))) := rfl
  have htZ : tangentZero ℂ = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) :=
    rfl
  have hπ : π₂ ≫ tangentBase ℂ (RingHom.id ℂ) = π₁ ≫ tangentBase ℂ (RingHom.id ℂ) := by
    rw [hπ₁, hπ₂, htB, ← Spec.map_comp, ← Spec.map_comp, e7]
  obtain ⟨M, hM⟩ : ∃ M, M = X.L.mul (π₁ ≫ tangentBase ℂ (RingHom.id ℂ))
      (schemeHomOverComp π₁ rfl P) (schemeHomOverComp π₂ hπ Q) := ⟨_, rfl⟩
  -- the three restrictions
  have k1π₁ : Spec.map (CommRingCat.ofHom twoDualKillSecond) ≫ π₁ = 𝟙 _ := by
    rw [hπ₁, ← Spec.map_comp, e1, Spec.map_id]
  have k1π₂ : Spec.map (CommRingCat.ofHom twoDualKillSecond) ≫ π₂ =
      tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ := by
    rw [hπ₂, ← Spec.map_comp, e5, Spec.map_comp, htB, htZ]
  have k2π₁ : Spec.map (CommRingCat.ofHom twoDualKillFirst) ≫ π₁ =
      tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ := by
    rw [hπ₁, ← Spec.map_comp, e6, Spec.map_comp, htB, htZ]
  have k2π₂ : Spec.map (CommRingCat.ofHom twoDualKillFirst) ≫ π₂ = 𝟙 _ := by
    rw [hπ₂, ← Spec.map_comp, e2, Spec.map_id]
  have k3π₁ : Spec.map (CommRingCat.ofHom twoDualDiag) ≫ π₁ = 𝟙 _ := by
    rw [hπ₁, ← Spec.map_comp, e3, Spec.map_id]
  have k3π₂ : Spec.map (CommRingCat.ofHom twoDualDiag) ≫ π₂ = 𝟙 _ := by
    rw [hπ₂, ← Spec.map_comp, e4, Spec.map_id]
  have hk1 : Spec.map (CommRingCat.ofHom twoDualKillSecond) ≫ π₁ ≫ tangentBase ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ) := by
    rw [← Category.assoc, k1π₁, Category.id_comp]
  have hk2 : Spec.map (CommRingCat.ofHom twoDualKillFirst) ≫ π₁ ≫ tangentBase ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ) := by
    rw [← hπ, ← Category.assoc, k2π₂, Category.id_comp]
  have hk3 : Spec.map (CommRingCat.ofHom twoDualDiag) ≫ π₁ ≫ tangentBase ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ) := by
    rw [← Category.assoc, k3π₁, Category.id_comp]
  have hz : (tangentBase ℂ (RingHom.id ℂ) ≫ tangentZero ℂ) ≫ tangentBase ℂ (RingHom.id ℂ) =
      tangentBase ℂ (RingHom.id ℂ) := by
    rw [← k2π₁, Category.assoc]
    exact hk2
  have r1 : Spec.map (CommRingCat.ofHom twoDualKillSecond) ≫ M.1 = P.1 := by
    rw [hM, comp_mul_restrict X.L _ π₁ π₂ hπ P Q _ (𝟙 _) _ k1π₁ k1π₂ hk1 (Category.id_comp _) hz,
      schemeHomOverComp_id, comp_tangentZero_eq_one X Q hQ, X.L.mul_one]
  have r2 : Spec.map (CommRingCat.ofHom twoDualKillFirst) ≫ M.1 = Q.1 := by
    rw [hM, comp_mul_restrict X.L _ π₁ π₂ hπ P Q _ _ (𝟙 _) k2π₁ k2π₂ hk2 hz (Category.id_comp _),
      schemeHomOverComp_id, comp_tangentZero_eq_one X P hP, X.L.one_mul]
  have r3 : Spec.map (CommRingCat.ofHom twoDualDiag) ≫ M.1 =
      (X.L.mul (tangentBase ℂ (RingHom.id ℂ)) P Q).1 := by
    rw [hM, comp_mul_restrict X.L _ π₁ π₂ hπ P Q _ (𝟙 _) (𝟙 _) k3π₁ k3π₂ hk3 (Category.id_comp _)
      (Category.id_comp _), schemeHomOverComp_id, schemeHomOverComp_id]
  -- closed points
  have l1 := isLocalHom_of_fst_fst twoDualKillSecond (fun _ ↦ rfl)
  have l2 := isLocalHom_of_fst_fst twoDualKillFirst (fun r ↦ by simp [twoDualKillFirst])
  have l3 := isLocalHom_of_fst_fst twoDualDiag (fun r ↦ by simp [twoDualDiag])
  have c1 : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) =
      M.1 (IsLocalRing.closedPoint (DualNumber (DualNumber ℂ))) := by
    rw [← r1]
    change M.1 (Spec.map (CommRingCat.ofHom twoDualKillSecond) _) = _
    rw [Spec_closedPoint]
  have c2 : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) =
      M.1 (IsLocalRing.closedPoint (DualNumber (DualNumber ℂ))) := by
    rw [← r2]
    change M.1 (Spec.map (CommRingCat.ofHom twoDualKillFirst) _) = _
    rw [Spec_closedPoint]
  have c3 : (X.L.mul (tangentBase ℂ (RingHom.id ℂ)) P Q).1 (IsLocalRing.closedPoint (DualNumber ℂ)) =
      M.1 (IsLocalRing.closedPoint (DualNumber (DualNumber ℂ))) := by
    rw [← r3]
    change M.1 (Spec.map (CommRingCat.ofHom twoDualDiag) _) = _
    rw [Spec_closedPoint]
  funext U s
  rw [Pi.add_apply, Pi.add_apply]
  by_cases h : M.1 (IsLocalRing.closedPoint (DualNumber (DualNumber ℂ))) ∈ U
  · have h1 : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := by rw [c1]; exact h
    have h2 : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := by rw [c2]; exact h
    have h3 : (X.L.mul (tangentBase ℂ (RingHom.id ℂ)) P Q).1
        (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U := by rw [c3]; exact h
    rw [tangentDerivation_of_mem X _ h3, tangentDerivation_of_mem X P h1,
      tangentDerivation_of_mem X Q h2,
      appLE_top_SpecMap_comp (CommRingCat.ofHom twoDualDiag) M.1 _ r3.symm h h3,
      appLE_top_SpecMap_comp (CommRingCat.ofHom twoDualKillSecond) M.1 P.1 r1.symm h h1,
      appLE_top_SpecMap_comp (CommRingCat.ofHom twoDualKillFirst) M.1 Q.1 r2.symm h h2]
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom]
    exact snd_twoDualDiag _
  · have h1 : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U := by rw [c1]; exact h
    have h2 : Q.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U := by rw [c2]; exact h
    have h3 : (X.L.mul (tangentBase ℂ (RingHom.id ℂ)) P Q).1
        (IsLocalRing.closedPoint (DualNumber ℂ)) ∉ U := by rw [c3]; exact h
    rw [tangentDerivation_of_not_mem X _ h3, tangentDerivation_of_not_mem X P h1,
      tangentDerivation_of_not_mem X Q h2, add_zero]

/-- **First-order points at the origin are determined by `tangentDerivation`.** Two first-order
points at the origin with the same `ε`-parts pull back the sections over an affine open around the
origin by the same ring map, so they agree.
Source: Mathlib `AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec`,
`IsAffineOpen.fromSpec_top`; `fst_appLE_of_isTangentVector`. -/
theorem tangentDerivation_injective {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P Q : SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f)
    (hP : IsTangentVector X.L ℂ (RingHom.id ℂ) P) (hQ : IsTangentVector X.L ℂ (RingHom.id ℂ) Q)
    (h : WeilTangentDerivation.tangentDerivation X P = WeilTangentDerivation.tangentDerivation X Q) :
    P = Q := by
  have htop : WeilTangentDerivation.origin X ∈ Point.overOpen (⊤ : X.A.Opens) := trivial
  obtain ⟨W, hW, hxW, -⟩ := ComplexPointTangent.exists_affine_le (Over.mk X.f)
    (WeilTangentDerivation.origin X) htop
  have hPW := (origin_mem_iff X P hP W).1 hxW
  have hQW := (origin_mem_iff X Q hQ W).1 hxW
  have hΓ : P.1.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem P.1 hPW).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom =
      Q.1.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem Q.1 hQW).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom := by
    ext s
    · exact (fst_appLE_of_isTangentVector X P hP hPW s).trans
        (fst_appLE_of_isTangentVector X Q hQ hQW s).symm
    · have hs := congrFun (congrFun h W) s
      rw [tangentDerivation_of_mem X P hPW, tangentDerivation_of_mem X Q hQW] at hs
      exact hs
  have hφ := (cancel_mono _).1 hΓ
  apply Subtype.ext
  have hP' := IsAffineOpen.SpecMap_appLE_fromSpec P.1 hW (isAffineOpen_top _)
    (Scheme.preimage_eq_top_of_closedPoint_mem P.1 hPW).ge
  have hQ' := IsAffineOpen.SpecMap_appLE_fromSpec Q.1 hW (isAffineOpen_top _)
    (Scheme.preimage_eq_top_of_closedPoint_mem Q.1 hQW).ge
  rw [IsAffineOpen.fromSpec_top] at hP' hQ'
  rw [hφ] at hP'
  exact (cancel_epi _).1 (hP'.symm.trans hQ')

/-- Statement: the dual-number points at the origin of a complex polarised abelian scheme
are the analytic Lie algebra `ℂ^dim`, compatibly with the group law, scaling and the Lie action
of every endomorphism over the base. -/
theorem exists_tangentComparison_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    ∃ τ : (Fin (dim (Over.mk X.f).left) → ℂ) → SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f,
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector X.L ℂ (RingHom.id ℂ) P) ∧
      (∀ v w, τ (v + w) = X.L.mul (tangentBase ℂ (RingHom.id ℂ)) (τ v) (τ w)) ∧
      (∀ (c : ℂ) v, (τ (c • v)).1 = tangentScale ℂ c ≫ (τ v).1) ∧
      ∀ (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
        (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)),
        (letI := X.L.grpObjOverMk
          ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
              (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
            (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul) →
        ∀ v, τ (A v) = pushPt e he (τ v) := by
  obtain ⟨V, _, _, τF, hinj, hrange, hadd, hsmul⟩ :=
    CerednikDrinfeld.QM.exists_injective_range_iff_isTangentVector X.L ℂ (RingHom.id ℂ)
  obtain ⟨D, hDinj, -, hDrange, hDnat⟩ := exists_expDerivationFamily X
  let Δ := WeilTangentDerivation.tangentDerivation X
  have htan : ∀ x, IsTangentVector X.L ℂ (RingHom.id ℂ) (τF x) := fun x ↦ (hrange _).1 ⟨x, rfl⟩
  let Λ : V →ₗ[ℂ] (∀ U : X.A.Opens, Γ(X.A, U) → ℂ) :=
    { toFun := fun x ↦ Δ (τF x)
      map_add' := fun x y ↦ by
        rw [hadd]
        exact tangentDerivation_mul X _ _ (htan x) (htan y)
      map_smul' := fun c x ↦ tangentDerivation_scale X c _ _ (hsmul c x) }
  have hΛinj : Function.Injective Λ := fun x y h ↦
    hinj (tangentDerivation_injective X _ _ (htan x) (htan y) h)
  have hrng : LinearMap.range D = LinearMap.range Λ := by
    have : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    have : Smooth X.f := X.bundle.smooth
    have hinst : SmoothOfRelativeDimension (dim (Over.mk X.f).left) X.f :=
      SmoothOfRelativeDimension.of_isIntegral (X := X.A) (f := X.f)
    have hV : Module.finrank ℂ V = dim (Over.mk X.f).left :=
      CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
        X.L (dim (Over.mk X.f).left) ℂ (RingHom.id ℂ) V τF hinj hrange hadd hsmul
    have hle : LinearMap.range Λ ≤ LinearMap.range D := by
      rintro _ ⟨x, rfl⟩
      exact hDrange _ (isPointDerivationFamily_tangentDerivation X _ (htan x))
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [LinearMap.finrank_range_of_inj hΛinj, LinearMap.finrank_range_of_inj hDinj, hV,
      Module.finrank_fin_fun]
  let φ : (Fin (dim (Over.mk X.f).left) → ℂ) ≃ₗ[ℂ] V :=
    ((LinearEquiv.ofInjective D hDinj).trans (LinearEquiv.ofEq _ _ hrng)).trans
      (LinearEquiv.ofInjective Λ hΛinj).symm
  have hφ : ∀ v, Λ (φ v) = D v := fun v ↦ by
    have h := congrArg Subtype.val ((LinearEquiv.ofInjective Λ hΛinj).apply_symm_apply
      (LinearEquiv.ofEq _ _ hrng (LinearEquiv.ofInjective D hDinj v)))
    rw [LinearEquiv.ofInjective_apply, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.ofInjective_apply] at h
    exact h
  refine ⟨fun v ↦ τF (φ v), fun v w h ↦ φ.injective (hinj h), fun P ↦ ⟨?_, ?_⟩,
    fun v w ↦ ?_, fun c v ↦ ?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact htan _
  · intro hP
    obtain ⟨x, rfl⟩ := (hrange P).2 hP
    exact ⟨φ.symm x, congrArg τF (φ.apply_symm_apply x)⟩
  · change τF (φ (v + w)) = _
    rw [map_add]
    exact hadd _ _
  · change (τF (φ (c • v))).1 = _
    rw [map_smul]
    exact hsmul _ _
  · intro e he A hA v
    have h0 : Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
        (WeilTangentDerivation.origin X) = WeilTangentDerivation.origin X := by
      letI := X.L.grpObjOverMk
      have h := hA 0
      rw [map_zero, complexExponential_zero, toMul_zero, one_eq_origin] at h
      exact h
    refine tangentDerivation_injective X _ _ (htan _) (isTangentVector_pushPt X e he h0 _ (htan _)) ?_
    funext U s
    have h1 : WeilTangentDerivation.tangentDerivation X (τF (φ (A v))) = D (A v) := hφ (A v)
    have h2 : WeilTangentDerivation.tangentDerivation X (τF (φ v)) = D v := hφ v
    change WeilTangentDerivation.tangentDerivation X (τF (φ (A v))) U s =
      WeilTangentDerivation.tangentDerivation X (pushPt e he (τF (φ v))) U s
    rw [h1, hDnat e he A hA v U s, tangentDerivation_pushPt, h2]

/-- The Mumford bundle of a polarised abelian scheme is invertible: a tensor product of the
pullback of the invertible polarisation along the addition and of the pullbacks of its dual along
the two projections.
Source: FLT at 6e837e75, `Polarisation.mumfordBundle`, `Scheme.Modules.IsInvertible.tensor`,
`Scheme.Modules.IsInvertible.dual` (monoidal V2 forms; checked against source); Mumford,
*Abelian Varieties*, 2nd ed. (1974), §8 (citation not checked against the text). -/
theorem isInvertible_mumfordBundle {g d n : ℕ} {S : Type} [CommRing S]
    (X : PolarisedAbelianScheme g d n S) :
    (Polarisation.mumfordBundle X.f X.L X.pol).IsInvertible :=
  Scheme.Modules.IsInvertible.tensor_monoidalV2 (X.pol_isInvertible.pullback _)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2
      ((Scheme.Modules.IsInvertible.dual_monoidalV2 X.pol_isInvertible).1.pullback _)
      ((Scheme.Modules.IsInvertible.dual_monoidalV2 X.pol_isInvertible).1.pullback _))

/-- The pullback of the Mumford bundle along a morphism into `X ×_S X`, as a line with that very
module. Source: Stacks Project, Tag 01CR (pullbacks of invertible modules are invertible; citation
not checked against the text); NYLL port, `Scheme.Modules.IsInvertible.pullback` (checked against
source). -/
def mumfordPullbackLine {g d n : ℕ} {S : Type} [CommRing S] (X : PolarisedAbelianScheme g d n S)
    {Y : Scheme} (φ : Y ⟶ pullback X.f X.f) :
    Curves.Picard.LineBundles.Line Y where
  module := (Scheme.Modules.pullback φ).obj (Polarisation.mumfordBundle X.f X.L X.pol)
  trivial y := by
    obtain ⟨W, hy, ⟨e⟩⟩ := ((isInvertible_mumfordBundle X).pullback φ).exists_trivialization y
    exact ⟨W, hy, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- Statement: an algebraic isomorphism between the two Rosati lines of a pair of
endomorphisms of a complex polarised abelian scheme analytifies. -/
theorem rosatiLineComparison_of_iso_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a b : Over.mk X.f ⟶ Over.mk X.f) (h : Nonempty (rosatiSecondLine X a ≅ rosatiFirstLine X b)) :
    Nonempty (AnalyticLineComparison (Over.mk (pullback.fst X.f X.f ≫ X.f))
      (rosatiSecondLine X a) (rosatiFirstLine X b)) := by
  have : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  have : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  have : Smooth X.f := X.bundle.smooth
  have : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  have : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom := by
    change Smooth (pullback.fst X.f X.f ≫ X.f)
    infer_instance
  have : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  obtain ⟨e⟩ := h
  exact ⟨{ source := mumfordPullbackLine X _
           target := mumfordPullbackLine X _
           source_eq := rfl
           target_eq := rfl
           iso := (LefschetzOneOne.analytifyModules _).mapIso e }⟩

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs
