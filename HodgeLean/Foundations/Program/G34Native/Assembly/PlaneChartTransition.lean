module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Affine charts of a Grassmannian: the chart transition (exploratory)

The affine chart of `n`-planes in `ℂⁿ × ℂⁿ` used by the G34 paper chart is
`Z ↦ graphOf Z = {(Z y, y)}` (graphs over the second block). A fixed linear automorphism `g` of
`ℂⁿ × ℂⁿ` with blocks `A, B, C, D` (`g (x, y) = (A x + B y, C x + D y)`) moves it to a second affine
chart: `g (graphOf Z)` is the graph of the Möbius transform `mobius g Z = (A Z + B)(C Z + D)⁻¹`
exactly when `C Z + D` is invertible (`map_graphOf_mobius`, `isUnit_of_map_graphOf`). So on the
overlap of the two charts the transition is `mobius g`, which is analytic (`analyticAt_mobius`) with
injective (so invertible) derivative (`fderiv_mobius_injective`): its inverse near `Z` is
`mobius g⁻¹` (`mobius_symm_mobius`).

These are two charts of one plane: on the overlap the transition is biholomorphic. Generic linear
algebra and analysis; nothing here is G34-specific. Source: Griffiths–Harris, *Principles of
Algebraic Geometry* (1978), Ch. 1 §5 (Grassmannians: affine charts by graphs, transition maps
holomorphic), citation not checked against the text. Assembly instrument: assumes the listed
premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The affine chart of the Grassmannian of `ι`-planes in `ℂ^ι × ℂ^ι`: the graph
`{(Z y, y)}` over the second block. -/
def graphOf (Z : Matrix ι ι ℂ) : Submodule ℂ ((ι → ℂ) × (ι → ℂ)) :=
  LinearMap.range ((Matrix.toLin' Z).prod LinearMap.id)

theorem mem_graphOf (Z : Matrix ι ι ℂ) (p : (ι → ℂ) × (ι → ℂ)) :
    p ∈ graphOf Z ↔ p.1 = Z *ᵥ p.2 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro h
    exact ⟨p.2, by ext <;> simp [h]⟩

/-- A graph determines its matrix. -/
theorem graphOf_injective {Z Y : Matrix ι ι ℂ} (h : graphOf Z = graphOf Y) : Z = Y := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  have hy : ((Z *ᵥ y, y) : (ι → ℂ) × (ι → ℂ)) ∈ graphOf Y := by
    rw [← h, mem_graphOf]
  rw [mem_graphOf] at hy
  simpa using hy

variable (g : ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)))

/-- The four blocks of `g`. -/
def blkA : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (LinearMap.fst ℂ _ _ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inl ℂ _ _)

/-- The four blocks of `g`. -/
def blkB : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (LinearMap.fst ℂ _ _ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inr ℂ _ _)

/-- The four blocks of `g`. -/
def blkC : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (LinearMap.snd ℂ _ _ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inl ℂ _ _)

/-- The four blocks of `g`. -/
def blkD : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (LinearMap.snd ℂ _ _ ∘ₗ g.toLinearMap ∘ₗ LinearMap.inr ℂ _ _)

/-- `g` in block form: `g (x, y) = (A x + B y, C x + D y)`. -/
theorem apply_blocks (x y : ι → ℂ) :
    g (x, y) = (blkA g *ᵥ x + blkB g *ᵥ y, blkC g *ᵥ x + blkD g *ᵥ y) := by
  have hxy : ((x, y) : (ι → ℂ) × (ι → ℂ)) = LinearMap.inl ℂ _ _ x + LinearMap.inr ℂ _ _ y := by
    simp
  rw [hxy, map_add]
  simp only [blkA, blkB, blkC, blkD, LinearMap.toMatrix'_mulVec,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.fst_apply,
    LinearMap.snd_apply]
  rfl

/-- The denominator `C Z + D`. -/
def denom (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ := blkC g * Z + blkD g

/-- The chart transition `Z ↦ (A Z + B)(C Z + D)⁻¹`. -/
def mobius (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ := (blkA g * Z + blkB g) * (denom g Z)⁻¹

set_option maxHeartbeats 400000 in
/-- **The transition on the overlap.** If `C Z + D` is invertible, `g` carries the graph of `Z` to
the graph of `mobius g Z`.
Source: `apply_blocks`, `Matrix.mul_nonsing_inv`. -/
theorem map_graphOf_mobius (Z : Matrix ι ι ℂ) (hZ : IsUnit (denom g Z)) :
    (graphOf Z).map g.toLinearMap = graphOf (mobius g Z) := by
  have hdet : IsUnit (denom g Z).det := (Matrix.isUnit_iff_isUnit_det _).1 hZ
  have hinv : denom g Z * (denom g Z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have himg (y : ι → ℂ) : g (Z *ᵥ y, y) =
      ((blkA g * Z + blkB g) *ᵥ y, denom g Z *ᵥ y) := by
    rw [apply_blocks]
    simp only [denom, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  ext p
  constructor
  · rintro ⟨q, ⟨y, rfl⟩, rfl⟩
    rw [mem_graphOf]
    change (g (Z *ᵥ y, y)).1 = mobius g Z *ᵥ (g (Z *ᵥ y, y)).2
    rw [himg, mobius, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  · intro hp
    rw [mem_graphOf] at hp
    refine ⟨(Z *ᵥ ((denom g Z)⁻¹ *ᵥ p.2), (denom g Z)⁻¹ *ᵥ p.2),
      ⟨(denom g Z)⁻¹ *ᵥ p.2, rfl⟩, ?_⟩
    change g (Z *ᵥ ((denom g Z)⁻¹ *ᵥ p.2), (denom g Z)⁻¹ *ᵥ p.2) = p
    rw [himg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    ext
    · rw [hp]
      rfl
    · rfl

set_option maxHeartbeats 400000 in
/-- **The overlap condition is forced.** If `g` carries the graph of `Z` to the graph of some `Y`
(the plane lies in both charts), then `C Z + D` is invertible and `Y = mobius g Z`.
Source: `map_graphOf_mobius`, `graphOf_injective`, `Matrix.mulVec_injective_iff_isUnit`. -/
theorem isUnit_of_map_graphOf (Z Y : Matrix ι ι ℂ)
    (h : (graphOf Z).map g.toLinearMap = graphOf Y) :
    IsUnit (denom g Z) ∧ Y = mobius g Z := by
  have hu : IsUnit (denom g Z) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have hker : ∀ y, denom g Z *ᵥ y = 0 → y = 0 := by
      intro y hy
      have hmem : g (Z *ᵥ y, y) ∈ graphOf Y := by
        rw [← h]
        exact ⟨(Z *ᵥ y, y), ⟨y, rfl⟩, rfl⟩
      have himg : g (Z *ᵥ y, y) = ((blkA g * Z + blkB g) *ᵥ y, denom g Z *ᵥ y) := by
        rw [apply_blocks]
        simp only [denom, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [himg, hy, mem_graphOf, Matrix.mulVec_zero] at hmem
      have h0 : g (Z *ᵥ y, y) = 0 := by
        rw [himg, hy]
        exact Prod.ext hmem rfl
      have h1 : ((Z *ᵥ y, y) : (ι → ℂ) × (ι → ℂ)) = 0 :=
        (LinearEquiv.map_eq_zero_iff g).1 h0
      exact (Prod.mk_eq_zero.1 h1).2
    intro a b hab
    have := hker (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
    exact sub_eq_zero.1 this
  refine ⟨hu, ?_⟩
  exact (graphOf_injective ((map_graphOf_mobius g Z hu).symm.trans h)).symm

/-- The inverse transition: on the overlap, `mobius g⁻¹` undoes `mobius g`.
Source: `map_graphOf_mobius`, `isUnit_of_map_graphOf` for `g.symm`. -/
theorem mobius_symm_mobius (Z : Matrix ι ι ℂ) (hZ : IsUnit (denom g Z)) :
    IsUnit (denom g.symm (mobius g Z)) ∧ mobius g.symm (mobius g Z) = Z := by
  have h : (graphOf (mobius g Z)).map g.symm.toLinearMap = graphOf Z := by
    rw [← map_graphOf_mobius g Z hZ, ← Submodule.map_comp]
    have : g.symm.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := by
      ext x <;> simp
    rw [this, Submodule.map_id]
  obtain ⟨hu, hY⟩ := isUnit_of_map_graphOf g.symm (mobius g Z) Z h
  exact ⟨hu, hY.symm⟩

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option maxHeartbeats 400000 in
/-- The transition is analytic on the overlap.
Source: `analyticAt_inverse`, `Matrix.nonsing_inv_eq_ringInverse`. -/
theorem analyticAt_mobius (Z : Matrix ι ι ℂ) (hZ : IsUnit (denom g Z)) :
    AnalyticAt ℂ (mobius g) Z := by
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  have h1 : AnalyticAt ℂ Ring.inverse (denom g Z) := by
    have := analyticAt_inverse (𝕜 := ℂ) hZ.unit
    rwa [IsUnit.unit_spec] at this
  have hden : AnalyticAt ℂ (denom g) Z := by
    unfold denom
    exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun W : Matrix ι ι ℂ ↦ Ring.inverse (denom g W)) Z :=
    h1.comp hden
  have h3 : AnalyticAt ℂ
      (fun W : Matrix ι ι ℂ ↦ (blkA g * W + blkB g) * Ring.inverse (denom g W)) Z :=
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const).mul h2
  have heq : (fun W : Matrix ι ι ℂ ↦ (blkA g * W + blkB g) * Ring.inverse (denom g W)) =
      mobius g := by
    funext W
    rw [mobius, Matrix.nonsing_inv_eq_ringInverse]
  rwa [heq] at h3

theorem isOpen_denom_isUnit : IsOpen {W : Matrix ι ι ℂ | IsUnit (denom g W)} := by
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  have hc : Continuous (denom g) := by
    unfold denom
    exact (continuous_const.mul continuous_id).add continuous_const
  exact Units.isOpen.preimage hc

set_option maxHeartbeats 400000 in
/-- **The transition is a local biholomorphism.** Its derivative is injective at every point of
the overlap (so invertible, the dimensions being equal): `mobius g⁻¹` is a left inverse near `Z`.
Source: `mobius_symm_mobius`, `analyticAt_mobius`, `HasFDerivAt.comp`, `HasFDerivAt.unique`. -/
theorem fderiv_mobius_injective (Z : Matrix ι ι ℂ) (hZ : IsUnit (denom g Z)) :
    Function.Injective (fderiv ℂ (mobius g) Z) := by
  obtain ⟨hY, -⟩ := mobius_symm_mobius g Z hZ
  have hF := (analyticAt_mobius g Z hZ).differentiableAt.hasFDerivAt
  have hG := (analyticAt_mobius g.symm _ hY).differentiableAt.hasFDerivAt
  have hev : ∀ᶠ W in 𝓝 Z, (mobius g.symm ∘ mobius g) W = id W := by
    filter_upwards [(isOpen_denom_isUnit g).mem_nhds hZ] with W hW
    exact (mobius_symm_mobius g W hW).2
  have hid : HasFDerivAt (mobius g.symm ∘ mobius g) (ContinuousLinearMap.id ℂ _) Z :=
    (hasFDerivAt_id Z).congr_of_eventuallyEq hev
  have heq := (hG.comp Z hF).unique hid
  have key : ∀ x, fderiv ℂ (mobius g.symm) (mobius g Z) (fderiv ℂ (mobius g) Z x) = x := by
    intro x
    have hx := congrArg (fun L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ ↦ L x) heq
    exact hx
  intro a b hab
  rw [← key a, ← key b, hab]

end HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition

#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition.map_graphOf_mobius
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition.isUnit_of_map_graphOf
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition.mobius_symm_mobius
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition.analyticAt_mobius
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransition.fderiv_mobius_injective
