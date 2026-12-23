module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentJointWitness

/-! # Paper-chart lemmas for the printed block logarithms (exploratory)

The declarations of `G34PlaneWitnessTop` that `PlaneAmendmentCompletionActual` and its importers
use, moved here unchanged (same names, same statements) from `PlaneAmendmentJointWitnessTop`, which
is no longer part of the tree.

* `untwistOf`, `mblock`, `printedUntwist_eq_untwistOf`: Top's printed untwist with the logarithm
  family as a parameter, and the note's `Mblock j`.
* `ofMatL`, `blockLog`, `untwistOf_blockLog`, `flattenGraph_mblock_blockLog`: flattening and the
  block logarithms `[[0, Q_j], [0, 0]]`.
* `limitMat`, `dLimit`, `hasFDerivAt_limitMat`, `dLimit_single`: the orbit `Y₀ + Σ ℓ_j Q_j` and
  its derivative.
* `modelChart`, `modelChart_tangentMap`: the chart `Hom(F₀, V/F₀) ≃ Period` at a paper plane.
* `paperGraph_map_one_sub_nilMap`, `ofMatCL`, `toMatCL`. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

namespace G34PlaneWitnessTop

open G34PlaneAmendmentJointWitness

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "BigMat" => Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ
local notation "SlitWindow" => retainedSmoothingW
local notation "SlitPatch" => (marked_smoothing_domain SlitWindow : Set Base)
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)

/-! ### The untwist and `Mblock` for a logarithm family -/

/-- The coordinate `ℓ_j = log t_j / 2πi` of Top's printed untwist. -/
def logCoord (t : Base) (j : Fin 17) : ℂ :=
  Complex.log (t j) / (2 * Real.pi * Complex.I)

/-- The body of `MarkedFullSlitMarking.printedUntwist ε c t` with the logarithm family
`g34b_Mlog hp_embed ε c` replaced by a parameter `M`: `chartL ∘ (1 − Σ ℓ_j M_j) ∘ chartL⁻¹`. -/
def untwistOf (M : Fin 17 → BigMat) (t : Base) : (Block × Block) →ₗ[ℂ] (Block × Block) :=
  (marked_root_limit_chart true).toLinearMap ∘ₗ
    (LinearMap.id - Matrix.toLin' (∑ j, (Complex.log (t j) / (2 * Real.pi * Complex.I)) • M j)) ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap

/-- The note's `Mblock j`: the upper-right block `fst ∘ chartL ∘ M_j ∘ chartL⁻¹ ∘ inr` of the
logarithm `M_j` (amendment note §2 notation). -/
def mblock (M : Fin 17 → BigMat) (j : Fin 17) : Block →L[ℂ] Block :=
  LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ Matrix.toLin' (M j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block)

/-- Top's printed untwist is `untwistOf` at the printed logarithms (definitional). -/
theorem printedUntwist_eq_untwistOf (t : Base) :
    MarkedFullSlitMarking.printedUntwist 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) t =
      untwistOf (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)) t :=
  rfl


/-! ### Flattening matrices -/

/-- The inverse of `wtr_toMat 4`, in the index order of `flattenGraph`. -/
def ofMatL : Mat ≃ₗ[ℂ] Period where
  toFun A := fun i ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    A ij.1 ij.2
  invFun z := wtr_toMat 4 z
  map_add' A B := by
    funext i
    rfl
  map_smul' c A := by
    funext i
    rfl
  left_inv A := by
    ext i j
    simp [wtr_toMat]
  right_inv z := by
    funext i
    simp [wtr_toMat]

theorem wtr_toMat_ofMatL (A : Mat) : wtr_toMat 4 (ofMatL A) = A :=
  ofMatL.symm_apply_apply A

theorem flattenGraph_toLin' (A : Mat) :
    flattenGraph (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) = ofMatL A := by
  funext i
  simp only [LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']
  rfl

/-! ### Block logarithms -/

/-- A block logarithm `[[0, Q], [0, 0]]` on `Fin 4 ⊕ Fin 4`. -/
def blockLog (Q : Fin 17 → Mat) (j : Fin 17) : BigMat :=
  Matrix.fromBlocks 0 (Q j) 0 0

theorem sum_smul_blockLog (Q : Fin 17 → Mat) (c : Fin 17 → ℂ) :
    ∑ j, c j • blockLog Q j = Matrix.fromBlocks 0 (∑ j, c j • Q j) 0 0 := by
  ext i k
  rcases i with i | i <;> rcases k with k | k <;>
    simp [blockLog, Matrix.sum_apply]

theorem chart_toLin'_fromBlocks (K : Mat) (v : Ambient) :
    marked_root_limit_chart true (Matrix.toLin' (Matrix.fromBlocks 0 K 0 0) v) =
      (K *ᵥ (v ∘ Sum.inr), 0) := by
  rw [G34TwoChartTop.marked_root_limit_chart_true, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> simp

theorem chart_symm_apply (a b : Block) :
    (marked_root_limit_chart true).symm (a, b) = Sum.elim a b := by
  rw [G34TwoChartTop.marked_root_limit_chart_true]
  rfl

/-- At a block logarithm family, the untwist is the shear `1 − nilMap (Σ ℓ_j Q_j)`. -/
theorem untwistOf_blockLog (Q : Fin 17 → Mat) (t : Base) :
    untwistOf (blockLog Q) t = 1 - nilMap (∑ j, logCoord t j • Q j) := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  have h1 := sum_smul_blockLog Q (fun j ↦ Complex.log (t j) / (2 * Real.pi * Complex.I))
  simp only [untwistOf, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, h1]
  rw [chart_toLin'_fromBlocks]
  have hsymm : (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm (a, b) =
      Sum.elim a b := rfl
  rw [hsymm]
  have hch : marked_root_limit_chart true (Sum.elim a b) = (a, b) := by
    rw [G34TwoChartTop.marked_root_limit_chart_true]
    rfl
  rw [hch]
  refine Prod.ext ?_ ?_
  · simp [nilMap, logCoord, Matrix.sum_mulVec, Matrix.smul_mulVec]
  · simp [nilMap]

theorem mblock_blockLog (Q : Fin 17 → Mat) (j : Fin 17) :
    mblock (blockLog Q) j = LinearMap.toContinuousLinearMap (Matrix.toLin' (Q j)) := by
  ext b i
  simp only [mblock, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.inr_apply, LinearMap.fst_apply]
  rw [chart_symm_apply, blockLog, chart_toLin'_fromBlocks]
  rfl

theorem flattenGraph_mblock_blockLog (Q : Fin 17 → Mat) (j : Fin 17) :
    flattenGraph (mblock (blockLog Q) j) = ofMatL (Q j) := by
  rw [mblock_blockLog]
  exact flattenGraph_toLin' (Q j)

/-! ### The model -/

/-- The nilpotent orbit in the paper chart: `Y₀ + Σ ℓ_j(t) Q_j`. -/
def limitMat (Y₀ : Mat) (Q : Fin 17 → Mat) (t : Base) : Mat :=
  Y₀ + ∑ j, logCoord t j • Q j

/-! ### The model chart of the tangent space at the limit plane -/

section Chart

variable (A : Mat)

/-- The limit plane in `Ambient` coordinates. -/
abbrev limitPlaneOf : Submodule ℂ Ambient :=
  (paperGraph (Matrix.toLin' A)).map (marked_root_limit_chart true).symm.toLinearMap

theorem mem_limitPlaneOf (v : Ambient) :
    v ∈ limitPlaneOf A ↔ v ∘ Sum.inl = A *ᵥ (v ∘ Sum.inr) := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    have h := (mem_paperGraph _ (a, b)).1 hab
    simp only [LinearEquiv.coe_coe, chart_symm_apply]
    exact h
  · intro h
    refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), (mem_paperGraph _ _).2 h, ?_⟩
    simp only [LinearEquiv.coe_coe, chart_symm_apply]
    funext k
    cases k <;> rfl

/-- The section `y ↦ (A y, y)` of the limit plane. -/
def planeSection : Block →ₗ[ℂ] limitPlaneOf A where
  toFun y := ⟨Sum.elim (A *ᵥ y) y, (mem_limitPlaneOf A _).2 (by funext i; rfl)⟩
  map_add' y y' := by
    apply Subtype.ext
    funext k
    cases k <;> simp [Matrix.mulVec_add]
  map_smul' c y := by
    apply Subtype.ext
    funext k
    cases k <;> simp [Matrix.mulVec_smul]

/-- The projection `v ↦ v₁ − A v₂`, which kills the limit plane. -/
def planeProj : Ambient →ₗ[ℂ] Block :=
  LinearMap.funLeft ℂ ℂ Sum.inl - (Matrix.toLin' A) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr

theorem planeProj_apply (v : Ambient) : planeProj A v = v ∘ Sum.inl - A *ᵥ (v ∘ Sum.inr) := rfl

theorem limitPlaneOf_le_ker : limitPlaneOf A ≤ LinearMap.ker (planeProj A) := by
  intro v hv
  rw [LinearMap.mem_ker, planeProj_apply, (mem_limitPlaneOf A v).1 hv, sub_self]

/-- `Hom(F₀, V/F₀) → Hom(Block₂, Block₁) → Period`. -/
def chartFwd : (limitPlaneOf A →ₗ[ℂ] Ambient ⧸ limitPlaneOf A) →ₗ[ℂ] Period where
  toFun φ := ofMatL (LinearMap.toMatrix'
    (((limitPlaneOf A).liftQ (planeProj A) (limitPlaneOf_le_ker A)) ∘ₗ φ ∘ₗ planeSection A))
  map_add' φ φ' := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c φ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply]

/-- `Period → Hom(Block₂, Block₁) → Hom(F₀, V/F₀)`. -/
def chartBwd : Period →ₗ[ℂ] (limitPlaneOf A →ₗ[ℂ] Ambient ⧸ limitPlaneOf A) :=
  { toFun := fun z ↦ (limitPlaneOf A).mkQ ∘ₗ
      ((marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inl ℂ Block Block) ∘ₗ
      Matrix.toLin' (wtr_toMat 4 z) ∘ₗ
      (LinearMap.funLeft ℂ ℂ Sum.inr ∘ₗ (limitPlaneOf A).subtype)
    map_add' := fun z z' ↦ by
      have hM : Matrix.toLin' (wtr_toMat 4 (z + z')) =
          Matrix.toLin' (wtr_toMat 4 z) + Matrix.toLin' (wtr_toMat 4 z') := by
        rw [← map_add]
        exact congrArg _ (ofMatL.symm.map_add z z')
      rw [hM]
      simp only [LinearMap.add_comp, LinearMap.comp_add]
    map_smul' := fun c z ↦ by
      have hM : Matrix.toLin' (wtr_toMat 4 (c • z)) = c • Matrix.toLin' (wtr_toMat 4 z) := by
        rw [← map_smul]
        exact congrArg _ (ofMatL.symm.map_smul c z)
      rw [hM]
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }

theorem chartFwd_apply (φ : limitPlaneOf A →ₗ[ℂ] Ambient ⧸ limitPlaneOf A) :
    chartFwd A φ = ofMatL (LinearMap.toMatrix'
      (((limitPlaneOf A).liftQ (planeProj A) (limitPlaneOf_le_ker A)) ∘ₗ φ ∘ₗ planeSection A)) :=
  rfl

/-- The model chart `Hom(F₀, V/F₀) ≃ Period` of the tangent space at the limit plane
(the paper chart's tangent identification, TeX l.509). -/
def modelChart : (limitPlaneOf A →ₗ[ℂ] Ambient ⧸ limitPlaneOf A) ≃ₗ[ℂ] Period :=
  LinearEquiv.ofLinear (chartFwd A) (chartBwd A)
    (by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, LinearMap.id_apply, chartFwd_apply]
      apply ofMatL.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      change _ = wtr_toMat 4 z
      rw [← LinearMap.toMatrix'_toLin' (wtr_toMat 4 z)]
      congr 1
      apply LinearMap.ext
      intro y
      simp only [chartBwd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply]
      rw [planeProj_apply]
      funext i
      simp [planeSection, LinearEquiv.coe_coe, chart_symm_apply, LinearMap.funLeft_apply]
      rfl)
    (by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, chartFwd_apply]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective (limitPlaneOf A) (φ v)
      have hv : planeSection A (v.1 ∘ Sum.inr) = v := by
        apply Subtype.ext
        funext k
        cases k with
        | inl i => exact (congrFun ((mem_limitPlaneOf A v.1).1 v.2) i).symm
        | inr i => rfl
      simp only [chartBwd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        Submodule.coe_subtype, ofMatL.symm_apply_apply, LinearEquiv.symm_apply_apply]
      change (limitPlaneOf A).mkQ _ = φ v
      rw [show (wtr_toMat 4 (ofMatL _)) = _ from wtr_toMat_ofMatL _, Matrix.toLin'_toMatrix']
      simp only [LinearMap.comp_apply]
      have hv' : (LinearMap.funLeft ℂ ℂ Sum.inr : Ambient →ₗ[ℂ] Block) v.1 =
          v.1 ∘ Sum.inr := rfl
      rw [hv', hv, ← hw]
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply]
      rw [Submodule.Quotient.eq, mem_limitPlaneOf, planeProj_apply]
      simp only [LinearEquiv.coe_coe, LinearMap.inl_apply, chart_symm_apply]
      have h1 : (Sum.elim (w ∘ Sum.inl - A *ᵥ (w ∘ Sum.inr)) 0 - w) ∘ Sum.inr =
          -(w ∘ Sum.inr) := by
        funext k
        simp
      have h2 : (Sum.elim (w ∘ Sum.inl - A *ᵥ (w ∘ Sum.inr)) 0 - w) ∘ Sum.inl =
          -(A *ᵥ (w ∘ Sum.inr)) := by
        funext k
        simp
      rw [h1, h2, Matrix.mulVec_neg])

theorem tangentMap_single (M : Fin 17 → BigMat) (F : Submodule ℂ Ambient) (j : Fin 17) :
    g34b_tangentMap M F (Pi.single j 1) = F.mkQ ∘ₗ Matrix.toLin' (M j) ∘ₗ F.subtype := by
  rw [g34b_tangentMap, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

/-- The model chart sends the tangent vector of `M_j = [[0, Q_j], [0, 0]]` at the limit plane to
the flattened `Q_j`. -/
theorem modelChart_tangentMap (Q : Fin 17 → Mat) (j : Fin 17) :
    modelChart A (g34b_tangentMap (blockLog Q) (limitPlaneOf A) (Pi.single j 1)) =
      ofMatL (Q j) := by
  change chartFwd A _ = _
  rw [chartFwd_apply, tangentMap_single]
  congr 1
  rw [← LinearMap.toMatrix'_toLin' (Q j)]
  congr 1
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Submodule.coe_subtype, planeProj_apply]
  funext i
  simp [planeSection, blockLog, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]

end Chart
theorem paperGraph_map_one_sub_nilMap (K : Mat) (T : Block →ₗ[ℂ] Block) :
    (paperGraph T).map (1 - nilMap K) = paperGraph (T - Matrix.toLin' K) :=
  paperGraph_map_shear T _ _ fun a b ↦ by
    simp [nilMap, Matrix.toLin'_apply]

/-! ### Analysis of the model period -/

section Analysis

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ofMatL` as a continuous linear map. -/
def ofMatCL : Mat →L[ℂ] Period := LinearMap.toContinuousLinearMap ofMatL.toLinearMap

/-- `wtr_toMat 4` as a continuous linear map. -/
def toMatCL : Period →L[ℂ] Mat := LinearMap.toContinuousLinearMap ofMatL.symm.toLinearMap

theorem ofMatCL_apply (A : Mat) : ofMatCL A = ofMatL A := rfl

/-- The `j`-th coordinate of the base as a continuous linear functional. -/
def projC (j : Fin 17) : Base →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 17 ↦ ℂ) j

@[simp] theorem projC_apply (j : Fin 17) (t : Base) : projC j t = t j := rfl

theorem hasFDerivAt_logCoord (u : Base) (j : Fin 17) (hu : 0 < (u j).re) :
    HasFDerivAt (fun t : Base ↦ logCoord t j)
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((u j)⁻¹ • projC j)) u := by
  have hslit : u j ∈ Complex.slitPlane := Or.inl hu
  have h := (((projC j).hasFDerivAt (x := u)).clog hslit).mul_const ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
  simp only [projC_apply] at h
  convert h using 1
  funext t
  simp [logCoord, div_eq_mul_inv]


/-- The derivative of the orbit `limitMat`. -/
def dLimit (Q : Fin 17 → Mat) (u : Base) : Base →L[ℂ] Mat :=
  ∑ j, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((u j)⁻¹ • projC j)).smulRight (Q j)

theorem dLimit_apply (Q : Fin 17 → Mat) (u v : Base) :
    dLimit Q u v = ∑ j, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((u j)⁻¹ * v j)) • Q j := by
  simp [dLimit, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, projC_apply]

theorem hasFDerivAt_limitMat (Y₀ : Mat) (Q : Fin 17 → Mat) (u : Base)
    (hu : ∀ j, 0 < (u j).re) : HasFDerivAt (limitMat Y₀ Q) (dLimit Q u) u := by
  have h := (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_logCoord u j (hu j)).smul_const (Q j)).const_add Y₀
  exact h

end Analysis

theorem ne_zero_of_re_pos (u : Base) (hpos : ∀ j, 0 < (u j).re) (j : Fin 17) : u j ≠ 0 := by
  intro h
  have := hpos j
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem dLimit_single (Q : Fin 17 → Mat) (u : Base) (hne : ∀ j, u j ≠ 0) (j : Fin 17) :
    dLimit Q u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) = Q j := by
  rw [dLimit_apply, Finset.sum_eq_single j]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hj := hne j
    have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((u j)⁻¹ * ((2 * Real.pi * Complex.I * u j) • (Pi.single j 1 : Base)) j) = 1 := by
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      field_simp
    rw [hc, one_smul]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

end G34PlaneWitnessTop

end HodgeLean.Foundations.Program.G34Native
