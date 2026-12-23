module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PositivePart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

/-! # The flat positive marking and `hperiod_compat_marking` (flat-marking unit FM-4)

* (a) `principalPath_class_eq_unitPath`: at a slit pin whose reference is the root plumbing
  reference `i` (`hz : D.reference = markedRootPlumbingReference`, which holds at the actual pin,
  `G34HperiodBasePoint.actual_reference_eq`), the projected class of any principal-lift path
  `principalPath (t / r)` is the class of the straight segment `unitPath`.
  `principalLift_reference`: the principal lift of the reference is the constant reference. It holds
  at `i` (`principalLift_cover_I`) and needs `hz`: the structure fields of the slit datum fix the
  reference only modulo `1` (see the falsifier `principalLift_cover_shift_ne` in the checks).
* (b) `flatComposite_injective`, `flatComposite_range`: the composite
  `referenceComparison principalPath b hb ∘ leftEmbed ∘ chart⁻¹ ∘ printedUntwist 1 SlitPowers u`
  is injective and its range is the `2ω + 1`-eigenspace of the quadratic action of the selected
  fibre at `chartPoint b hb`. Inputs: the flat rational action of the slit pin
  (`G34SlitComparisonPin.flat_quadratic_action`), `leftEmbed` onto `LeftEig`, the square-zero
  untwist matrix (`g34b_h1`), and the nilpotent simultaneous logarithm (the monodromies commute,
  `boundary_actual_monodromy_commute`).
* (c) `flatPositiveMark principalPath p`: the composite onto its range on `UnitPart`,
  `G34ActualPins.retainedPositiveMarking` elsewhere; `flat_hperiod_compat_marking_of_hscale`: the
  binder `hperiod_compat_marking` of `g34_actual_theoremA_of_premises` holds at it for every germ
  with `hscale`, and `flat_hperiod_compat_marking` is the case `germ := g34UnitGerm` at the actual
  slit pin. The binder equation is the definition on `UnitPart` up to the `unitPoint_eq` cast,
  moved by the generic lemma `flatMarkOn_indep` (no `rfl` across that cast).

The unit does not depend on the FM-0 chart ruling: it fixes `positiveMark`, and FM-0 is about the
consequent of `hperiod_compat_vhs`. No Top, TopSplit, PeriodMap or assembly signature is edited.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.G34FlatPositiveMark

open G34RetainedMarkNonchoice G34PositivePart
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ))
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
local notation "SlitPowers" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)

/-! ### Linear algebra -/

set_option maxHeartbeats 400000 in
/-- A bijective linear map intertwining two endomorphisms carries each eigenspace of the first
onto the eigenspace of the second for the same eigenvalue.
Source: definition of `Module.End.eigenspace` (kernel of `f - μ`). -/
theorem eigenspace_map_of_bijective {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (φ : V →ₗ[ℂ] W) (hφ : Function.Bijective φ)
    (f : Module.End ℂ V) (g : Module.End ℂ W) (h : ∀ x, φ (f x) = g (φ x)) (μ : ℂ) :
    (Module.End.eigenspace f μ).map φ = Module.End.eigenspace g μ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx
    rw [Module.End.mem_eigenspace_iff, ← h, hx, map_smul]
  · intro hy
    obtain ⟨x, rfl⟩ := hφ.2 y
    refine ⟨x, ?_, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hy
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    apply hφ.1
    rw [h, hy, map_smul]

set_option maxHeartbeats 400000 in
/-- The complexification of a rational linear equivalence is bijective.
Source: `LinearMap.baseChange_comp`, `LinearMap.baseChange_id`. -/
theorem baseChange_bijective {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (e : M ≃ₗ[ℚ] N) : Function.Bijective (e.toLinearMap.baseChange ℂ) := by
  have h1 : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ e.symm_apply_apply x
  have h2 : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ e.apply_symm_apply x
  refine Function.bijective_iff_has_inverse.mpr
    ⟨e.symm.toLinearMap.baseChange ℂ, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1, LinearMap.baseChange_id,
      LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h2, LinearMap.baseChange_id,
      LinearMap.id_apply]

set_option maxHeartbeats 400000 in
/-- Complexification preserves an intertwining relation.
Source: `LinearMap.baseChange_comp`. -/
theorem baseChange_intertwine {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (e : M →ₗ[ℚ] N) (f : Module.End ℚ M) (g : Module.End ℚ N)
    (h : ∀ x, e (f x) = g (e x)) (y : ℂ ⊗[ℚ] M) :
    e.baseChange ℂ (f.baseChange ℂ y) = g.baseChange ℂ (e.baseChange ℂ y) := by
  have hc : e ∘ₗ f = g ∘ₗ e := LinearMap.ext h
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

set_option maxHeartbeats 400000 in
/-- An endomorphism commuting with `T` commutes with the monodromy logarithm of `T` (a polynomial
in a power of `T`, or `0`).
Source: the definitions of `e1_monodromyLog` and `e1_logUnipotent`. -/
theorem commute_monodromyLog {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A T : Module.End K V} (h : Commute A T) : Commute A (e1_monodromyLog T) := by
  unfold e1_monodromyLog
  split_ifs with hm
  · apply Commute.smul_right
    unfold e1_logUnipotent
    apply Commute.sum_right
    intro k _
    exact (((h.pow_right _).sub_right (Commute.one_right A)).pow_right (k + 1)).smul_right _
  · exact Commute.zero_right A

set_option maxHeartbeats 400000 in
/-- The two complex embeddings of the eigenvalue agree: `ϑ = 2ω + 1` under `hp_embed`.
Source: `parabolic_embedding_omega`, `skelg34_omega` (as in `MarkedPhiNamedDefs`). -/
theorem root_eq_fibreRoot : hp_embed QuadraticAlgebra.omega = 2 * hp_embed g34b_ω + 1 := by
  have h1 : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  have h2 : 2 * hp_embed g34b_ω + 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [parabolic_embedding_omega, skelg34_omega]
    ring
  rw [h1, h2]

/-! ### The untwist in the left chart -/

set_option maxHeartbeats 400000 in
/-- Any complex combination of the printed logarithm matrices squares to zero.
Source: G34 v1.5, (H1) `N_j N_k = 0` (`g34b_h1`), and the definition of `g34b_Mlog`. -/
theorem untwistMatrix_sq (a : Fin 17 → ℂ) (ε : ℤ) (c : Fin 17 → ℕ) :
    (∑ j, a j • g34b_Mlog hp_embed ε c j) * (∑ j, a j • g34b_Mlog hp_embed ε c j) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : (g34b_N j).map hp_embed * (g34b_N k).map hp_embed = 0 := by
    rw [← Matrix.map_mul, g34b_h1 j k]
    exact Matrix.map_zero _ (map_zero _)
  simp only [g34b_Mlog, smul_mul_smul_comm, h0, smul_zero]

set_option maxHeartbeats 400000 in
/-- The printed untwist `1 - Σ (log t_j / 2πi) M_j` is bijective (its matrix squares to zero, so
`1 + Σ …` inverts it).
Source: `untwistMatrix_sq`; the definition of `marked_limit_untwist`. -/
theorem marked_limit_untwist_bijective (ε : ℤ) (c : Fin 17 → ℕ) (u : Base) :
    Function.Bijective (marked_limit_untwist hp_embed ε c u) := by
  let X : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) := Matrix.toLin'
    (∑ j, (Complex.log (u j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)
  have hsq : X * X = 0 := by
    change Matrix.toLin' _ ∘ₗ Matrix.toLin' _ = 0
    rw [← Matrix.toLin'_mul, untwistMatrix_sq, map_zero]
  have e : marked_limit_untwist hp_embed ε c u = 1 - X := rfl
  have hl : (1 + X) * (1 - X) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hsq, sub_zero, sub_add_cancel]
  have hr : (1 - X) * (1 + X) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_sub_cancel_right]
  rw [e]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨((1 + X : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ)) : (Fin 4 ⊕ Fin 4 → ℂ) → (Fin 4 ⊕ Fin 4 → ℂ)),
      fun x ↦ ?_, fun x ↦ ?_⟩
  · change ((1 + X) * (1 - X)) x = x
    rw [hl]
    rfl
  · change ((1 - X) * (1 + X)) x = x
    rw [hr]
    rfl

set_option maxHeartbeats 400000 in
/-- The untwist read back through the left chart, `chart⁻¹ ∘ printedUntwist 1 SlitPowers u`, is
bijective.
Source: `marked_limit_untwist_bijective`; the definition of `MarkedFullSlitMarking.printedUntwist`. -/
theorem chartUntwist_bijective (u : Base) :
    Function.Bijective ((marked_root_limit_chart true).symm.toLinearMap ∘ₗ
      MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) :=
  (marked_root_limit_chart true).symm.bijective.comp
    ((marked_root_limit_chart true).bijective.comp
      ((marked_limit_untwist_bijective 1 _ u).comp
        (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.bijective))

/-! ### The reference comparison -/

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

/-- The projected class of the principal-lift path, read in the base from the reference to `b`.
Source: the definition of `G34RetainedPeriodPin.referenceComparison`. -/
def principalClass (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (b : boundary_punctured 17) : Path.Homotopic.Quotient ref b :=
  Path.Homotopic.Quotient.mk (((principalPath b).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_principalLift b).symm)

example (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin) (b : boundary_punctured 17) :
    principalClass principalPath b = Path.Homotopic.Quotient.mk
      (((principalPath b).map (boundary_cover 17).continuous).cast
        rfl (boundary_cover_principalLift b).symm) :=
  rfl

variable (slitPin) in
/-- The simultaneous logarithm `Σ_j z_j log T_j` at the principal lift `z` of `b`, on the
complexified reference fibre.
Source: the definition of `G34RetainedPeriodPin.referenceComparison`. -/
def untwistLog (b : boundary_punctured 17) : Module.End ℂ ((L).cFiber ref) :=
  ∑ j, ((boundary_principalLift b j : ℂ)) •
    (e1_monodromyLog (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap).baseChange ℂ

example (b : boundary_punctured 17) :
    untwistLog slitPin b = ∑ j, ((boundary_principalLift b j : ℂ)) •
      (e1_monodromyLog (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap).baseChange ℂ :=
  rfl

variable (slitPin) in
/-- The untwisting exponential `expNil (-Σ_j z_j log T_j)` of `referenceComparison`.
Source: the definition of `G34RetainedPeriodPin.referenceComparison`. -/
def untwistExp (b : boundary_punctured 17) : Module.End ℂ ((L).cFiber ref) :=
  e1_expNil (-(untwistLog slitPin b))

example (b : boundary_punctured 17) : untwistExp slitPin b = e1_expNil (-(untwistLog slitPin b)) :=
  rfl

/-- `referenceComparison` is `compare(b) ∘ transport(principal class) ∘ untwistExp b`.
Source: the definition of `G34RetainedPeriodPin.referenceComparison`. -/
theorem referenceComparison_eq (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    G34RetainedPeriodPin.referenceComparison principalPath b hb =
      ((D).compare b hb).toLinearMap.baseChange ℂ ∘ₗ
        ((L).transport (principalClass principalPath b)).toLinearMap.baseChange ℂ ∘ₗ
          untwistExp slitPin b :=
  rfl

set_option maxHeartbeats 400000 in
/-- The monodromy logarithms of the slit variation commute.
Source: `boundary_actual_monodromy_commute`, `commute_monodromyLog`. -/
theorem monodromyLog_commute (i j : Fin 17) :
    Commute
      (e1_monodromyLog (boundary_monodromy (D).variation (fun _ ↦ (D).reference) i).toLinearMap)
      (e1_monodromyLog (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap) :=
  (commute_monodromyLog (commute_monodromyLog
    (boundary_actual_monodromy_commute (D).variation (fun _ ↦ (D).reference) i j)).symm).symm

set_option maxHeartbeats 400000 in
/-- The simultaneous logarithm is nilpotent.
Source: `e1_monodromyLog_isNilpotent`, `monodromyLog_commute`, `Commute.isNilpotent_sum`. -/
theorem untwistLog_nilpotent (b : boundary_punctured 17) : IsNilpotent (untwistLog slitPin b) := by
  apply Commute.isNilpotent_sum
  · intro k _
    exact ((e1_monodromyLog_isNilpotent _).map (Module.End.baseChangeHom ℚ ℂ _)).smul _
  · intro i j _ _
    exact ((((monodromyLog_commute (slitPin := slitPin) i j).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul_left _).smul_right _)

set_option maxHeartbeats 400000 in
/-- The untwisting exponential is bijective, with inverse `expNil (Σ_j z_j log T_j)`.
Source: `untwistLog_nilpotent`, `PeriodDomainGeometryGeo_expNil_neg_mul`,
`PeriodDomainGeometryGeo_expNil_mul_neg`. -/
theorem untwistExp_bijective (b : boundary_punctured 17) :
    Function.Bijective (untwistExp slitPin b) := by
  have hX : IsNilpotent (-(untwistLog slitPin b)) := (untwistLog_nilpotent b).neg
  refine Function.bijective_iff_has_inverse.mpr
    ⟨e1_expNil (-(-(untwistLog slitPin b))), fun x ↦ ?_, fun x ↦ ?_⟩
  · change (e1_expNil (-(-(untwistLog slitPin b))) * e1_expNil (-(untwistLog slitPin b))) x = x
    rw [PeriodDomainGeometryGeo_expNil_neg_mul hX]
    rfl
  · change (e1_expNil (-(untwistLog slitPin b)) * e1_expNil (-(-(untwistLog slitPin b)))) x = x
    rw [PeriodDomainGeometryGeo_expNil_mul_neg hX]
    rfl

set_option maxHeartbeats 400000 in
/-- The flat rational action of the slit pin at the reference commutes with every local
monodromy.
Source: `G34SlitComparisonPin.flat_quadratic_action` (flatness), `flatAction_ref`. -/
theorem referenceOperator_commute_monodromy (j : Fin 17) :
    Commute (G34ActualJointMark.referenceOperator slitPin)
      (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap := by
  obtain ⟨A, hflat, hcmp⟩ := slitPin.flat_quadratic_action
  have hA : A ref = G34ActualJointMark.referenceOperator slitPin :=
    LinearMap.ext (flatAction_ref A hcmp)
  rw [← hA]
  apply LinearMap.ext
  intro x
  exact (hflat (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)) x).symm

set_option maxHeartbeats 400000 in
/-- The untwisting exponential commutes with the complexified reference operator.
Source: `referenceOperator_commute_monodromy`, `commute_monodromyLog`, the definition of
`e1_expNil`. -/
theorem untwistExp_commute (b : boundary_punctured 17) (y : (L).cFiber ref) :
    untwistExp slitPin b ((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ y) =
      (G34ActualJointMark.referenceOperator slitPin).baseChange ℂ (untwistExp slitPin b y) := by
  have hN : Commute ((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ)
      (-(untwistLog slitPin b)) := by
    apply Commute.neg_right
    apply Commute.sum_right
    intro j _
    apply Commute.smul_right
    exact (commute_monodromyLog (referenceOperator_commute_monodromy j)).map
      (Module.End.baseChangeHom ℚ ℂ _)
  have hE : Commute ((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ)
      (untwistExp slitPin b) := by
    unfold untwistExp e1_expNil
    apply Commute.sum_right
    intro k _
    exact (hN.pow_right k).smul_right _
  exact (LinearMap.congr_fun hE.eq y).symm

set_option maxHeartbeats 400000 in
/-- `referenceComparison` is bijective.
Source: `referenceComparison_eq`, `baseChange_bijective`, `untwistExp_bijective`. -/
theorem referenceComparison_bijective (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    Function.Bijective (G34RetainedPeriodPin.referenceComparison principalPath b hb) := by
  rw [referenceComparison_eq]
  exact (baseChange_bijective _).comp ((baseChange_bijective _).comp (untwistExp_bijective b))

set_option maxHeartbeats 400000 in
/-- `referenceComparison` carries `LeftEig` onto the `2ω + 1`-eigenspace of the quadratic action
of the selected fibre at `chartPoint b hb`.
Source: `G34ActualJointMark.diagonal_operator_eq`, `untwistExp_commute`, the flatness and
comparison laws of `G34SlitComparisonPin.flat_quadratic_action`, `root_eq_fibreRoot`. -/
theorem referenceComparison_map_eigenspace
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (Module.End.eigenspace (marked_diagonal_operator D) (hp_embed QuadraticAlgebra.omega)).map
        (G34RetainedPeriodPin.referenceComparison principalPath b hb) =
      Module.End.eigenspace
        ((retainedPrymFibre (MarkedFullSlitMarking.chartPoint D b hb)).W.J.baseChange ℂ)
        fibreRoot := by
  obtain ⟨A, hflat, hcmp⟩ := slitPin.flat_quadratic_action
  have hA : A ref = G34ActualJointMark.referenceOperator slitPin :=
    LinearMap.ext (flatAction_ref A hcmp)
  have htr : ∀ x, (L).transport (principalClass principalPath b)
      (G34ActualJointMark.referenceOperator slitPin x) =
        A b ((L).transport (principalClass principalPath b) x) := by
    intro x
    rw [← hA]
    exact hflat _ x
  rw [G34ActualJointMark.diagonal_operator_eq, root_eq_fibreRoot]
  refine eigenspace_map_of_bijective _ (referenceComparison_bijective principalPath b hb) _ _
    (fun y ↦ ?_) _
  rw [referenceComparison_eq, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, untwistExp_commute, baseChange_intertwine _ _ ((A b)) htr]
  exact baseChange_intertwine _ _ _ (hcmp b hb) _

/-! ### FM-4 (b): the flat composite -/

/-- The composite of the binder `hperiod_compat_marking`:
`referenceComparison principalPath b hb ∘ leftEmbed ∘ chart⁻¹ ∘ printedUntwist 1 SlitPowers u`.
Source: `Assembly.Top`, binder `hperiod_compat_marking` of `g34_actual_theoremA_of_premises`. -/
def flatComposite (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (u : Base) :=
  G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
    p.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
      MarkedFullSlitMarking.printedUntwist 1 SlitPowers u

example (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (u : Base) :
    flatComposite principalPath p b hb u =
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
        p.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u :=
  rfl

set_option maxHeartbeats 400000 in
/-- The left embedding of an appendix pin is injective.
Source: the definition of `G34PhiAppendixCellPin.leftEmbed`. -/
theorem leftEmbed_injective (p : G34PhiAppendixCellPin slitPin curvePin) :
    Function.Injective p.leftEmbed :=
  Subtype.val_injective.comp p.leftMark.injective

set_option maxHeartbeats 400000 in
/-- The left embedding of an appendix pin has range `LeftEig`.
Source: the definition of `G34PhiAppendixCellPin.leftEmbed`. -/
theorem leftEmbed_range (p : G34PhiAppendixCellPin slitPin curvePin) :
    LinearMap.range p.leftEmbed =
      Module.End.eigenspace (marked_diagonal_operator D) (hp_embed QuadraticAlgebra.omega) := by
  unfold G34PhiAppendixCellPin.leftEmbed
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

set_option maxHeartbeats 400000 in
/-- FM-4 (b), injectivity: the flat composite is injective.
Source: `referenceComparison_bijective`, `leftEmbed_injective`, `chartUntwist_bijective`. -/
theorem flatComposite_injective (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (u : Base) :
    Function.Injective (flatComposite principalPath p b hb u) :=
  (referenceComparison_bijective principalPath b hb).1.comp
    ((leftEmbed_injective p).comp (chartUntwist_bijective u).1)

set_option maxHeartbeats 400000 in
/-- FM-4 (b), range: the flat composite has range the `2ω + 1`-eigenspace of the quadratic
action of the selected fibre at `chartPoint b hb`.
Source: `chartUntwist_bijective`, `leftEmbed_range`, `referenceComparison_map_eigenspace`. -/
theorem flatComposite_range (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (u : Base) :
    LinearMap.range (flatComposite principalPath p b hb u) =
      Module.End.eigenspace
        ((retainedPrymFibre (MarkedFullSlitMarking.chartPoint D b hb)).W.J.baseChange ℂ)
        fibreRoot := by
  unfold flatComposite
  exact (LinearMap.range_comp _ _).trans ((congrArg _ ((LinearMap.range_comp_of_range_eq_top
    p.leftEmbed (LinearMap.range_eq_top.mpr (chartUntwist_bijective u).2)).trans
      (leftEmbed_range p))).trans (referenceComparison_map_eigenspace principalPath b hb))

/-! ### FM-4 (c): the flat positive marking -/

/-- The flat composite at `u = chartPoint b hb`, onto its range.
Source: `flatComposite_injective`, `flatComposite_range`. -/
def flatMarkAt (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    ((Block × Block) ≃ₗ[ℂ] Module.End.eigenspace
      ((retainedPrymFibre (MarkedFullSlitMarking.chartPoint D b hb)).W.J.baseChange ℂ)
        fibreRoot) :=
  (LinearEquiv.ofInjective _ (flatComposite_injective principalPath p b hb
      (MarkedFullSlitMarking.chartPoint D b hb).val)).trans
    (LinearEquiv.ofEq _ _ (flatComposite_range principalPath p b hb _))

example (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    Function.Injective (flatMarkAt principalPath p b hb) :=
  (flatMarkAt principalPath p b hb).injective

/-- `flatMarkAt` moved along an equation `chartPoint b hb = t` of retained points.
Source: `Eq.rec`. -/
def flatMarkOn (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (t : Win) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (h : MarkedFullSlitMarking.chartPoint D b hb = t) :
    ((Block × Block) ≃ₗ[ℂ] Module.End.eigenspace ((retainedPrymFibre t).W.J.baseChange ℂ)
      fibreRoot) :=
  @Eq.rec Win (MarkedFullSlitMarking.chartPoint D b hb)
    (fun t _ ↦ (Block × Block) ≃ₗ[ℂ] Module.End.eigenspace ((retainedPrymFibre t).W.J.baseChange ℂ)
      fibreRoot)
    (flatMarkAt principalPath p b hb) t h

set_option maxHeartbeats 400000 in
/-- The slit chart point determines the rescaled point.
Source: `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem chartPoint_injective {b b' : boundary_punctured 17} (hb : ∀ j, 0 < (b.val j).re)
    (hb' : ∀ j, 0 < (b'.val j).re)
    (h : MarkedFullSlitMarking.chartPoint D b hb = MarkedFullSlitMarking.chartPoint D b' hb') :
    b = b' := by
  apply Subtype.ext
  funext j
  have hj : ((D).radius : ℂ) * b.val j = ((D).radius : ℂ) * b'.val j :=
    congrFun (congrArg Subtype.val h) j
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (D).radius_pos.ne') hj

set_option maxHeartbeats 400000 in
/-- `flatMarkOn` does not depend on the rescaled point used to reach `t` (generic cast lemma).
Source: `chartPoint_injective`. -/
theorem flatMarkOn_indep (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (t : Win) {b b' : boundary_punctured 17}
    (hb : ∀ j, 0 < (b.val j).re) (hb' : ∀ j, 0 < (b'.val j).re)
    (h : MarkedFullSlitMarking.chartPoint D b hb = t)
    (h' : MarkedFullSlitMarking.chartPoint D b' hb' = t) :
    flatMarkOn principalPath p t b hb h = flatMarkOn principalPath p t b' hb' h' := by
  obtain rfl : b = b' := chartPoint_injective hb hb' (h.trans h'.symm)
  rfl

example (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (t : Win) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (h h' : MarkedFullSlitMarking.chartPoint D b hb = t) :
    flatMarkOn principalPath p t b hb h = flatMarkOn principalPath p t b hb h' :=
  flatMarkOn_indep principalPath p t hb hb h h'

open scoped Classical in
/-- FM-4 (c): the flat positive marking: the flat composite onto its range on `UnitPart`
(read at `b = t / r`, moved by `unitPoint_eq`), `G34ActualPins.retainedPositiveMarking` elsewhere.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Lemma 8.3 and Proposition 8.5 (the marked
positive eigenspace read through the untwisted reference fibre; checked against source);
`flatMarkAt`, `unitPoint_eq`. -/
def flatPositiveMark (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) : G34RetainedPeriodPin.PositiveMarking :=
  fun t ↦ if hu : UnitPart slitPin t then
      flatMarkOn principalPath p t (unitBase hu) (unitBase_re_pos hu) (unitPoint_eq hu)
    else G34ActualPins.retainedPositiveMarking t

open scoped Classical in
example (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (t : Win) (hu : ¬ UnitPart slitPin t) :
    flatPositiveMark principalPath p t = G34ActualPins.retainedPositiveMarking t :=
  dite_eq_right hu

set_option maxHeartbeats 400000 in
/-- A slit chart point lies in the unit part.
Source: `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem unitPart_chartPoint (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    UnitPart slitPin (MarkedFullSlitMarking.chartPoint D b hb) := by
  have e : (fun j ↦ (MarkedFullSlitMarking.chartPoint D b hb).val j / ((D).radius : ℂ)) =
      b.val := by
    funext j
    have hr : ((D).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D).radius_pos.ne'
    change ((D).radius : ℂ) * b.val j / ((D).radius : ℂ) = b.val j
    field_simp
  unfold UnitPart
  rw [e]
  exact b.2

open scoped Classical in
set_option maxHeartbeats 400000 in
/-- At a slit chart point the flat positive marking is `flatMarkAt`.
Source: `flatPositiveMark`, `unitPart_chartPoint`, `flatMarkOn_indep`. -/
theorem flatPositiveMark_chartPoint (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    flatPositiveMark principalPath p (MarkedFullSlitMarking.chartPoint D b hb) =
      flatMarkAt principalPath p b hb := by
  have hU := unitPart_chartPoint (slitPin := slitPin) b hb
  unfold flatPositiveMark
  rw [dif_pos hU]
  exact flatMarkOn_indep principalPath p _ _ hb _ rfl

set_option maxHeartbeats 400000 in
/-- The inclusion of the flat positive marking at a slit chart point is the flat composite.
Source: `flatPositiveMark_chartPoint`, the definitions of `flatMarkAt` and
`G34RetainedPeriodPin.printedInclusion`. -/
theorem printedInclusion_flatPositiveMark
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    G34RetainedPeriodPin.printedInclusion (flatPositiveMark principalPath p)
        (MarkedFullSlitMarking.chartPoint D b hb) =
      flatComposite principalPath p b hb (MarkedFullSlitMarking.chartPoint D b hb).val := by
  unfold G34RetainedPeriodPin.printedInclusion
  rw [flatPositiveMark_chartPoint]
  rfl

set_option maxHeartbeats 400000 in
/-- FM-4 (c), the binder `hperiod_compat_marking` of `g34_actual_theoremA_of_premises` at
`positiveMark := flatPositiveMark principalPath p`, for every germ with `hscale` and every
principal-lift paths `principalPath`.
Source: `printedInclusion_flatPositiveMark` (the definition on `UnitPart` up to the
`unitPoint_eq` cast). -/
theorem flat_hperiod_compat_marking_of_hscale
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (p : G34PhiAppendixCellPin slitPin curvePin) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base),
      (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
    ∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          p.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion (flatPositiveMark principalPath p)
          (MarkedFullSlitMarking.chartPoint D b hb) := by
  intro u hu b hb
  have hval : u = (MarkedFullSlitMarking.chartPoint D b hb).val := by
    funext j
    have hr : ((D).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D).radius_pos.ne'
    change u j = ((D).radius : ℂ) * (u j / ((D).radius : ℂ))
    field_simp
  rw [printedInclusion_flatPositiveMark]
  exact congrArg (flatComposite principalPath p b hb) hval

set_option maxHeartbeats 400000 in
/-- FM-4 (c), the binder `hperiod_compat_marking` of `g34_actual_theoremA_of_premises` at the
actual slit pin with `germ := g34UnitGerm`, `hscale := g34_hscale_unitGerm` and
`positiveMark := flatPositiveMark principalPath p`.
Source: `flat_hperiod_compat_marking_of_hscale`, `g34_hscale_unitGerm`. -/
theorem flat_hperiod_compat_marking
    {curvePin : G34CurvePeriodMarkPin G34ActualPins.slitComparison}
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (p : G34PhiAppendixCellPin G34ActualPins.slitComparison curvePin) :
    ∀ u (hu : u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)),
      let b : boundary_punctured 17 := ⟨_, g34_hscale_unitGerm u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          p.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
        G34RetainedPeriodPin.printedInclusion (flatPositiveMark principalPath p)
          (MarkedFullSlitMarking.chartPoint
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data) b hb) :=
  flat_hperiod_compat_marking_of_hscale principalPath p g34UnitGerm g34_hscale_unitGerm

/-! ### FM-4 (a): the principal class is the class of `unitPath` -/

set_option maxHeartbeats 400000 in
/-- The principal lift of the point covered by the constant `i` is the constant `i`
(`log (e^{-2π}) = -2π`).
Source: Mathlib `Complex.log_exp`; the definitions of `Function.Periodic.qParam`,
`Function.Periodic.invQParam`. -/
theorem principalLift_cover_I :
    boundary_principalLift (boundary_cover 17 (fun _ ↦ UpperHalfPlane.I)) =
      fun _ ↦ UpperHalfPlane.I := by
  funext j
  apply UpperHalfPlane.ext
  change Function.Periodic.invQParam 1
      (Function.Periodic.qParam 1 ((UpperHalfPlane.I : ℍ) : ℂ)) = ((UpperHalfPlane.I : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_I]
  unfold Function.Periodic.invQParam Function.Periodic.qParam
  have hx : 2 * (Real.pi : ℂ) * Complex.I * Complex.I / ((1 : ℝ) : ℂ) =
      ((-(2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    rw [div_one, mul_assoc, Complex.I_mul_I]
    ring
  rw [hx, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]

set_option maxHeartbeats 400000 in
/-- At a slit pin whose reference is `i`, the principal lift of the
reference is the constant reference.
Source: `principalLift_cover_I`. -/
theorem principalLift_reference (hz : (D).reference = markedRootPlumbingReference) :
    boundary_principalLift ref = fun _ ↦ (D).reference := by
  show boundary_principalLift (boundary_cover 17 (fun _ ↦ (D).reference)) = fun _ ↦ (D).reference
  rw [hz]
  exact principalLift_cover_I

set_option maxHeartbeats 400000 in
/-- The principal lift of the segment `unitPath hu` (it stays in the positive region, where the
principal logarithm is continuous).
Source: Mathlib `Continuous.clog`; `unitPath_mem_posPart`. -/
def unitLift {t : Win} (hu : UnitPart slitPin t) : C(unitInterval, Fin 17 → ℍ) :=
  ⟨fun s ↦ boundary_principalLift (unitPath hu s), by
    refine continuous_pi fun j ↦ ?_
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    change Continuous fun s ↦ Function.Periodic.invQParam 1 ((unitPath hu s).val j)
    unfold Function.Periodic.invQParam
    refine continuous_const.mul (Continuous.clog ?_ fun s ↦ ?_)
    · exact (continuous_apply j).comp (continuous_subtype_val.comp (unitPath hu).continuous)
    · exact Or.inl (unitPath_mem_posPart hu s j)⟩

example {t : Win} (hu : UnitPart slitPin t) (s : unitInterval) :
    unitLift hu s = boundary_principalLift (unitPath hu s) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The lift `unitLift hu` as a path from the constant reference to the principal lift of
`t / r`, at a slit pin whose reference is `i`.
Source: `unitLift`, `principalLift_reference`. -/
def unitLiftPath (hz : (D).reference = markedRootPlumbingReference) {t : Win}
    (hu : UnitPart slitPin t) :
    Path (fun _ ↦ (D).reference) (boundary_principalLift (unitBase hu)) where
  toContinuousMap := unitLift hu
  source' := by
    show boundary_principalLift (unitPath hu 0) = _
    rw [(unitPath hu).source]
    exact principalLift_reference hz
  target' := by
    show boundary_principalLift (unitPath hu 1) = _
    rw [(unitPath hu).target]

example (hz : (D).reference = markedRootPlumbingReference) {t : Win} (hu : UnitPart slitPin t)
    (s : unitInterval) :
    unitLiftPath hz hu s = boundary_principalLift (unitPath hu s) :=
  rfl

/-- Casting the target of two paths with equal classes keeps the classes equal (generic cast
lemma).
Source: `Path.cast`. -/
theorem mk_cast_congr {X : Type*} [TopologicalSpace X] {x y y' : X} {γ γ' : Path x y}
    (h : y' = y) (hγ : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk γ') :
    Path.Homotopic.Quotient.mk (γ.cast rfl h) = Path.Homotopic.Quotient.mk (γ'.cast rfl h) := by
  subst h
  exact hγ

set_option maxHeartbeats 400000 in
/-- FM-4 (a): at a slit pin whose reference is `i` (as at the actual pin), the projected class of
every principal-lift path `principalPath (t / r)` is the class of the segment `unitPath hu`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Theorem `thm:transfer`, TeX l.369
(transport over a simply connected domain; checked against source); `boundary_cover_simplyConnected`
(the cover `ℍ¹⁷` is simply connected), `unitLiftPath`, `boundary_cover_principalLift`. -/
theorem principalPath_class_eq_unitPath (hz : (D).reference = markedRootPlumbingReference)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin) {t : Win}
    (hu : UnitPart slitPin t) :
    principalClass principalPath (unitBase hu) = Path.Homotopic.Quotient.mk (unitPath hu) := by
  let := boundary_cover_simplyConnected 17
  have h1 : ((unitLiftPath hz hu).map (boundary_cover 17).continuous).cast rfl
      (boundary_cover_principalLift (unitBase hu)).symm = unitPath hu := by
    apply Path.ext
    funext s
    exact boundary_cover_principalLift (unitPath hu s)
  unfold principalClass
  rw [← h1]
  exact mk_cast_congr _ (Quotient.sound
    ((SimplyConnectedSpace.paths_homotopic (principalPath (unitBase hu))
      (unitLiftPath hz hu)).map (boundary_cover 17)))

end HodgeLean.Foundations.Program.G34Native.G34FlatPositiveMark
