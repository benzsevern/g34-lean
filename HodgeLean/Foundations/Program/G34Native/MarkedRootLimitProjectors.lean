module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsProofs

/-! Implications from the marked Prym action and the integral VHS comparisons
to its reference quadratic relation, projected ranks, fixed-head disjointness, and signed
coefficient transport at the reference. -/

@[expose] public section

noncomputable section
open HodgeBlocks HodgeLean.Papers
open scoped UpperHalfPlane TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)

/-- The reference Prym action has the split quadratic relation used by the graph consumer.
Source: `P.W.J_sq` for the marked Prym and `marked_slit_rational_operator_reference`. -/
theorem marked_root_reference_quadratic
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    let A := marked_diagonal_operator D
    let a := ι QuadraticAlgebra.omega
    ∀ x, A (A x - (-a) • x) = a • (A x - (-a) • x) :=
  marked_root_reference_quadratic_aux D ι

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    let A := marked_diagonal_operator D
    let a := ι QuadraticAlgebra.omega
    ∀ x, A (A x - (-a) • x) = a • (A x - (-a) • x) :=
  marked_root_reference_quadratic D ι

/-- The signed polynomial projections pick out the two rank-four limiting summands.
Source: Schmid, Invent. Math. 22 (1973), (4.12) and (8.34)–(8.35);
`boundary_common_extension_aux` and `weil_period_weil_dimensions`. -/
theorem marked_root_limit_projected_rank
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hloop : ∀ (γ : Path.Homotopic.Quotient
      (boundary_cover 17 (fun _ ↦ D.reference)) (boundary_cover 17 (fun _ ↦ D.reference))) x,
      D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
        marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos
          (D.variation.L.transport γ x))
    (hcompare : ∀ b (hb : ∀ j, 0 < (b.val j).re),
      ∃ γ : Path.Homotopic.Quotient (boundary_cover 17 (fun _ ↦ D.reference)) b,
        ∀ x, D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
          marked_slit_rational_operator D b hb (D.variation.L.transport γ x))
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    let L := e1_limitHodge (marked_diagonal_variation D) D.reference 1
    let A := marked_diagonal_operator D
    ∀ sign : Bool,
      let a := if sign then root else -root
      L.map (marked_root_limit_projector D a) = L ⊓ A.eigenspace a ∧
        Module.finrank ℂ (L.map (marked_root_limit_projector D a)) = 4 :=
  marked_root_limit_projected_rank_aux D hloop hcompare hunip

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hloop : ∀ (γ : Path.Homotopic.Quotient
      (boundary_cover 17 (fun _ ↦ D.reference)) (boundary_cover 17 (fun _ ↦ D.reference))) x,
      D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
        marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos
          (D.variation.L.transport γ x))
    (hcompare : ∀ b (hb : ∀ j, 0 < (b.val j).re),
      ∃ γ : Path.Homotopic.Quotient (boundary_cover 17 (fun _ ↦ D.reference)) b,
        ∀ x, D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
          marked_slit_rational_operator D b hb (D.variation.L.transport γ x))
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    let L := e1_limitHodge (marked_diagonal_variation D) D.reference 1
    let A := marked_diagonal_operator D
    ∀ sign : Bool,
      let a := if sign then root else -root
      L.map (marked_root_limit_projector D a) = L ⊓ A.eigenspace a ∧
        Module.finrank ℂ (L.map (marked_root_limit_projector D a)) = 4 :=
  marked_root_limit_projected_rank D hloop hcompare hunip

/-- Both prescribed vertical spaces are disjoint from the limiting plane.
Source: `e1bor_orbit_scalar` and the circle mean on the punctured disc;
`weil_chart_eigen_sum_hermitian` for the two model heads. -/
theorem marked_root_limit_prescribed_heads
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    ∀ sign : Bool, Disjoint (e1_limitHodge (marked_diagonal_variation D) D.reference 1)
      (marked_root_limit_vertical D sign) :=
  marked_root_limit_prescribed_heads_aux D hunip

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    ∀ sign : Bool, Disjoint (e1_limitHodge (marked_diagonal_variation D) D.reference 1)
      (marked_root_limit_vertical D sign) :=
  marked_root_limit_prescribed_heads D hunip

namespace MarkedRootLimitProjectorsProofs

/-- Identify the signed marked coordinates in the printed Prym reference.
Source: `marked_diagonal_reference_eigenmarkings` and the definitions of the two chosen marks. -/
theorem referenceCoefficientTransport
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking W s υ
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let c := (D.compare b D.reference_pos).toLinearMap
    let e := (h.choose t).toLinearMap
    let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
    c.baseChange ℂ v = e.baseChange ℂ (m x) :=
  referenceCoefficientTransport_aux D sign u

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking W s υ
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let c := (D.compare b D.reference_pos).toLinearMap
    let e := (h.choose t).toLinearMap
    let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
    c.baseChange ℂ v = e.baseChange ℂ (m x) :=
  referenceCoefficientTransport D sign u

/-- Transport the Hermitian value using the supplied coefficient comparison.
Source: `referenceVhsHermitian` and `referenceModelHermitian`. -/
theorem referencePairing_ofCoefficients
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ)
    (hcoeff :
      let b := boundary_cover 17 (fun _ ↦ D.reference)
      let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
        else (marked_root_limit_right_mark D u).val
      let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
        (if sign then -1 else 1) i
      let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
      let h := marked_slit_common_rational_marking W s υ
      let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
      let c := (D.compare b D.reference_pos).toLinearMap
      let e := (h.choose t).toLinearMap
      let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
      c.baseChange ℂ v = e.baseChange ℂ (m x)) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
  referencePairing_ofCoefficients_aux D sign u hcoeff

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ)
    (hcoeff :
      let b := boundary_cover 17 (fun _ ↦ D.reference)
      let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
        else (marked_root_limit_right_mark D u).val
      let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
        (if sign then -1 else 1) i
      let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
      let h := marked_slit_common_rational_marking W s υ
      let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
      let c := (D.compare b D.reference_pos).toLinearMap
      let e := (h.choose t).toLinearMap
      let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
      c.baseChange ℂ v = e.baseChange ℂ (m x)) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
  referencePairing_ofCoefficients D sign u hcoeff

end MarkedRootLimitProjectorsProofs

end HodgeLean.Foundations.Program.G34Native
