module

public import HodgeLean.Foundations.Program.G34Native.MarkedPeriodMarkingsProofs

/-! Implications from a polarized rational action marking to a normalized eigenspace
graph, and from the graph comparison at a specified period to its rational Hodge
marking. The comparison to the printed parabolic coordinates is a separate input. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The normalized model basis selects the eigenspace graph and determines the full
filtration at its graph coordinate.
Source: van Geemen, LNM 1594, §§5.7–5.11; `weil_chart_of_complex_marking`;
`weil_chart_negative_plane_graph`. -/
theorem weil_normalized_eigenspace_graph_marking
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (hP : wtr_PolarizedWeil (m + 1) P) :
    let g := (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap)
    let E := Module.End.eigenspace (P.W.J.baseChange ℂ) (Complex.I * (Real.sqrt 3 : ℂ))
    ∃ mark : ((Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) ≃ₗ[ℂ] E,
      (∀ v, (mark v : ℂ ⊗[ℚ] HQ P.X 1) = g
        ((∑ i, v.1 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inl i)) +
          ∑ i, v.2 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inr i))) ∧
      let L := (b60c_F P).comap (E.subtype ∘ₗ mark.toLinearMap)
      Module.finrank ℂ L = m + 1 ∧
      (∀ v ∈ L, v ≠ 0 → ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) ∧
      ∀ τ : wtr_Domain (m + 1), L = (Matrix.toLin' (wtr_toMat (m + 1) τ)).graph →
        (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map g = b60c_F P :=
  weil_normalized_eigenspace_graph_marking_aux m q hq P υ e₀ hJ hpol hP

set_option maxHeartbeats 400000 in
example
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (hP : wtr_PolarizedWeil (m + 1) P) :
    let g := (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap)
    let E := Module.End.eigenspace (P.W.J.baseChange ℂ) (Complex.I * (Real.sqrt 3 : ℂ))
    ∃ mark : ((Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ)) ≃ₗ[ℂ] E,
      (∀ v, (mark v : ℂ ⊗[ℚ] HQ P.X 1) = g
        ((∑ i, v.1 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inl i)) +
          ∑ i, v.2 i • weil_period_eigen (weil_period_normalization m q) (-1) (Sum.inr i))) ∧
      let L := (b60c_F P).comap (E.subtype ∘ₗ mark.toLinearMap)
      Module.finrank ℂ L = m + 1 ∧
      (∀ v ∈ L, v ≠ 0 → ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) ∧
      ∀ τ : wtr_Domain (m + 1), L = (Matrix.toLin' (wtr_toMat (m + 1) τ)).graph →
        (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map g = b60c_F P :=
  weil_normalized_eigenspace_graph_marking m q hq P υ e₀ hJ hpol hP

set_option maxHeartbeats 400000 in
/-- Transport the reference marking to the fibre over the specified graph coordinate.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2; `weil_period_fibreMarking_comparison`;
`weil_period_of_rational_marking`. -/
theorem weil_hodge_marking_at_graph_period
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (τ : wtr_Domain (m + 1))
    (hframe : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map
      (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap) = b60c_F P) :
    let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
    (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
    (b60c_F (weil_period_fibre m q hq τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
    exteriorPower.map 2 e.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol :=
  weil_hodge_marking_at_graph_period_aux m q hq P υ e₀ hJ hpol τ hframe

set_option maxHeartbeats 400000 in
example
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (τ : wtr_Domain (m + 1))
    (hframe : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map
      (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap) = b60c_F P) :
    let e := (weil_period_fibreMarking m q hq τ υ).trans e₀
    (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
    (b60c_F (weil_period_fibre m q hq τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
    exteriorPower.map 2 e.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol :=
  weil_hodge_marking_at_graph_period m q hq P υ e₀ hJ hpol τ hframe

end HodgeLean.Foundations.Program
