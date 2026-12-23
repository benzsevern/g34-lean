module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilGraphPeriodFieldsProofs

/-! Implication from analytic blocks of a marked frame to analyticity of its fixed graph period, and
implication from pointwise positivity to membership in the bounded domain. The geometric comparison
of frames and positivity for the printed family are not proved in this file. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- Given analytic head and tail blocks of a moving frame, read off the fixed graph period.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5; Lang, Algebra,
rev. 3rd ed., Ch. XIII, §4; `b64_analytic_inv_entry`. -/
theorem weil_graph_period_analytic_of_blocks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (V : Set E) (period : E → Fin (n ^ 2) → ℂ)
    (hV : IsOpen V)
    (head tail : E → Matrix (Fin n) (Fin n) ℂ)
    (hhead : ∀ i j, AnalyticOnNhd ℂ (fun t => head t i j) V)
    (htail : ∀ i j, AnalyticOnNhd ℂ (fun t => tail t i j) V)
    (hunit : ∀ t ∈ V, IsUnit (head t))
    (hcompare : ∀ t ∈ V, tail t = wtr_toMat n (period t) * head t) :
    AnalyticOnNhd ℂ period V :=
  weil_graph_period_analytic_of_blocks_aux V period hV head tail hhead htail hunit hcompare

example
    (V : Set (Fin 17 → ℂ)) (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hV : IsOpen V)
    (head tail : (Fin 17 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hhead : ∀ i j, AnalyticOnNhd ℂ (fun t => head t i j) V)
    (htail : ∀ i j, AnalyticOnNhd ℂ (fun t => tail t i j) V)
    (hunit : ∀ t ∈ V, IsUnit (head t))
    (hcompare : ∀ t ∈ V, tail t = wtr_toMat 4 (period t) * head t) :
    AnalyticOnNhd ℂ period V :=
  weil_graph_period_analytic_of_blocks V period hV head tail hhead htail hunit hcompare

/-- The fixed graph period belongs to the bounded domain when every plane is positive.
Source: van Geemen, LNM 1594, §§5.7–5.10; `b60c_contraction_posDef`; `wtr_domain_coe`. -/
theorem weil_graph_period_mapsTo_of_positive
    {E : Type*} {n : ℕ}
    (V : Set E) (period : E → Fin (n ^ 2) → ℂ)
    (plane : V → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hpos : ∀ t, ∀ v ∈ plane t, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i))
    (hgraph : ∀ t, plane t = (Matrix.toLin' (wtr_toMat n (period t))).graph) :
    Set.MapsTo period V (wtr_Domain n : Set (Fin (n ^ 2) → ℂ)) :=
  weil_graph_period_mapsTo_of_positive_aux V period plane hpos hgraph

example
    (V : Set (Fin 17 → ℂ)) (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (plane : V → Submodule ℂ ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hpos : ∀ t, ∀ v ∈ plane t, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i))
    (hgraph : ∀ t, plane t = (Matrix.toLin' (wtr_toMat 4 (period t))).graph) :
    Set.MapsTo period V (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) :=
  weil_graph_period_mapsTo_of_positive V period plane hpos hgraph

end HodgeLean.Foundations.Program
