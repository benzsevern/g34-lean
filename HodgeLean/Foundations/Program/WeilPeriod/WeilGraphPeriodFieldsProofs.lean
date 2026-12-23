module

public import HodgeLean.Foundations.Program.PeriodCoordinatesProofs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPositivePlanePeriod

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

theorem weil_graph_period_analytic_of_blocks_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (V : Set E) (period : E → Fin (n ^ 2) → ℂ)
    (hV : IsOpen V)
    (head tail : E → Matrix (Fin n) (Fin n) ℂ)
    (hhead : ∀ i j, AnalyticOnNhd ℂ (fun t => head t i j) V)
    (htail : ∀ i j, AnalyticOnNhd ℂ (fun t => tail t i j) V)
    (hunit : ∀ t ∈ V, IsUnit (head t))
    (hcompare : ∀ t ∈ V, tail t = wtr_toMat n (period t) * head t) :
    AnalyticOnNhd ℂ period V := by
  apply AnalyticOnNhd.pi
  intro k
  let q : Fin n × Fin n := finProdFinEquiv.symm (Fin.cast (sq n) k)
  have hcoord : Fin.cast (sq n).symm (finProdFinEquiv q) = k := by
    simp only [q, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hinv := b64_analytic_inv_entry head V hhead hunit
  have hanalytic : AnalyticOnNhd ℂ
      (fun t => (tail t * (head t)⁻¹) q.1 q.2) V := by
    simp only [Matrix.mul_apply]
    apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact (htail q.1 j).mul (hinv j q.2)
  intro t ht
  apply (hanalytic t ht).congr
  filter_upwards [hV.mem_nhds ht] with u hu
  have hmatrix : tail u * (head u)⁻¹ = wtr_toMat n (period u) := by
    rw [hcompare u hu, mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit u hu)),
      mul_one]
  have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A q.1 q.2) hmatrix
  change (tail u * (head u)⁻¹) q.1 q.2 =
    period u (Fin.cast (sq n).symm (finProdFinEquiv (q.1, q.2))) at hentry
  rw [hcoord] at hentry
  exact hentry

theorem weil_graph_period_mapsTo_of_positive_aux
    {E : Type*} {n : ℕ}
    (V : Set E) (period : E → Fin (n ^ 2) → ℂ)
    (plane : V → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hpos : ∀ t, ∀ v ∈ plane t, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i))
    (hgraph : ∀ t, plane t = (Matrix.toLin' (wtr_toMat n (period t))).graph) :
    Set.MapsTo period V (wtr_Domain n : Set (Fin (n ^ 2) → ℂ)) := by
  intro t ht
  rw [wtr_domain_coe]
  let A := wtr_toMat n (period t)
  change (1 - Aᴴ * A).PosDef
  apply b60c_contraction_posDef A
  intro x hx
  let v : (Fin n → ℂ) × (Fin n → ℂ) := (x, A *ᵥ x)
  have hv : v ∈ plane ⟨t, ht⟩ := by
    rw [hgraph ⟨t, ht⟩, LinearMap.mem_graph_iff]
    rfl
  have hvne : v ≠ 0 := by
    intro heq
    exact hx (congrArg Prod.fst heq)
  exact hpos ⟨t, ht⟩ v hv hvne

#print axioms weil_graph_period_analytic_of_blocks_aux
#print axioms weil_graph_period_mapsTo_of_positive_aux

end HodgeLean.Foundations.Program
