module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySliceHorizontality
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryReferenceHodgeMetric
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryWeilOperator
public import HodgeLean.Foundations.Program.PeriodDomainGeometry
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductPeriodDistance

@[expose] public section

/-!
# Comparison with the existing period-domain metric library

The canonical direct-sum Weil operator agrees with D1b's flag-projection
Weil operator on the actual lifted period map. This retains the original
rational reference fibre and opens the existing arbitrary-weight metric
estimates to the boundary construction.
-/

noncomputable section
open HodgeBlocks
open scoped UpperHalfPlane TensorProduct DirectSum Classical

namespace HodgeLean.Foundations.Program

/-- The direct-sum and native flag Weil operators agree for the actual
lifted filtration, on the entire rational reference complexification.
Source: Schmid, Invent. Math. 22 (1973), §2 following (2.10), p. 217,
and (8.3), p. 278; D1b's Hodge-projection construction. -/
theorem boundary_reference_weil_eq_d1b {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) :
    boundary_weilOperator (boundary_referenceHodgeStructure V z₀ z) =
      d1b_weil V.weight (boundary_lifted V z₀ z) := by
  let M := boundary_referenceHodgeStructure V z₀ z
  let G := boundary_lifted V z₀ z
  have hG := boundary_lifted_mem_periodDomain V z₀ z
  letI : DirectSum.Decomposition M.H := M.isInternal.chooseDecomposition
  apply DirectSum.decompose_lhom_ext M.H
  intro pq
  rcases pq with ⟨p, q⟩
  apply LinearMap.ext
  intro v
  change boundary_weilOperator M (v : ℂ ⊗[ℚ] V.L.fiber (boundary_cover n z₀)) =
    d1b_weil V.weight G (v : ℂ ⊗[ℚ] V.L.fiber (boundary_cover n z₀))
  by_cases hw : p + q = V.weight
  · have hq : q = V.weight - p := by omega
    have hm : (v : ℂ ⊗[ℚ] V.L.fiber (boundary_cover n z₀)) ∈
        d1_hodgePiece V.weight G (p, V.weight - p) := by
      rw [← hq]
      exact v.property
    rw [boundary_weilOperator_component,
      PeriodDomainGeometryGeo_weil_apply_of_mem V.weight (V.Q (boundary_cover n z₀))
        (d1_hodgeNumbers V (boundary_cover n z₀)) hG p hm]
    congr 2
    omega
  · have hv : (v : ℂ ⊗[ℚ] V.L.fiber (boundary_cover n z₀)) = 0 :=
      ((M.H (p, q)).eq_bot_iff.mp (M.supported (p, q) hw)) v v.property
    rw [hv, map_zero, map_zero]

#print axioms boundary_reference_weil_eq_d1b

/-- The squared norm used for the boundary is exactly the native Hodge squared norm of the actual
lifted filtration. Source: Schmid, Invent. Math. 22 (1973), (8.3), p. 278; the equivalent
Hodge-projection and direct-sum constructions. -/
theorem boundary_reference_hodgeNormSq_eq_d1b {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (x : V.L.cFiber (boundary_cover n z₀)) :
    boundary_referenceHodgeNormSq V z₀ z x =
      d1b_hodgeNormSq V.weight (V.Q (boundary_cover n z₀)) (boundary_lifted V z₀ z) x := by
  rw [boundary_referenceHodgeNormSq, boundary_hodgeNormSq_weil,
    boundary_reference_weil_eq_d1b]
  rfl

#print axioms boundary_reference_hodgeNormSq_eq_d1b

/-- The existing arbitrary-weight D1b metric controls the actual reference
Hodge squared norm on the product. Both holomorphy and horizontality
of the coordinate slices are derived from the VHS. No limit,
extension, or asymptotic bound is assumed.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Schmid, Invent.
Math. 22 (1973), (3.17) and the Hodge-norm comparison in the proof of (4.5). -/
theorem boundary_referenceHodgeNormSq_le_product_dist {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z w (x : V.L.cFiber (boundary_cover n z₀)),
      boundary_referenceHodgeNormSq V z₀ w x ≤
        Real.exp (B * ∑ i, dist (z i) (w i)) * boundary_referenceHodgeNormSq V z₀ z x := by
  obtain ⟨A, hA, hd⟩ := boundary_product_period_distance hn V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
  obtain ⟨C, hC, hc⟩ := d1b_hodgeNormSq_le_exp_dist V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro z w x
  have hdist := hd (fun a ↦ boundary_lifted V z₀ a)
    (boundary_lifted_slice_complex_holomorphic V z₀)
    (boundary_lifted_slice_complex_horizontal V z₀)
    (fun a ↦ boundary_lifted_mem_periodDomain V z₀ a) z w
  have hb := hc (boundary_lifted V z₀ z) (boundary_lifted V z₀ w)
    (boundary_lifted_mem_periodDomain V z₀ z) (boundary_lifted_mem_periodDomain V z₀ w)
    (A * ∑ i, dist (z i) (w i))
    (mul_nonneg hA.le (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)) hdist x
  rw [← boundary_reference_hodgeNormSq_eq_d1b V z₀ w x,
    ← boundary_reference_hodgeNormSq_eq_d1b V z₀ z x] at hb
  simpa only [mul_assoc] using hb

#print axioms boundary_referenceHodgeNormSq_le_product_dist

/-- Simultaneous real translations give a bound for the actual arbitrary-weight
squared Hodge
norm by a product of real powers. Each coordinate height is retained.
Source: Schmid, Invent. Math. 22 (1973), §4, Hodge-norm growth under
monodromy displacement; Beardon, The Geometry of Discrete Groups, §7.2. -/
theorem boundary_referenceHodgeNormSq_vadd_bound {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z (t : Fin n → ℝ) (x : V.L.cFiber (boundary_cover n z₀)),
      boundary_referenceHodgeNormSq V z₀ (fun i ↦ t i +ᵥ z i) x ≤
        (∏ i, (1 + |t i| / (z i).im) ^ (2 * B)) * boundary_referenceHodgeNormSq V z₀ z x := by
  obtain ⟨B, hB, hb⟩ := boundary_referenceHodgeNormSq_le_product_dist hn V z₀
  refine ⟨B, hB, ?_⟩
  intro z t x
  have hpow : ∀ i, Real.exp (B * dist (z i) (t i +ᵥ z i)) ≤
      (1 + |t i| / (z i).im) ^ (2 * B) := by
    intro i
    let a : ℝ := 1 + |t i| / (z i).im
    have ha : 0 ≤ a := add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (z i).im_pos.le)
    calc
      Real.exp (B * dist (z i) (t i +ᵥ z i)) =
          (Real.exp (dist (z i) (t i +ᵥ z i))) ^ B := by
        rw [mul_comm B (dist (z i) (t i +ᵥ z i)), Real.exp_mul]
      _ ≤ (a ^ 2) ^ B := Real.rpow_le_rpow (Real.exp_pos _).le
          (e1bor_exp_dist_vadd_le (z i) (t i)) hB.le
      _ = a ^ (2 * B) := by rw [Real.rpow_mul ha, Real.rpow_two]
  have hx : 0 ≤ boundary_referenceHodgeNormSq V z₀ z x :=
    boundary_hodgeNormSq_nonneg (boundary_referencePolarisation V z₀ z) x
  calc
    boundary_referenceHodgeNormSq V z₀ (fun i ↦ t i +ᵥ z i) x ≤
        Real.exp (B * ∑ i, dist (z i) (t i +ᵥ z i)) *
          boundary_referenceHodgeNormSq V z₀ z x := hb z _ x
    _ = (∏ i, Real.exp (B * dist (z i) (t i +ᵥ z i))) *
        boundary_referenceHodgeNormSq V z₀ z x := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ (∏ i, (1 + |t i| / (z i).im) ^ (2 * B)) *
        boundary_referenceHodgeNormSq V z₀ z x :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun i _ ↦ hpow i)) hx

#print axioms boundary_referenceHodgeNormSq_vadd_bound


/-- The actual lifted period map satisfies the product Schwarz distance
bound without additional slice hypotheses.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Schmid, (3.17). -/
theorem boundary_lifted_product_distance {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z w : Fin n → ℍ,
      d1b_dist V.weight (V.Q (boundary_cover n z₀))
        (d1_hodgeNumbers V (boundary_cover n z₀))
        (boundary_lifted V z₀ z) (boundary_lifted V z₀ w) ≤
          ENNReal.ofReal (A * ∑ i, dist (z i) (w i)) := by
  obtain ⟨A, hA, hd⟩ := boundary_product_period_distance hn V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
  exact ⟨A, hA, hd (fun z ↦ boundary_lifted V z₀ z)
    (boundary_lifted_slice_complex_holomorphic V z₀)
    (boundary_lifted_slice_complex_horizontal V z₀)
    (fun z ↦ boundary_lifted_mem_periodDomain V z₀ z)⟩

#print axioms boundary_lifted_product_distance
end HodgeLean.Foundations.Program
