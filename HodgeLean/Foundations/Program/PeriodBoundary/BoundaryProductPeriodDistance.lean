module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section

/-!
# Product estimates for the existing Griffiths--Schmid distance

Coordinate Schwarz bounds telescope through the same finite product used
by the boundary variation. The native distance is allowed to be extended
real; the resulting bound is finite.
-/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct ENNReal

namespace HodgeLean.Foundations.Program

/-- Coordinate distance bounds with one common constant give a bound on
the entire product by the sum of its coordinate hyperbolic distances.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9, Schwarz estimates,
and the triangle inequality, applied successively to the coordinates. -/
theorem boundary_distance_coordinate_chain {m : ℕ} (hm : 0 < m)
    {X : Type*} (d : X → X → ℝ≥0∞)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (Φ : (Fin m → ℍ) → X) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ z i u v, d (Φ (Function.update z i u)) (Φ (Function.update z i v)) ≤
      ENNReal.ofReal (A * dist u v)) (z w : Fin m → ℍ) :
    d (Φ z) (Φ w) ≤ ENNReal.ofReal (A * ∑ i, dist (z i) (w i)) := by
  classical
  have hself : ∀ z, d (Φ z) (Φ z) ≤ 0 := by
    intro z
    simpa only [Function.update_eq_self, dist_self, mul_zero, ENNReal.ofReal_zero] using
      hc z ⟨0, hm⟩ (z ⟨0, hm⟩) (z ⟨0, hm⟩)
  have hp : ∀ S : Finset (Fin m), ∀ z w : Fin m → ℍ,
      (∀ i, i ∉ S → z i = w i) →
        d (Φ z) (Φ w) ≤ ENNReal.ofReal (A * ∑ i ∈ S, dist (z i) (w i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z w hzw
      have heq : z = w := funext fun i ↦ hzw i (by simp)
      subst w
      simpa only [Finset.sum_empty, mul_zero, ENNReal.ofReal_zero] using hself z
    | insert i S hi ih =>
      intro z w hzw
      let u := Function.update z i (w i)
      have hstep : d (Φ z) (Φ u) ≤ ENNReal.ofReal (A * dist (z i) (w i)) := by
        simpa only [Function.update_eq_self] using hc z i (z i) (w i)
      have hout : ∀ j, j ∉ S → u j = w j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          exact Function.update_self _ _ _
        · change Function.update z i (w i) j = w j
          rw [Function.update_of_ne hji]
          exact hzw j (by simp only [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
      have hrest := ih u w hout
      have hsum : (∑ j ∈ S, dist (u j) (w j)) = ∑ j ∈ S, dist (z j) (w j) := by
        apply Finset.sum_congr rfl
        intro j hj
        change dist (Function.update z i (w i) j) (w j) = dist (z j) (w j)
        rw [Function.update_of_ne (by intro h; subst j; exact hi hj)]
      rw [hsum] at hrest
      calc
        d (Φ z) (Φ w) ≤ d (Φ z) (Φ u) + d (Φ u) (Φ w) := htri _ _ _
        _ ≤ ENNReal.ofReal (A * dist (z i) (w i)) +
            ENNReal.ofReal (A * ∑ j ∈ S, dist (z j) (w j)) := add_le_add hstep hrest
        _ = ENNReal.ofReal (A * (dist (z i) (w i) + ∑ j ∈ S, dist (z j) (w j))) := by
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg hA dist_nonneg)
            (mul_nonneg hA (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))]
        _ = ENNReal.ofReal (A * ∑ j ∈ insert i S, dist (z j) (w j)) := by
          rw [Finset.sum_insert hi]
  exact hp Finset.univ z w (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

#print axioms boundary_distance_coordinate_chain

/-- The existing arbitrary-weight horizontal Schwarz theorem gives one
uniform distance constant on a product, with the holomorphic horizontal
coordinate slices stated explicitly on the upper half plane.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Schmid, Invent.
Math. 22 (1973), (3.17) and §4. -/
theorem boundary_product_period_distance
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {m : ℕ} (hm : 0 < m) (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Φ : (Fin m → ℍ) → d1b_Flag V,
      (∀ a i p, d1_IsHolomorphicFamilyOn ℂ
        (fun u : ℂ ↦ Φ (Function.update a i (UpperHalfPlane.ofComplex u)) p)
          {u : ℂ | 0 < u.im}) →
      (∀ a i, d1_IsHorizontalOn ℂ
        (fun u : ℂ ↦ Φ (Function.update a i (UpperHalfPlane.ofComplex u)))
          {u : ℂ | 0 < u.im}) →
      (∀ a, Φ a ∈ d1_PeriodDomain n Q f) →
      ∀ z w, d1b_dist n Q f (Φ z) (Φ w) ≤
        ENNReal.ofReal (A * ∑ i, dist (z i) (w i)) := by
  obtain ⟨A, hA, hd⟩ := d1b_dist_le_horizontal n Q f
  refine ⟨A, hA, ?_⟩
  intro Φ hhol hhor hD z w
  apply boundary_distance_coordinate_chain hm (d1b_dist n Q f)
    (d1b_dist_triangle n Q f) Φ A hA.le _ z w
  intro a i u v
  have hb := hd (fun u : ℂ ↦ Φ (Function.update a i (UpperHalfPlane.ofComplex u)))
    (fun p ↦ hhol a i p) (hhor a i) (fun _ _ ↦ hD _) u v
  simpa only [UpperHalfPlane.ofComplex_apply] using hb

#print axioms boundary_product_period_distance

end HodgeLean.Foundations.Program
