module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-! # Quantitative orthogonal projection perturbation -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- Orthogonal projection minimizes the residual against every vector of
the subspace, including the zero-dimensional case.
Source: Bourbaki, Topological Vector Spaces, ch. V, §1, Hilbert projections. -/
theorem boundary_projection_residual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Submodule ℂ E) (x y : E) (hy : y ∈ U) :
    ‖x - U.starProjection x‖ ≤ ‖x - y‖ := by
  have hPy : U.starProjection y = y := U.starProjection_eq_self_iff.mpr hy
  have heq : x - U.starProjection x =
      (x - y) - U.starProjection (x - y) := by
    rw [map_sub, hPy]
    abel
  rw [heq]
  have h := Uᗮ.norm_starProjection_apply_le (x - y)
  simpa only [Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.id_apply] using h

#print axioms boundary_projection_residual_le

/-- Bounds on the two subspace residuals bound the difference of their
orthogonal projections. No equality of dimensions is required.
Source: Kato, Perturbation Theory for Linear Operators, ch. I, §4,
gaps between subspaces and orthogonal projections. -/
theorem boundary_projection_gap_of_residuals
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U W : Submodule ℂ E)
    (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hU : ∀ x ∈ U, ‖x - W.starProjection x‖ ≤ δ * ‖x‖)
    (hW : ∀ x ∈ W, ‖x - U.starProjection x‖ ≤ ε * ‖x‖) :
    ‖U.starProjection - W.starProjection‖ ≤ δ + ε := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let P := U.starProjection
  let Q := W.starProjection
  let R : E →L[ℂ] E := (1 - Q) * P
  let S : E →L[ℂ] E := (1 - P) * Q
  have hR : ‖R‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hδ
    intro x
    change ‖P x - Q (P x)‖ ≤ δ * ‖x‖
    exact (hU (P x) (U.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) hδ)
  have hS : ‖S‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro x
    change ‖Q x - P (Q x)‖ ≤ ε * ‖x‖
    exact (hW (Q x) (W.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x) hε)
  have heq : P - Q = star R - S := by
    have hP : star P = P := (isSelfAdjoint_starProjection U).star_eq
    have hQ : star Q = Q := (isSelfAdjoint_starProjection W).star_eq
    simp only [R, S, star_mul, star_sub, star_one, hP, hQ]
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply, map_sub]
    abel
  change ‖P - Q‖ ≤ _
  rw [heq]
  exact (norm_sub_le _ _).trans (by simpa only [norm_star] using add_le_add hR hS)

#print axioms boundary_projection_gap_of_residuals

/-- An invertible linear perturbation changes a subspace projection by
at most the sum of the forward and inverse perturbations of the identity.
Source: Kato, Perturbation Theory for Linear Operators, ch. I, §4,
orthogonal projection estimates for subspace gaps. -/
theorem boundary_projection_gap_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Submodule ℂ E) (A : E ≃L[ℂ] E) :
    ‖U.starProjection - (U.map A.toLinearMap).starProjection‖ ≤
      ‖(A : E →L[ℂ] E) - 1‖ + ‖(A.symm : E →L[ℂ] E) - 1‖ := by
  let W := U.map A.toLinearMap
  apply boundary_projection_gap_of_residuals U W _ _ (norm_nonneg _) (norm_nonneg _)
  · intro x hx
    calc
      _ ≤ ‖x - A x‖ := boundary_projection_residual_le W x (A x) ⟨x, hx, rfl⟩
      _ = ‖((A : E →L[ℂ] E) - 1) x‖ := by
        change ‖x - A x‖ = ‖A x - x‖
        exact norm_sub_rev _ _
      _ ≤ ‖(A : E →L[ℂ] E) - 1‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
  · intro x hx
    have hmem : A.symm x ∈ U := by
      obtain ⟨y, hy, hxy⟩ := hx
      rw [← hxy]
      change A.symm (A y) ∈ U
      rw [A.symm_apply_apply]
      exact hy
    calc
      _ ≤ ‖x - A.symm x‖ := boundary_projection_residual_le U x (A.symm x) hmem
      _ = ‖((A.symm : E →L[ℂ] E) - 1) x‖ := by
        change ‖x - A.symm x‖ = ‖A.symm x - x‖
        exact norm_sub_rev _ _
      _ ≤ ‖(A.symm : E →L[ℂ] E) - 1‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _

#print axioms boundary_projection_gap_linearEquiv

/-- A fixed change of marking acts Lipschitz continuously on subspaces in
the orthogonal projection norm, with a dimension-independent bound in terms
of its forward and inverse operator norms.
Source: Kato, Perturbation Theory for Linear Operators, ch. I, §4;
Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_projection_gap_map_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U W : Submodule ℂ E) (T : E ≃L[ℂ] E) :
    ‖(U.map T.toLinearMap).starProjection - (W.map T.toLinearMap).starProjection‖ ≤
      2 * ‖(T : E →L[ℂ] E)‖ * ‖(T.symm : E →L[ℂ] E)‖ *
        ‖U.starProjection - W.starProjection‖ := by
  have hres (K L : Submodule ℂ E) (x : E) (hx : x ∈ K.map T.toLinearMap) :
      ‖x - (L.map T.toLinearMap).starProjection x‖ ≤
        (‖(T : E →L[ℂ] E)‖ * ‖(T.symm : E →L[ℂ] E)‖ *
          ‖K.starProjection - L.starProjection‖) * ‖x‖ := by
    have hy : T.symm x ∈ K := by
      obtain ⟨y, hy, hxy⟩ := hx
      rw [← hxy]
      change T.symm (T y) ∈ K
      rw [T.symm_apply_apply]
      exact hy
    have hPy : K.starProjection (T.symm x) = T.symm x :=
      K.starProjection_eq_self_iff.mpr hy
    have hnorm : ‖T.symm x - L.starProjection (T.symm x)‖ ≤
        ‖K.starProjection - L.starProjection‖ * ‖T.symm x‖ := by
      have h := (K.starProjection - L.starProjection).le_opNorm (T.symm x)
      simpa only [ContinuousLinearMap.sub_apply, hPy] using h
    calc
      _ ≤ ‖x - T (L.starProjection (T.symm x))‖ :=
        boundary_projection_residual_le (L.map T.toLinearMap) x _
          ⟨L.starProjection (T.symm x), L.starProjection_apply_mem _, rfl⟩
      _ = ‖T (T.symm x - L.starProjection (T.symm x))‖ := by
        rw [map_sub, T.apply_symm_apply]
      _ ≤ ‖(T : E →L[ℂ] E)‖ * ‖T.symm x - L.starProjection (T.symm x)‖ :=
        (T : E →L[ℂ] E).le_opNorm _
      _ ≤ ‖(T : E →L[ℂ] E)‖ * (‖K.starProjection - L.starProjection‖ * ‖T.symm x‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ ≤ ‖(T : E →L[ℂ] E)‖ * (‖K.starProjection - L.starProjection‖ *
          (‖(T.symm : E →L[ℂ] E)‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((T.symm : E →L[ℂ] E).le_opNorm x) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hgap := boundary_projection_gap_of_residuals (U.map T.toLinearMap) (W.map T.toLinearMap)
    _ _ (by positivity) (by positivity) (hres U W) (hres W U)
  rw [norm_sub_rev W.starProjection U.starProjection] at hgap
  calc
    _ ≤ _ := hgap
    _ = _ := by ring

#print axioms boundary_projection_gap_map_linearEquiv
end HodgeLean.Foundations.Program
