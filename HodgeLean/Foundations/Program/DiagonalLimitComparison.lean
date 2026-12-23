module

public import HodgeLean.Foundations.Program.DiagonalLimitComparisonProofs
public import HodgeLean.Papers.G34BoundaryDefs
import HodgeLean.Foundations.Program.LimitMixedHodgeTateVHS
import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

/-! # Diagonal limit comparisons in invariant coordinates

Implication from convergence of an untwisted one-variable period map, square-zero
unipotent monodromy, and weight-one limit disjointness in the full rational VHS
after complexification. An injective marking allows restriction to one complex
eigensummand. The geometric diagonal variation, its integral lattice and its
marked period and monodromy comparisons remain inputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- The limit filtration agrees with any plane reached by the untwisted period map.
Source: Schmid, Invent. Math. 22 (1973), §4; `e1_subspaceTendsto_unique`. -/
theorem e1_limitHodge_eq_of_tendsto (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (p : ℤ) (G : Submodule ℂ (V.L.cFiber (e1_cover z₀)))
    (hG : e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty G) :
    e1_limitHodge V z₀ p = G :=
  e1_limitHodge_eq_of_tendsto_aux V z₀ p G hG

/-- The monodromy logarithm of a square-zero perturbation of the identity is the perturbation.
Source: Bourbaki, Groupes et algèbres de Lie, Ch. II, §6, no. 1.
For the field-general identity, see `MonodromyLinearDefs.lean:48` and `:61`. -/
theorem e1_monodromyLog_eq_sub_one_of_sq_zero {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : Module.End K W) (hT : (T - 1) ^ 2 = 0) :
    e1_monodromyLog T = T - 1 :=
  e1_monodromyLog_eq_sub_one_of_sq_zero_aux T hT

example :
    let J : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    J ≠ 0 ∧ e1_monodromyLog (1 + J.toLin') = J.toLin' := by
  intro J
  have hJ : J * J = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hT : (1 + J.toLin' - 1) ^ 2 = 0 := by
    rw [add_sub_cancel_left, pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hJ, map_zero]
  refine ⟨?_, ?_⟩
  · intro h
    have hentry := congrFun (congrFun h 0) 1
    norm_num [J] at hentry
  · rw [e1_monodromyLog_eq_sub_one_of_sq_zero _ hT, add_sub_cancel_left]

example (z₀ : ℍ) : e1_limitHodge e1_constEllipticVHS z₀ 1 ≠ ⊥ := by
  let v := LimitMixedHodgeTate.vec Complex.I
  let G : Submodule ℂ (e1_constEllipticVHS.L.cFiber (e1_cover z₀)) := ℂ ∙ v
  have hN : e1_N e1_constEllipticVHS z₀ = 0 := by
    rw [show e1_N e1_constEllipticVHS z₀ = e1_monodromyLog (e1_T e1_constEllipticVHS z₀) from rfl,
      show e1_T e1_constEllipticVHS z₀ = 1 from rfl,
      e1_monodromyLog_eq_sub_one_of_sq_zero _ (by simp), sub_self]
  have hconst (z : ℍ) : e1_untwisted e1_constEllipticVHS z₀ z 1 = G := by
    rw [e1_untwisted, hN, e1_twist, LinearMap.baseChange_zero, smul_zero,
      PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id, Submodule.map_id, e1_periodMap]
    change (d2_filtration (d2_ellipticPeriod Complex.I) 1).map
      ((LinearMap.id : Module.End ℚ (Fin 2 → ℚ)).baseChange ℂ) = G
    rw [LinearMap.baseChange_id, Submodule.map_id]
    have hf := LimitMixedHodgeTate.filt_eq Complex.I_ne_zero
    rw [Complex.inv_I, neg_neg] at hf
    rw [← hf, LimitMixedHodgeTate.filt_one]
    rfl
  have ht : e1_SubspaceTendsto (fun z ↦ e1_untwisted e1_constEllipticVHS z₀ z 1)
      UpperHalfPlane.atImInfty G := by
    rw [show (fun z ↦ e1_untwisted e1_constEllipticVHS z₀ z 1) = (fun _ ↦ G) from funext hconst]
    exact e1bor_subspaceTendsto_const G UpperHalfPlane.atImInfty
  rw [e1_limitHodge_eq_of_tendsto _ z₀ 1 G ht]
  intro h
  have hv : v ∈ G := Submodule.subset_span (Set.mem_singleton v)
  have hv' : v ∈ (⊥ : Submodule ℂ (e1_constEllipticVHS.L.cFiber (e1_cover z₀))) := h ▸ hv
  change v = 0 at hv'
  exact LimitMixedHodgeTate.vec_ne_zero Complex.I hv'

/-- Weight-one limit disjointness restricts to an invariant subspace in injective coordinates.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16; `e1_limitHodge_inf_range_weightOne`. -/
theorem e1_limitHodge_comap_inf_range (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (i : W →ₗ[ℂ] V.L.cFiber (e1_cover z₀)) (hi : Function.Injective i)
    (M : Module.End ℂ W)
    (hM : (LinearMap.range M).map i ≤ LinearMap.range ((e1_N V z₀).baseChange ℂ)) :
    (e1_limitHodge V z₀ 1).comap i ⊓ LinearMap.range M = ⊥ :=
  e1_limitHodge_comap_inf_range_aux V z₀ hw h0 hΛ i hi M hM

example (z₀ : ℍ) :
    let i : ℂ →ₗ[ℂ] e1_constEllipticVHS.L.cFiber (e1_cover z₀) := 0
    let M : Module.End ℂ ℂ := 1
    ((LinearMap.range M).map i ≤
      LinearMap.range ((e1_N e1_constEllipticVHS z₀).baseChange ℂ)) ∧
      (e1_limitHodge e1_constEllipticVHS z₀ 1).comap i ⊓ LinearMap.range M ≠ ⊥ := by
  intro i M
  refine ⟨by simp [i], ?_⟩
  intro h
  have hmem : (1 : ℂ) ∈ (e1_limitHodge e1_constEllipticVHS z₀ 1).comap i ⊓
      LinearMap.range M :=
    ⟨by simp [i], ⟨1, rfl⟩⟩
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero hmem

/-- The diagonal comparisons yield the matrix equation for the G34
`hodgeTate` field in the chosen complex eigensummand. -/
example (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] V.L.cFiber (e1_cover z₀))
    (hi : Function.Injective i)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ))
    (G : Submodule ℂ (V.L.cFiber (e1_cover z₀)))
    (hG : e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z 1) UpperHalfPlane.atImInfty G)
    (hF : G.comap i = F₀)
    (hT : (e1_T V z₀ - 1) ^ 2 = 0)
    (hM : (LinearMap.range (Matrix.toLin' (∑ j, HodgeLean.Papers.g34b_Mlog ι ε c j))).map i ≤
      LinearMap.range ((e1_T V z₀ - 1).baseChange ℂ)) :
    F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, HodgeLean.Papers.g34b_Mlog ι ε c j)) = ⊥ := by
  have hN : e1_N V z₀ = e1_T V z₀ - 1 :=
    e1_monodromyLog_eq_sub_one_of_sq_zero (e1_T V z₀) hT
  rw [← hF, ← e1_limitHodge_eq_of_tendsto V z₀ 1 G hG]
  exact e1_limitHodge_comap_inf_range V z₀ hw h0 hΛ i hi _ (by simpa only [hN] using hM)

end HodgeLean.Foundations.Program
