module

public import HodgeLean.Foundations.Program.RelativeTorusThetaProofs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Local theta coordinates for polarized torus families

The implications from a polarized lattice family, its normalized periods, and its theta evaluation
vector supply the local coordinates of the relative torus. Global algebraization and cycle descent
are not proved in this file. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry.ComplexProjectiveSpace Manifold
open scoped BigOperators ContDiff LinearAlgebra.Projectivization TensorProduct

namespace HodgeLean.Foundations.Program

namespace RelativeTorusThetaProofs

/-- A summable majorant for the Taylor series of continuous linear exponents.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem analyticAt_tsum_exp_linear {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (exponent : ι → V →L[ℂ] ℂ) (p : V) (r : ℝ) (hr : 0 < r)
    (hmajor : Summable (fun n ↦
      ‖Complex.exp (exponent n p)‖ * Real.exp (r * ‖exponent n‖))) :
    AnalyticAt ℂ (fun q ↦ ∑' n, Complex.exp (exponent n q)) p :=
  analyticAt_tsum_exp_linear_aux exponent p r hr hmajor

/-- On a singleton index, the sum is one analytic exponential. -/
example (p : ℂ) : AnalyticAt ℂ (fun q : ℂ ↦ ∑' _ : Unit, Complex.exp q) p ∧
    (∑' _ : Unit, Complex.exp p) = Complex.exp p := by
  have heq : (fun q : ℂ ↦ ∑' _ : Unit, Complex.exp q) = Complex.exp := by
    funext q
    exact tsum_eq_single () (fun i hi ↦ (hi (Subsingleton.elim i ())).elim)
  exact ⟨heq.symm ▸ analyticAt_cexp, congrFun heq p⟩

/-- Gaussian summability of the majorant for the theta Taylor coefficients.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem levelThreeTheta_exponentialMajorant {g : ℕ} (d : Fin g → ℕ)
    (a : ∀ i, Fin (3 * d i))
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (hΩ : ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) :
    let exponent (n : Fin g → ℤ) :=
      levelThreeThetaExponent (fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ)))
    ∃ r : ℝ, 0 < r ∧ Summable (fun n ↦
      ‖Complex.exp (exponent n ((fun i j ↦ Ω i j), z))‖ * Real.exp (r * ‖exponent n‖)) :=
  levelThreeTheta_exponentialMajorant_aux d a Ω z hΩ

/-- At the zero period in genus one, the Taylor majorant dominates the constant one. -/
example (r : ℝ) (hr : 0 < r) :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let a : ∀ i, Fin (3 * d i) := fun _ ↦ 0
    let exponent (n : Fin 1 → ℤ) :=
      levelThreeThetaExponent (fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ)))
    ¬ Summable (fun n ↦ ‖Complex.exp (exponent n (0, 0))‖ *
      Real.exp (r * ‖exponent n‖)) := by
  dsimp only
  intro hs
  let e : ℤ → (Fin 1 → ℤ) := fun k _ ↦ k
  have he : Function.Injective e := fun _ _ h ↦ congrFun h 0
  have h := hs.comp_injective he
  have hone : Summable (fun _ : ℤ ↦ (1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) (fun k ↦ ?_) h
    rw [Function.comp_apply, show ((0, 0) : (Fin 1 → Fin 1 → ℂ) × (Fin 1 → ℂ)) = 0 from rfl,
      map_zero, Complex.exp_zero, norm_one, one_mul]
    exact Real.one_le_exp (mul_nonneg hr.le (norm_nonneg _))
  exact (Finite.of_summable_const zero_lt_one hone).false

/-- Scalar analyticity of the explicit theta series on the positive period domain.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem levelThreeTheta_analyticAt {g : ℕ} (d : Fin g → ℕ)
    (a : ∀ i, Fin (3 * d i))
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (hΩ : ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) :
    AnalyticAt ℂ
      (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) ↦ b2_levelThreeTheta d p.1 p.2 a)
      (Ω, z) :=
  levelThreeTheta_analyticAt_aux d a Ω z hΩ

private theorem levelThreeTheta_genusZero (d : Fin 0 → ℕ)
    (Ω : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (a : ∀ i, Fin (3 * d i)) : b2_levelThreeTheta d Ω z a = 1 := by
  rw [b2_levelThreeTheta, tsum_eq_single (0 : Fin 0 → ℤ)]
  · simp
  · intro n hn
    exact (hn (Subsingleton.elim n 0)).elim

/-- The genus-zero series is analytic and has value one at every period and point. -/
example (d : Fin 0 → ℕ) (a : ∀ i, Fin (3 * d i))
    (p : (Fin 0 → Fin 0 → ℂ) × (Fin 0 → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin 0 → Fin 0 → ℂ) × (Fin 0 → ℂ) ↦
      b2_levelThreeTheta d q.1 q.2 a) p ∧ b2_levelThreeTheta d p.1 p.2 a = 1 := by
  have heq : (fun q : (Fin 0 → Fin 0 → ℂ) × (Fin 0 → ℂ) ↦
      b2_levelThreeTheta d q.1 q.2 a) = fun _ ↦ 1 :=
    funext fun q ↦ levelThreeTheta_genusZero d q.1 q.2 a
  rw [heq]
  exact ⟨analyticAt_const, levelThreeTheta_genusZero d p.1 p.2 a⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

/-- Locally choose normalized periods with a transport-invariant marking.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2, Riemann relations. -/
theorem local_flat_normalized_periods
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (hg : ∀ b, Module.finrank ℤ (L.fiber b) = 2 * g)
    (b : B) :
    ∃ (U : TopologicalSpace.Opens B) (_ : b ∈ U)
      (P : b2_NormalizedThetaPeriods (E := E) L F Q g U),
      ∃ hU : IsSimplyConnected (U : Set B),
      (∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :=
  local_flat_normalized_periods_aux L F Q hT g hg b

example
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (hg : ∀ b, Module.finrank ℤ (L.fiber b) = 2 * g)
    (b : B) :
    ∃ (U : TopologicalSpace.Opens B), b ∈ U ∧
      Nonempty (b2_NormalizedThetaPeriods (E := E) L F Q g U) := by
  obtain ⟨U, hb, P, _, _⟩ := local_flat_normalized_periods L F Q hT g hg b
  exact ⟨U, hb, ⟨P⟩⟩

/-- The normalized period cover supplies local biholomorphic charts.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2, Riemann relations. -/
theorem normalized_period_cover_charts
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :
    letI := b2f_cs hT.holomorphic fr
    ∀ p : U × (Fin g → ℂ),
        ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
          p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
          ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω
            e.symm e.target :=
  normalized_period_cover_charts_aux L F Q hT g fr U P hU hFlat

example
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v)
    (p : U × (Fin g → ℂ)) :
    ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
      p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source := by
  obtain ⟨e, hp, he, _, _⟩ := normalized_period_cover_charts L F Q hT g fr U P hU hFlat p
  exact ⟨e, hp, he⟩

/-- The level-three theta evaluation vector is nonzero at every point.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3 and Theorem 4.5.1. -/
theorem level_three_theta_nonvanishing
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ p, θ p ≠ 0 :=
  level_three_theta_nonvanishing_aux P N idx θ hEval

example
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (b : U) :
    θ (b, 0) ≠ 0 :=
  level_three_theta_nonvanishing P N idx θ hEval (b, 0)

/-- Proportional level-three evaluations represent the same point of the torus fiber.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3 and Theorem 4.5.1. -/
theorem level_three_theta_separates_points
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) →
      b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z) :=
  level_three_theta_separates_points_aux P N idx θ hEval

example
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (b : U) (w : Fin g → ℂ) (c : ℂˣ) (hw : θ (b, w) = (c : ℂ) • θ (b, 0)) :
    b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, 0) :=
  level_three_theta_separates_points P N idx θ hEval b 0 w ⟨c, hw⟩

/-- The local ratios of level-three theta coordinates have injective derivative.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3 and Theorem 4.5.1. -/
theorem level_three_theta_separates_tangents
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) :=
  level_three_theta_separates_tangents_aux P N idx θ hEval

example
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (b : U) (i : Fin (N + 1)) (hi : θ (b, 0) i ≠ 0) :
    Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
      (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) 0) :=
  level_three_theta_separates_tangents P N idx θ hEval b 0 i hi

end RelativeTorusThetaProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

/-- Normalize the actual lattice quotient locally in the complex torus charts.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2, Riemann relations. -/
theorem b2_local_normalizedPeriods
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (hg : ∀ b, Module.finrank ℤ (L.fiber b) = 2 * g)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (b : B) :
    letI := b2f_cs hT.holomorphic fr
    ∃ (U : TopologicalSpace.Opens B) (_ : b ∈ U)
      (P : b2_NormalizedThetaPeriods (E := E) L F Q g U),
      ∃ hU : IsSimplyConnected (U : Set B),
      (∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) ∧
      ∀ p : U × (Fin g → ℂ),
        ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
          p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
          ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω
            e.symm e.target :=
  b2_local_normalizedPeriods_aux L F Q hT g hg fr b

/-- In genus one with degree two, every integral cross pairing is even. -/
example (m n m' n' : ℤ) : 2 * (m * n' - n * m') ≠ 1 := by
  omega

/-- Construct a jointly holomorphic vector of the prescribed level-three theta series.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem b2_levelThreeTheta_holomorphic
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) :
    ∃ (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
      (θ : U × (Fin g → ℂ) → CoordinateSpace N),
      (∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) ∧
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ :=
  b2_levelThreeTheta_holomorphic_aux P

/-- Every coordinate of the genus-zero vector evaluates to one. -/
example
    [IsManifold 𝓘(ℂ, E) ω B]
    {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q 0 U) (b : U) :
    ∃ (N : ℕ) (θ : U × (Fin 0 → ℂ) → CoordinateSpace N),
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin 0 → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ ∧
      (∀ p i, θ p i = 1) ∧ θ (b, 0) 0 = 1 := by
  obtain ⟨N, idx, θ, hEval, hHol⟩ := b2_levelThreeTheta_holomorphic P
  have hone (p) (i) : θ p i = 1 := (hEval p i).trans
    (RelativeTorusThetaProofs.levelThreeTheta_genusZero P.degree (P.omega p.1) p.2 (idx i))
  exact ⟨N, θ, hHol, hone, hone (b, 0) 0⟩

/-- The prescribed theta vector is nonzero and separates points and tangent vectors
on each torus fibre through its projective coordinates.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3 and Theorem 4.5.1. -/
theorem b2_levelThreeTheta_fibreGeometry
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    (∀ p, θ p ≠ 0) ∧
    (∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
      b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z)) ∧
    ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) :=
  b2_levelThreeTheta_fibreGeometry_aux P N idx θ hEval

example
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (p : U × (Fin g → ℂ)) : θ p ≠ 0 :=
  (b2_levelThreeTheta_fibreGeometry P N idx θ hEval).1 p

/-- The level-three theta vector is jointly holomorphic, has a common projective
transformation law on lattice translates, and separates points and tangent vectors.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3 and Theorem 4.5.1. -/
theorem b2_levelThreeTheta_family
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) :
    ∃ (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
      (θ : U × (Fin g → ℂ) → CoordinateSpace N),
      (∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) ∧
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ ∧
      (∀ p, θ p ≠ 0) ∧
      (∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
        b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z)) ∧
      ∀ b z i, θ (b, z) i ≠ 0 →
        Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
          (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) :=
  b2_levelThreeTheta_family_aux P

/-- The zero-residue level-three coordinate on the square elliptic lattice
is positive at the origin and vanishes at the specified translate. -/
example :
    0 < (b2_levelThreeTheta (g := 1) (fun _ ↦ 1) (fun _ _ ↦ Complex.I)
      0 (fun _ ↦ 0)).re ∧
    b2_levelThreeTheta (g := 1) (fun _ ↦ 1) (fun _ _ ↦ Complex.I)
      (fun _ ↦ Complex.I / 2 + 1 / 6) (fun _ ↦ 0) = 0 := by
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    ⟨fun n _ ↦ n, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ by
      funext i
      exact congrArg f (Subsingleton.elim 0 i)⟩
  let exponent (n : ℤ) (z : ℂ) :=
    3 * Real.pi * Complex.I * ((n : ℂ) * Complex.I * n + 2 * (n : ℂ) * z)
  have hseries (z : ℂ) :
      b2_levelThreeTheta (g := 1) (fun _ ↦ 1) (fun _ _ ↦ Complex.I)
        (fun _ ↦ z) (fun _ ↦ 0) = ∑' n : ℤ, Complex.exp (exponent n z) := by
    unfold b2_levelThreeTheta
    rw [← e.tsum_eq]
    apply congrArg tsum
    funext n
    change Complex.exp (3 * Real.pi * Complex.I * _) = Complex.exp (exponent n z)
    simp only [exponent, e, Equiv.coe_fn_mk, Fin.sum_univ_one, Fin.val_zero,
      Nat.cast_zero, zero_div, add_zero] <;> norm_num <;> ring
  constructor
  · rw [show (0 : Fin 1 → ℂ) = fun _ ↦ 0 from rfl, hseries]
    let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * (3 * (n : ℝ)^2))
    have hs : Summable f := by
      have hsq (n : ℕ) : (n : ℝ) ≤ (n : ℝ)^2 := by
        cases n with
        | zero => norm_num
        | succ n =>
          rw [Nat.cast_succ]
          nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      apply summable_int_iff_summable_nat_and_neg.mpr
      constructor
      · simpa only [f, Int.cast_natCast] using
          (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr Real.pi_pos)
            (f := fun n ↦ 3 * (n : ℝ)^2) (fun n ↦ by nlinarith [hsq n]))
      · simpa only [f, Int.cast_neg, Int.cast_natCast] using
          (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr Real.pi_pos)
            (f := fun n ↦ 3 * (-(n : ℝ))^2) (fun n ↦ by nlinarith [hsq n]))
    have hterm (n : ℤ) : Complex.exp (exponent n 0) = (f n : ℂ) := by
      rw [show (f n : ℂ) =
        Complex.exp ((-Real.pi * (3 * (n : ℝ)^2) : ℝ) : ℂ) from Complex.ofReal_exp _]
      apply congrArg Complex.exp
      dsimp only [exponent]
      push_cast
      linear_combination ((3 : ℂ) * Real.pi * (n : ℂ)^2) * Complex.I_sq
    simpa only [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re] using
      (hs.tsum_pos (fun n ↦ Real.exp_nonneg _) 0 (Real.exp_pos _))
  · rw [hseries]
    let z : ℂ := Complex.I / 2 + 1 / 6
    let f : ℤ → ℂ := fun n ↦ Complex.exp (exponent n z)
    change (∑' n, f n) = 0
    let pair := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
    have hpair (n : ℤ) : f (pair n) = -f n := by
      change Complex.exp (exponent (-n + -1) z) = -Complex.exp (exponent n z)
      rw [show exponent (-n + -1) z =
          exponent n z + Real.pi * Complex.I +
            ((-n - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by
        dsimp only [exponent, z]
        push_cast
        ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hsum := pair.tsum_eq f
    rw [show (fun n ↦ f (pair n)) = fun n ↦ -f n from funext hpair, tsum_neg] at hsum
    linear_combination -(1 / 2 : ℂ) * hsum

/-- At level two on the square elliptic lattice, the theta coordinates agree
at opposite lifts. The lifts at ±i/4 differ by a nonlattice half period,
and the zero-character coordinate at i/4 is nonzero. -/
example :
    (∀ (a : Fin 2) (z : ℂ),
      (∑' n : ℤ, let x := (n : ℂ) + (a.val : ℂ) / 2
                 Complex.exp (2 * Real.pi * Complex.I * (x * Complex.I * x + 2 * x * z))) =
      (∑' n : ℤ, let x := (n : ℂ) + (a.val : ℂ) / 2
                 Complex.exp (2 * Real.pi * Complex.I * (x * Complex.I * x + 2 * x * (-z))))) ∧
    (∀ m n : ℤ, Complex.I / 2 ≠ (m : ℂ) + Complex.I * (n : ℂ)) ∧
    (∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      ((n : ℂ) * Complex.I * (n : ℂ) + 2 * (n : ℂ) * (Complex.I / 4)))) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a z
    let f := fun n : ℤ ↦
      let x := (n : ℂ) + (a.val : ℂ) / 2
      Complex.exp (2 * Real.pi * Complex.I * (x * Complex.I * x + 2 * x * z))
    let e := (Equiv.neg ℤ).trans (Equiv.addRight (-(a.val : ℤ)))
    rw [← e.tsum_eq f]
    apply congrArg tsum
    funext n
    change f (-n + -(a.val : ℤ)) = _
    dsimp only [f]
    push_cast
    congr 1
    ring
  · intro m n h
    have hi := congrArg Complex.im h
    norm_num [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im] at hi
    have hn : (2 * n : ℤ) = 1 := by
      exact_mod_cast (show 2 * (n : ℝ) = 1 by linarith)
    omega
  · let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * (2 * (n : ℝ)^2 + (n : ℝ)))
    have hs : Summable f := by
      have hsq (n : ℕ) : (n : ℝ) ≤ (n : ℝ)^2 := by
        cases n with
        | zero => norm_num
        | succ n =>
          rw [Nat.cast_succ]
          nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      apply summable_int_iff_summable_nat_and_neg.mpr
      constructor
      · simpa only [f, Int.cast_natCast] using
          (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr Real.pi_pos)
            (f := fun n ↦ 2 * (n : ℝ)^2 + (n : ℝ)) (fun n ↦ by nlinarith [hsq n]))
      · simpa only [f, Int.cast_neg, Int.cast_natCast] using
          (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr Real.pi_pos)
            (f := fun n ↦ 2 * (-(n : ℝ))^2 + -(n : ℝ)) (fun n ↦ by nlinarith [hsq n]))
    have hterm (n : ℤ) :
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℂ) * Complex.I * (n : ℂ) + 2 * (n : ℂ) * (Complex.I / 4))) =
          (f n : ℂ) := by
      rw [show (f n : ℂ) =
        Complex.exp ((-Real.pi * (2 * (n : ℝ)^2 + (n : ℝ)) : ℝ) : ℂ) from
          Complex.ofReal_exp _]
      apply congrArg Complex.exp
      push_cast
      linear_combination ((2 : ℂ) * Real.pi * (n : ℂ)^2 +
        Real.pi * (n : ℂ)) * (Complex.I_sq)
    simp only [hterm, ← Complex.ofReal_tsum, ne_eq, Complex.ofReal_eq_zero]
    exact (hs.tsum_pos (fun n ↦ Real.exp_nonneg _) 0 (Real.exp_pos _)).ne'

/-- Descend the theta lines and normalize them by a nonzero coordinate in each chart.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.1 and Theorem 4.5.1. -/
theorem b2_theta_coordinateDescent
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {U : TopologicalSpace.Opens B}
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ))
    [ChartedSpace (E × (Fin g → ℂ)) (b2_totalSpace L F)]
    [IsManifold 𝓘(ℂ, E × (Fin g → ℂ)) ω (b2_totalSpace L F)]
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    (hLift : ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U coord) e.source ∧
        ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
        ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω e.symm e.target)
    (N : ℕ) (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hHol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ)
    (hNZ : ∀ p, θ p ≠ 0)
    (hLines : ∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
      b2_thetaCover L F U coord (b, w) = b2_thetaCover L F U coord (b, z))
    (hImm : ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z)) :
    ∃ j : ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩) →
        Projectivization ℂ (CoordinateSpace N),
      b2_ThetaLocalCoordinates (E := E) (g := g) L F hw U N j ∧
      ∀ p : U × (Fin g → ℂ),
        j ⟨b2_thetaCover L F U coord p, p.1.property⟩ = Projectivization.mk ℂ (θ p) (hNZ p) :=
  b2_theta_coordinateDescent_aux coord hw hLift N θ hHol hNZ hLines hImm

/-- A constant nonzero coordinate vector has a constant normalized lift.
Its vertical derivative in complex dimension one identifies zero and one. -/
example : ¬ Function.Injective
    (fderiv ℂ (fun _ : ℂ ↦
      (fun _ : Fin 1 ↦ (1 : ℂ) / 1) : ℂ → CoordinateSpace 0) 0) := by
  intro h
  have he : (0 : ℂ) = 1 := h (by rw [fderiv_const_apply]; simp)
  exact zero_ne_one he

end HodgeLean.Foundations.Program
