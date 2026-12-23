module

public import HodgeLean.Foundations.Library.Mathlib.FredholmAnalytic
public import HodgeLean.Foundations.Program.CurveJacobianDefs
public import HodgeLean.Foundations.Program.HurwitzTransport

@[expose] public section

/-! # Plumbing coordinates: explicit maps for stages A′ and B
The root map of the annulus gluing, the sector coefficients on the moving disc and their
pullback to the fixed annulus, zero extension of bounded holomorphic functions, and chart
coefficients of tangent-bundle forms.
-/

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program

/-- The gluing map `Φ_ε(u) = u (1 − ε u⁻ⁿ)^{1/n}`, principal branch. On the annulus
`A_n = {r < |u|ⁿ < 2r}` with `|ε| < r` it is the moving root `w_t` in terms of the base root `u`.
Source: Ahlfors, *Complex Analysis*, 3rd ed., Ch. 3, §4 (principal branch of the power). -/
def rf3_rootMap (n : ℕ) (ε u : ℂ) : ℂ :=
  u * (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹)

example (n : ℕ) (u : ℂ) : rf3_rootMap n 0 u = u := by simp [rf3_rootMap]

/-- The sector exponent `s_j = (j + 1)/n − 1`, which lies in `(−1, 0]` for `j < n`. -/
def rf3_sectorExp (n : ℕ) (j : Fin n) : ℂ :=
  ((j : ℂ) + 1) / n - 1

example : rf3_sectorExp 2 1 = 0 := by norm_num [rf3_sectorExp]

/-- The `w`-coefficient `n Σ_{j<n} wʲ g_j(τ + wⁿ)` of the sector form `B_{t,x} g` on the moving
disc, with `τ = t_i` the moving branch value. Source: Forster, *Lectures on Riemann Surfaces*, §9.
-/
def rf3_sectorCoeff (n : ℕ) (g : Fin n → ℂ → ℂ) (τ w : ℂ) : ℂ :=
  n * ∑ j : Fin n, w ^ (j : ℕ) * g j (τ + w ^ n)

example (g : Fin 1 → ℂ → ℂ) (τ w : ℂ) : rf3_sectorCoeff 1 g τ w = g 0 (τ + w) := by
  simp [rf3_sectorCoeff]

/-- The explicit pulled-back coefficient `n Σ_{j<n} uʲ (1 − ε u⁻ⁿ)^{s_j} g_j(c + uⁿ)` on the
annulus, with `c = b_i` the base branch value: the argument of `g_j` is the fixed base coordinate.
-/
def rf3_sectorPull (n : ℕ) (g : Fin n → ℂ → ℂ) (c ε u : ℂ) : ℂ :=
  n * ∑ j : Fin n, u ^ (j : ℕ) * (1 - ε * u ^ (-(n : ℤ))) ^ rf3_sectorExp n j * g j (c + u ^ n)

example (g : Fin 1 → ℂ → ℂ) (c u : ℂ) : rf3_sectorPull 1 g c 0 u = g 0 (c + u) := by
  simp [rf3_sectorPull]

/-- Zero extension to `ℂ` of a bounded holomorphic function on `U`.
Source: `b63r_bddHol`; RelativeFrame §4.2. -/
def rf3_extendBdd {U : Set ℂ} (f : b63r_bddHol U) (z : ℂ) : ℂ :=
  open Classical in if h : z ∈ U then (f : U →ᵇ ℂ) ⟨z, h⟩ else 0

example {U : Set ℂ} (f : b63r_bddHol U) (z : U) : rf3_extendBdd f z = (f : U →ᵇ ℂ) z := by
  simp [rf3_extendBdd, z.2]

/-- The coefficient of a tangent-bundle function `θ` in a chart `e`, at a point `z` of the
chart target: `θ` evaluated on the image of `∂/∂z` under the inverse chart.
Source: Forster, *Lectures on Riemann Surfaces*, §9 (local representation `f dz`). -/
def rf3_chartCoeff {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) (e : OpenPartialHomeomorph C ℂ) (z : ℂ) : ℂ :=
  θ ⟨e.symm z, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z (1 : ℂ)⟩

example {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] (e : OpenPartialHomeomorph C ℂ)
    (z : ℂ) : rf3_chartCoeff (0 : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e z = 0 := rfl

end HodgeLean.Foundations.Program
