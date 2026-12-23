module

public import HodgeLean.Foundations.Program.HurwitzTransportDefs

@[expose] public section

/-! # Tent moves of the plane and the sphere

General finite radial tent data: centres `b : Fin n → ℂ`, targets `t : Fin n → ℂ` and one radius `r`.
These generalise the B6 data `b6t_plane b t` (`HurwitzTransportDefs.lean:38`), where `n = 10` and the
radius is `b6t_radius b`, and cover the G34 rounds `b65x_round` (`BraidBridgesThreeIsotopy.lean:164`).
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families

/-- Admissible tent data: a positive radius and pairwise disjoint closed discs about the centres.
Source: the disc conditions of `b6t_discs` (`HurwitzTransport.lean:21`), without the normalized marks. -/
def tentAdmissible {n : ℕ} (b : Fin n → ℂ) (r : ℝ) : Prop :=
  0 < r ∧ Pairwise fun i j : Fin n ↦
    Disjoint (Metric.closedBall (b i) r) (Metric.closedBall (b j) r)

example {n : ℕ} (b : Fin n → ℂ) (r : ℝ) : tentAdmissible b r ↔
    0 < r ∧ Pairwise fun i j : Fin n ↦
      Disjoint (Metric.closedBall (b i) r) (Metric.closedBall (b j) r) := Iff.rfl

/-- Targets within the open discs about the centres.
Source: `b6t_polydisc` (`HurwitzTransportDefs.lean:24`) with a free radius. -/
def tentPolydisc {n : ℕ} (b : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  {t | ∀ i, t i ∈ Metric.ball (b i) r}

example {n : ℕ} (b t : Fin n → ℂ) (r : ℝ) : t ∈ tentPolydisc b r ↔
    ∀ i, dist (t i) (b i) < r := Iff.rfl

/-- Radial tent displacement, summed over the centres.
Source: the tent function `max 0 (1 - dist z c / r)` and finite sums; `b6t_plane`. -/
def tentPlane {n : ℕ} (b t : Fin n → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i : Fin n, (max 0 (1 - dist z (b i) / r)) • (t i - b i)

example (b t : Fin 10 → ℂ) : tentPlane b t (Program.b6t_radius b) = Program.b6t_plane b t := rfl

/-- Extension of the tent displacement to the sphere, fixing infinity.
Source: Mathlib `OnePoint.map`; `b6t_sphere`. -/
def tentSphere {n : ℕ} (b t : Fin n → ℂ) (r : ℝ) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (tentPlane b t r)

example {n : ℕ} (b t : Fin n → ℂ) (r : ℝ) :
    tentSphere b t r OnePoint.infty = OnePoint.infty := rfl

end HodgeLean.Foundations.Library.Families
