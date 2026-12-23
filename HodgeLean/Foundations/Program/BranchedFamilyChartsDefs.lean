module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlasDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff OnePoint

/-! Chart vocabulary for a family of branched covers of the sphere whose branch values move with
the base: sheet charts (fibre coordinate the sphere coordinate, or its inverse near `∞`) and
moving power charts (fibre coordinate `w` with `wⁿ = σ − a(t)`), in the form used by the
hypotheses of `hurwitzFamilyAtlas_of_charts` and `printed_window_hurwitz_families_of_charts`.
Definitions only. -/

namespace HodgeLean.Foundations.Program.BranchedFamilyCharts

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B X : Type} [TopologicalSpace X]

/-- A chart of the total space whose first component is the base coordinate of the projection.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures*, §2.1 (coordinates
`(t, z)` adapted to a family; citation not checked against the text); the field `fibred` of
`HolomorphicFamilyAtlas`. -/
def IsFibredChart (β : B → E) (π : X → B) (φ : OpenPartialHomeomorph X (E × ℂ)) : Prop :=
  ∀ y ∈ φ.source, (φ y).1 = β (π y)

/-- **Sheet chart (sub-unit 1b, finite part).** A fibred chart whose fibre coordinate is the sphere
coordinate `σ`. Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), §4 (an
unbranched holomorphic covering is a local homeomorphism, so `σ` is a local coordinate on each
sheet; citation not checked against the text); the sheet clause of `hurwitzFamilyAtlas_of_charts`.
-/
def IsSheetChart (β : B → E) (π : X → B) (σ : X → OnePoint ℂ)
    (φ : OpenPartialHomeomorph X (E × ℂ)) : Prop :=
  IsFibredChart β π φ ∧ ∀ y ∈ φ.source, σ y = ((φ y).2 : OnePoint ℂ)

/-- **Sheet chart at `∞` (sub-unit 1b, part near infinity).** A fibred chart whose fibre coordinate
is `1 / σ`, read through the sphere involution `b4cov_sphInv` (`0 ↔ ∞`). Source: Forster, *Lectures
on Riemann Surfaces*, Springer GTM 81 (1981), §§1, 4 (the chart `1 / z` of the sphere at `∞`;
citation not checked against the text); `b4cov_sphInv` (`HurwitzPrymCovSphere.lean`). -/
def IsInfinitySheetChart (β : B → E) (π : X → B) (σ : X → OnePoint ℂ)
    (φ : OpenPartialHomeomorph X (E × ℂ)) : Prop :=
  IsFibredChart β π φ ∧ ∀ y ∈ φ.source, σ y = b4cov_sphInv ((φ y).2 : OnePoint ℂ)

/-- **Moving power chart (sub-unit 1c).** A fibred chart whose fibre coordinate `w` satisfies
`wⁿ = σ − a(t)`, where `t` is the base coordinate and `a(t)` the moving branch value. Source:
Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 (local normal form
`z ↦ zⁿ` of a holomorphic map; citation not checked against the text); Fulton, Ann. of Math. 90
(1969), 542–575 (Hurwitz families; citation not checked against the text); the power clause of
`hurwitzFamilyAtlas_of_charts`. -/
def IsMovingPowerChart (β : B → E) (π : X → B) (σ : X → OnePoint ℂ) (a : E → ℂ) (n : ℕ)
    (φ : OpenPartialHomeomorph X (E × ℂ)) : Prop :=
  IsFibredChart β π φ ∧ ∀ y ∈ φ.source, σ y = ((a (β (π y)) + (φ y).2 ^ n : ℂ) : OnePoint ℂ)

/-- The points of the total space whose sphere value is none of the branch values `p (β (π y)) j`.
Source: the branch locus of a family of branched covers (Fulton 1969; citation not checked against
the text). -/
def unbranchedSet (β : B → E) (π : X → B) (σ : X → OnePoint ℂ) {r : ℕ} (p : E → Fin r → ℂ) :
    Set X :=
  {y | ∀ j, σ y ≠ ((p (β (π y)) j : ℂ) : OnePoint ℂ)}

example (β : B → E) (π : X → B) (p : E → Fin 0 → ℂ) :
    unbranchedSet β π (fun _ : X ↦ (OnePoint.infty : OnePoint ℂ)) p = Set.univ := by
  ext y
  simp [unbranchedSet]

/-- The points of the total space whose sphere value is no branch value other than the `j`-th.
Source: as `unbranchedSet`. -/
def otherBranchFree (β : B → E) (π : X → B) (σ : X → OnePoint ℂ) {r : ℕ} (p : E → Fin r → ℂ)
    (j : Fin r) : Set X :=
  {y | ∀ k, k ≠ j → σ y ≠ ((p (β (π y)) k : ℂ) : OnePoint ℂ)}

example (β : B → E) (π : X → B) (σ : X → OnePoint ℂ) (p : E → Fin 1 → ℂ) :
    otherBranchFree β π σ p 0 = Set.univ := by
  ext y
  simp only [otherBranchFree, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro k hk
  exact absurd (Subsingleton.elim k 0) hk

/-- The charts of the branched atlas: sheet charts (finite or at `∞`) whose source lies in the
unbranched part, and moving power charts about a branch value `p · j`, of any positive exponent,
whose source meets no other branch value. Source: Forster, *Lectures on Riemann Surfaces*, Springer
GTM 81 (1981), §§2, 4 (citation not checked against the text); Fulton 1969 (citation not checked
against the text). -/
def branchedChartSet (β : B → E) (π : X → B) (σ : X → OnePoint ℂ) {r : ℕ}
    (p : E → Fin r → ℂ) : Set (OpenPartialHomeomorph X (E × ℂ)) :=
  {φ | ((IsSheetChart β π σ φ ∨ IsInfinitySheetChart β π σ φ) ∧
      φ.source ⊆ unbranchedSet β π σ p) ∨
    ∃ j n, 0 < n ∧ IsMovingPowerChart β π σ (fun t ↦ p t j) n φ ∧
      φ.source ⊆ otherBranchFree β π σ p j}

end

end HodgeLean.Foundations.Program.BranchedFamilyCharts
