module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

open Topology

namespace HodgeLean.Foundations.Program.G34Native.AppendixAffineCut

/-- The clockwise cut words, in original label order, as signed constructor letters.
A false sign denotes the inverse. Source: G34 v1.5, cocycle lemma and Appendix A;
vertical upper affine cut transported by inversion at label 20. -/
def word : Fin 20 → List (Fin 20 × Bool) :=
  ![[(19, false)], [(18, false)], [(17, false)], [(16, false)], [(15, false)],
    [(14, false)], [(13, false)], [(12, false)], [(11, false)], [(10, false)],
    [(9, false)], [(8, false)], [(7, false)], [(6, false)], [(5, false)],
    [(4, false)], [(3, false)], [(2, false)], [(1, false)], [(0, false)]]

example : word 19 = [(0, false)] := rfl

/-- Evaluation of the indicated product of slit generators.
Source: G34 v1.5, cocycle lemma and Appendix A, crossing word convention. -/
def eval {G : Type*} [Group G] (γ : Fin 20 → G) (i : Fin 20) : G :=
  ((word i).map fun (j, positive) ↦ if positive then γ j else (γ j)⁻¹).prod

example {G : Type*} [Group G] (γ : Fin 20 → G) : eval γ 19 = (γ 0)⁻¹ := by
  simp [eval, word]

/-- The real branch positions in the original affine coordinate.
Source: the reference configuration `printedCoverBase`, label order. -/
noncomputable def affineBranch (i : Fin 20) : OnePoint ℂ := ((i.val : ℂ) : OnePoint ℂ)

example : affineBranch 19 = ((19 : ℂ) : OnePoint ℂ) := rfl

/-- The finite slit coordinates, indexed from left to right.
Source: `w = 1/(z-19)` on the reference configuration. -/
noncomputable def slitPoint (i : Fin 19) : ℂ := -1 / ((i.val : ℂ) + 1)

example : slitPoint 0 = -1 := by norm_num [slitPoint]

/-- The branch at coordinate infinity followed by the finite slit order.
Source: the inversion at the last reference branch. -/
noncomputable def slitBranch (i : Fin 20) : OnePoint ℂ :=
  Fin.cases OnePoint.infty (fun j : Fin 19 ↦ (slitPoint j : OnePoint ℂ)) i

example : slitBranch 0 = OnePoint.infty := rfl

/-- The two cut coordinates and the restriction of inversion to their complements.
Source: `w = 1/(z-19)` on the reference configuration. -/
structure Coordinate where
  o : ↥(Set.range affineBranch)ᶜ
  ho : (o : OnePoint ℂ) = OnePoint.infty
  e : ↥(Set.range affineBranch)ᶜ ≃ₜ ↥(Set.range slitBranch)ᶜ
  hzero : (e o : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
  hinv : ∀ (x : ↥(Set.range affineBranch)ᶜ) (z : ℂ),
    (x : OnePoint ℂ) = (z : OnePoint ℂ) →
    (e x : OnePoint ℂ) = ((1 / (z - 19) : ℂ) : OnePoint ℂ)

example (C : Coordinate) : (C.e C.o : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := C.hzero

/-- The affine representative runs down a vertical upper stem to an affine circle.
The inverse of the positive lasso supplies the clockwise convention.
Source: G34 v1.5, cocycle lemma, with the vertical upper cut at the real configuration. -/
structure VerticalCut (C : Coordinate) where
  lasso : ∀ i, PeripheralLasso (Set.range affineBranch) C.o (affineBranch i)
  radius : Fin 20 → ℝ
  small : ∀ i, 0 < radius i ∧ radius i < 1 / 100
  stem : ∀ i t, ((lasso i).stem t : OnePoint ℂ) = OnePoint.infty ∨
    ∃ y : ℝ, 0 < y ∧ ((lasso i).stem t : OnePoint ℂ) =
      (((i.val : ℂ) + y * Complex.I : ℂ) : OnePoint ℂ)
  circle : ∀ i t, ((lasso i).circle t : OnePoint ℂ) =
    (((i.val : ℂ) +
      Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
        (radius i * Complex.I) : ℂ) : OnePoint ℂ)

example (C : Coordinate) (A : VerticalCut C) (i : Fin 20) : 0 < A.radius i :=
  (A.small i).1

/-- A finite positive basis with stems off the upward slits and with the
outer generator determined by the ordered relation.
Source: `peripheral_presentation_in_ordered_coordinate`, finite stems and circles. -/
structure SlitBasis (C : Coordinate) where
  gamma : Fin 20 → FundamentalGroup ↥(Set.range slitBranch)ᶜ (C.e C.o)
  relation : (List.ofFn gamma).prod = 1
  lasso : ∀ i : Fin 19, PeripheralLasso (Set.range slitBranch) (C.e C.o) (slitBranch i.succ)
  represents : ∀ i, FundamentalGroup.fromPath ⟦(lasso i).loop⟧ = gamma i.succ
  stem : ∀ i t, ∃ z : ℂ, ((lasso i).stem t : OnePoint ℂ) = (z : OnePoint ℂ) ∧
    ∀ j : Fin 19, z.re = (slitPoint j).re → z.im < 0
  circle : ∀ i, ∃ u : ℂ, u ≠ 0 ∧
    (∀ j : Fin 19, j ≠ i → ‖u‖ < |(slitPoint j).re - (slitPoint i).re|) ∧
    ∀ t, ((lasso i).circle t : OnePoint ℂ) =
      ((slitPoint i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
        u : ℂ) : OnePoint ℂ)

example (C : Coordinate) (S : SlitBasis C) : (List.ofFn S.gamma).prod = 1 := S.relation

end HodgeLean.Foundations.Program.G34Native.AppendixAffineCut
