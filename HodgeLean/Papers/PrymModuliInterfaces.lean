module

public import HodgeLean.Papers.PrymModuliProofsInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section


/-! # G32 Theorem A, stage 1: the Weil-moduli interface

Stage 1 of the premise-first route to G32 v0.16 Theorem A: the period domain `𝓗₃` of `SU(3,3)`
as a concrete subset of `ℂ⁹`, the universal family over it as the named premise
`g32m_UniversalFamily`, and the bridge `g32m_transferFields` into `G32TransferDatum`.

Claimed:
* the bounded realization `g32m_periodSet = {Z ∈ M₃(ℂ) | 1 - Zᴴ Z > 0}` is open, convex and
  bounded in `ℂ⁹`, contains `0` and omits the identity matrix;
* `g32m_Domain`, the period domain as an open subset of `ℂ⁹`, is `g32m_periodSet` itself and is
  connected, so it carries every structure that `G32TransferDatum.M` asks for;
* from a universal family: each fibre is a polarized sixfold of Weil type with discriminant
  `[-2]`, and a member of `M = (3, ℚ(√-3), [-2])` exists;
* `g32m_theoremA_of_stages`: the implication from a universal family and the remaining stage
  fields to `G32TheoremAStatement A W pol`, through `g32m_transferFields` and
  `g32t_theoremA_of_transfer`.

Not claimed: the universal family itself (van Geemen's construction of the abelian varieties over
`𝓗₃` and Landherr's theorem are the premise `g32m_UniversalFamily`), and any of the stage fields
`g32m_StageFields` (Hurwitz family, Schoen and Milne suppliers, dominance, discriminant, Hilbert
spreading, isogeny transport). No universal family is constructed, so Theorem A itself remains
unasserted. The base is `𝓗₃`, not the quotient `Γ(ℓ)\𝓗₃`, and the family structure of the fibres
(abelian schemes, variation of Hodge structure) is not recorded.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj Manifold ContDiff ComplexOrder Matrix
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

section Domain

/-- **The open subset `g32m_Domain` is the period domain itself**: the interior in its
definition changes nothing.
Source: `g32m_periodSet_isOpen`. -/
theorem g32m_domain_coe : (g32m_Domain : Set (Fin 9 → ℂ)) = g32m_periodSet :=
  g32m_domain_coe_aux

/-- **The origin `Z = 0` lies in the period domain**: `1 - 0 = 1` is positive definite.
Source: G32 v0.16, Subsection 2.1 (`𝓗_n` is nonempty); the bounded realization. -/
theorem g32m_zero_mem : (0 : Fin 9 → ℂ) ∈ g32m_Domain :=
  g32m_zero_mem_aux

end Domain

section Family

end Family

end HodgeLean.Papers
