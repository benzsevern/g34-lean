module

public import HodgeLean.Papers.PrymFamilyCharacterProofs
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section


/-! # G32 Theorem A, stage 2: the Hurwitz family and its Prym factor

Stage 2 of the premise-first route to G32 v0.16 Theorem A: the finite combinatorial data of the
`G₃₂` Hurwitz family that the repository can carry and check, the named premise
`g32h_PrymFamily` for the family and its `ρ`-isotypic factors `A_ρ(C)`, and the bridge
`g32h_stageFields_partial` into `g32m_StageFields`.

Claimed:
* for the class datum (six reflections of class `𝓡₁`, six of class `𝓡₂`, one element of class
  `𝓘`) and the natural representation `ρ` of the printed `r₁, r₂, x, y`: the Chevalley–Weil
  multiplicity is `-8 + 12 + 2 = 6` (and `4` without the point of class `𝓘`), the holomorphic
  count is `6 · ⅔ + 6 · ⅓ + 1 - 4 = 3`, and Riemann–Hurwitz with `|G| = 155 520` gives genus
  `505 441`;
* Katz's rigidity count for the tuple `(r₁, r₂, x, y)`: the four class dimensions sum to
  `2 (4² - 1) = 30`;
* the Nielsen class is stable under simultaneous conjugation by `G`, and on every Nielsen tuple
  the two Chevalley–Weil counts are `6` and `3`;
* from a Prym family: every fibre is a polarized sixfold of Weil type for `ℚ(√-3)`, in the exact
  shape of the stage field `fiber_polarized`, with Hodge numbers `(3, 3)` on the `i√3`-eigenspace;
  with the remaining stage fields, the Nielsen class is nonempty.

Not claimed: the Prym family itself (Hurwitz spaces, Jacobians, Prym–Tyurin factors, the
Chevalley–Weil formula and G32 Lemma 3.3 are the premise `g32h_PrymFamily`); nonemptiness of the
Nielsen class on its own (the cover `C₀` of G32 Lemma 5.2 needs the monodromy of a pullback); the
order of `G`, its generation by three of the matrices, or the identification of the pullback local
system; any discriminant, algebraicity or dominance (stages 5, 3 and 4). No Prym family is
constructed, so Theorem A itself remains unasserted.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

section Finite

end Finite

section Nielsen

/-- **Chevalley–Weil multiplicity on the Nielsen class.** For every Nielsen tuple, `m_ρ = 6`:
`rk(ρ(g) - 1)` depends only on the conjugacy class, and the classes form the class datum.
Source: G32 v0.16, Proposition 3.1 and Lemma 3.6 ("For every `C ∈ Hur`"). -/
theorem g32h_multCW_of_nielsen (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ)
    (hg : g32h_Nielsen g) : g32h_multCW g = 6 :=
  g32h_multCW_of_nielsen_aux g hg

/-- **Chevalley–Weil holomorphic count on the Nielsen class.** For every Nielsen tuple,
`dim Hom_G(ρ, H⁰(K_C)) = 3`: ages are conjugation invariant.
Source: G32 v0.16, Proposition 3.1 and Lemma 3.6; FGP, IMRN 2015, Theorem 2.10. -/
theorem g32h_holoCW_of_nielsen (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ)
    (hg : g32h_Nielsen g) : g32h_holoCW g = 3 :=
  g32h_holoCW_of_nielsen_aux g hg

end Nielsen

section Family

/-- **Every fibre of a Prym family is a polarized sixfold of Weil type for `ℚ(√-3)`**, in the
exact shape of the stage field `fiber_polarized`. `dim = 6` and Weil type come from the link
fields `dim_eq` and `hodge` with the counts `m_ρ = 6`, `p_ρ = 3` on the Nielsen class
(`isWeilType_iff_finrank_eq`); the polarization clauses are the premise's.
Source: G32 v0.16, Lemma 3.6 (`A_ρ(C)` is a polarized abelian sixfold of Weil type for `K`),
from Proposition 3.1 and Lemma 3.3. -/
theorem g32h_fiber_polarized (P : g32h_PrymFamily) :
    ∀ s, g32t_PolarizedWeil (P.fiber s) :=
  g32h_fiber_polarized_aux P

/-- **Hodge numbers `(3, 3)`**: on every fibre of a Prym family, `V_s ∩ H^{1,0}` and
`V_s ∩ H^{0,1}` both have dimension `3`.
Source: G32 v0.16, Lemma 3.6 ("Hodge numbers `(3,3)`"). -/
theorem g32h_h10_eq_three (P : g32h_PrymFamily) (s : P.S) :
    g32h_h10 (P.fiber s) = 3 ∧ g32h_h01 (P.fiber s) = 3 :=
  g32h_h10_eq_three_aux P s

end Family

end HodgeLean.Papers
