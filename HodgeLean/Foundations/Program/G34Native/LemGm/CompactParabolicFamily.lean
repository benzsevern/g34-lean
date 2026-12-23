module

public import HodgeLean.Foundations.Library.SheafLocalSystem.EmptyDivisor
public import HodgeLean.Foundations.Program.G34Native.LemGm.SheafIsoDefs
public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationDefs
public import HodgeLean.Foundations.Library.Topology.H1DualMark
import all HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

@[expose] public section

/-!
# The compact actual family as a parabolic family with empty divisor

PAPER: weil-qsqrt3-v1.5.tex, §8.1, paragraph before Lemma `lem:gm`, l.465 (`a : 𝒞 → B`), and Lemma `lem:gm`,
l.466-473 (`R¹a_*K`, whose σ-multiplicity is `R¹π̄_*(j_*L′)`, proof l.472). The
paper takes `R¹a_*K` to be a local system without argument; Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, p. 7, derive
local constancy from topological local triviality of the family, which is the field `TopologicalCoverFamily.
local_product` here. Unit C11's `ParabolicFamily` with empty divisor and constant system `ℚ` packages exactly that.

For `F = printedCommonWindowFamily actualCover actualMonodromy` (main):

* `actualProjectionMap : C(𝒞, B)`, the projection `a`;
* `actualLocalProduct b`: the product chart of `a` at `b` given by `local_product`, chosen once
  (`Classical.choice` of the family field; not a construction, and any choice serves C11);
* `actualCompactChart b`: the C11 chart of `(𝒞, ∅, ℚ)` at `b` from that product chart
  (`EmptyDivisor.LocalProduct.toParabolicChart`), with model fibre the curve `C_b = (centreCover b).C` by definition;
* `actualCompactFamily : ParabolicFamily B`: total space `𝒞`, projection `a` (proper by `TopologicalCoverFamily.proper`,
  separated since `𝒞` is Hausdorff), empty divisor, constant system `ℚ`, charts `actualCompactChart`, and finite
  model `H¹` from unit G0 (`complementPushforward_empty_H1_finite`) and `CompactParabolicFamily.curveCohomology_finite`;
* `actualCompactFamily_π`: as a morphism of `TopCat` its projection is unit C8's `actualProjectionHom`.

Not claimed: the identification of `R¹a_*ℚ` with C8's `𝓡` (unit G2a), local constancy (C11 applies, G2a), or any
statement on a nonempty branch divisor.
-/

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open AlgebraicTopology.Singular

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

attribute [local instance] SphereProdActual.actual_base_locallyConnectedSpace

namespace CompactParabolicFamily

/-- The rational first singular cohomology of the curve of a Galois curve cover is finite-dimensional: the
dual-homology mark identifies it with `Hom_ℤ(H₁, ℚ)`, and the period mark identifies `H₁` with the finitely
generated free period lattice (the argument of the `finite` field of `cohomologyContinuation`). Source: Hatcher,
*Algebraic Topology*, Cambridge University Press (2002), §3.1, Theorem 3.2 (universal coefficients; citation not
checked against the text); `h1DualMark`, `CommonPrymVariation.periodMark`, `b3_periodLattice_finite`,
`b3_periodLattice_free`. -/
theorem curveCohomology_finite {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r) :
    Module.Finite ℚ (Cohomology ℚ (TopCat.of D.C) 1) := by
  have := b3_periodLattice_finite (C := D.C) (Module.finrank_self ℂ)
  have := b3_periodLattice_free (E := ℂ) (C := D.C)
  have : Module.Finite ℤ (b6m_H1 D.C) :=
    Module.Finite.equiv (CommonPrymVariation.periodMark D).symm
  have : Module.Free ℤ (b6m_H1 D.C) := Module.Free.of_equiv (CommonPrymVariation.periodMark D).symm
  exact Module.Finite.equiv
    (HodgeLean.Foundations.Library.Topology.h1DualMark (TopCat.of D.C)).symm

/-- The curve of a Galois curve cover is locally path-connected: it has a complex atlas.
Source: Mathlib `ChartedSpace.locallyPathConnectedSpace`. -/
theorem curve_locallyPathConnectedSpace {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r) :
    LocallyPathConnectedSpace D.C :=
  ChartedSpace.locallyPathConnectedSpace ℂ D.C

end CompactParabolicFamily

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace

/-- The projection `a : 𝒞 → B` of the actual printed family, as a continuous map.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, paragraph before Lemma `lem:gm`, TeX l.465 (`a : 𝒞 → B`;
checked against source); `TopologicalCoverFamily.continuous_projection`. -/
def actualProjectionMap : C((F).Total, boundary_punctured 17) :=
  ⟨(F).projection, (F).continuous_projection⟩

/-- The product chart of `a` at `b` given by the family field `local_product`, with model fibre the curve `C_b`.
`local_product` is a proposition, so the chart is chosen once (not a construction; every product chart gives a C11
chart).
Source: `TopologicalCoverFamily.local_product` of `printedCommonWindowFamily` (main). -/
-- choice-def: one choice of the family field `local_product`; C11 accepts every product chart
def actualLocalProduct (b : boundary_punctured 17) :
    EmptyDivisor.LocalProduct actualProjectionMap b (MarkedFullBaseGlobalSheet.centreCover b).C :=
  Classical.choice (by
    obtain ⟨U, e, hU, hb, hs, ht, hp⟩ := (F).local_product b
    exact ⟨⟨U, e, hU, hb, hs, ht, hp⟩⟩)

/-- The C11 chart of `(𝒞, ∅, ℚ)` at `b`: the product chart `actualLocalProduct b` restricted to the connected
component of `b` in its domain, with model fibre `C_b`, empty model divisor and constant model system `ℚ`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (as cited in C11's `ParabolicChart`);
`EmptyDivisor.LocalProduct.toParabolicChart`. -/
def actualCompactChart (b : boundary_punctured 17) :
    ParabolicChart actualProjectionMap (∅ : Set (F).Total) (d1_constLocalSystem _ ℚ) b :=
  (actualLocalProduct b).toParabolicChart

/-- **The hinge.** The compact actual family `a : 𝒞 → B` as a C11 parabolic family: empty divisor, constant local
system `ℚ`, charts from `local_product`, and finite first cohomology of every model fibre `C_b`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465-473 (the family `a : 𝒞 → B` and `R¹a_*K`; checked
against source); Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (as cited in C11's
`ParabolicFamily`); `TopologicalCoverFamily.proper`, Mathlib `T2Space.isSeparatedMap`,
`complementPushforward_empty_H1_finite`. -/
def actualCompactFamily : ParabolicFamily (boundary_punctured 17) where
  X := (F).Total
  π := actualProjectionMap
  isProperMap := (F).proper
  isSeparatedMap := T2Space.isSeparatedMap _
  D := ∅
  isClosed_D := isClosed_empty
  𝒱 := d1_constLocalSystem _ ℚ
  chart := actualCompactChart
  finite s := by
    have := CompactParabolicFamily.curveCohomology_finite (MarkedFullBaseGlobalSheet.centreCover s)
    exact complementPushforward_empty_H1_finite (TopCat.of (MarkedFullBaseGlobalSheet.centreCover s).C)

/-- The projection of `actualCompactFamily`, as a morphism of `TopCat`, is unit C8's `actualProjectionHom`
(`p ≫ π̄`). Not a definitional equality at the exported level (`actualSphereProdHom` is not exposed), so it is
checked pointwise.
Source: `actualProjectionHom`, `ConnectedPuncturedActual.actualSphereProdHom` (definitions);
Mathlib `ConcreteCategory.hom_ext`. -/
theorem actualCompactFamily_π :
    TopCat.ofHom actualCompactFamily.π = actualProjectionHom :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end HodgeLean.Foundations.Program.G34Native.LemGm
