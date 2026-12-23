module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicChartFamilyProofs

@[expose] public section

/-!
# The two chart steps of unit C11 (chain C items (c) and (d))

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473 (`R¹π̄_*(j_*L′)` is a local system on `B`), citing DW1 §2.
Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (local topological triviality of `(X, D)`
makes the parabolic cohomology a local system, "it follows immediately"; checked against source); Iversen, *Cohomology
of Sheaves*, Universitext (1986), §VII.1 (proper base change; citation not checked against the text).

Claimed:

* `chartRestriction_isIso` (with a body, from `ParabolicChart.isIso_chartMor` of module `ParabolicChartRestriction`):
  over the base `V` of a chart `C` at `s` of a locally trivial parabolic family over a
  locally path-connected base, the comparison `chartMor : chartModel⁻¹(j_*𝒱_Z) ⟶ chartEmbedding⁻¹(j_*𝒱)` on
  `V × Z` (adjoint to the extension of flat sections through the chart) is an isomorphism;
* `higherDirectImage_fst_germ_bijective`: for a compact Hausdorff `Z`, a connected, locally path-connected
  `V` and an abelian sheaf `G` on `Z`, every germ map over `V` of `R^q pr_{V*}(pr_Z⁻¹ G)` is bijective.

With the restriction iso of `HigherDirectImageOpen` (with a body), they give the germ statement of unit C11 through
`germ_bijective_of_chart_steps` (module `ParabolicChartRestriction`, with a body). Not claimed: that `R^q pr_{V*}(pr_Z⁻¹ G)`
is isomorphic to a constant sheaf (only the germ maps over the whole of `V` are claimed bijective), nor anything
about a non-compact model fibre.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Stacks.Topology HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- **The slice computation over a chart, in families.** Over the base `V` of a chart of a locally trivial
parabolic family over a locally path-connected base, the comparison `chartMor` of the pullback of `j_*𝒱_Z` along
the projection `V × Z → Z` with the restriction of `j_*𝒱` along the chart embedding `V × Z → X` is an
isomorphism.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
`X ≅ X_0 × S` maps `D` to `D_0 × S`, and `𝒱` restricts on the fibres to `𝒱_s`; checked against source). -/
theorem chartRestriction_isIso {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    [LocallyPathConnectedSpace S] {π : C(X, S)} {D : Set X} {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}
    (C : ParabolicChart π D 𝒱 s) :
    IsIso C.chartMor :=
  ParabolicChartFamilyProofs.chartRestriction_isIso_aux C

/-- **Higher direct images along a product with a compact Hausdorff factor are constant on a connected base.** For a
compact Hausdorff `Z`, a connected, locally path-connected `V` and an abelian sheaf `G` on `Z`, every germ map over
`V` of `R^q pr_{V*}(pr_Z⁻¹ G)` is bijective. Source: Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1,
Thm. 1.4 (proper base change: here `R^q pr_{V*}(pr_Z⁻¹ G)` is the constant sheaf `H^q(Z, G)`; citation not checked
against the text); The Stacks Project (2026 online edition), Tag 09V5 (its stalks, F1
`ProperBaseChange.higherDirectImageStalkIsoSheafH`). -/
theorem higherDirectImage_fst_germ_bijective {V Z : Type} [TopologicalSpace V] [ConnectedSpace V]
    [LocallyPathConnectedSpace V] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (q : ℕ) (y : V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((higherDirectImageFunctor (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(V × Z, V))) q).obj
        ((sheafPullback (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(V × Z, Z)))).obj G)).obj ⊤ y
      trivial) :=
  ParabolicChartFamilyProofs.higherDirectImage_fst_germ_bijective_aux G q y

end HodgeLean.Foundations.Library.SheafLocalSystem
