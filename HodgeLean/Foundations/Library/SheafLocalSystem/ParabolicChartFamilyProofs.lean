module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicChartRestriction
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProductHigherDirectImage
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProductPushforwardPullback

@[expose] public section

/-!
# The two chart steps of unit C11: proofs (chain C items (c) and (d))

* `chartRestriction_isIso_aux` (item (c), the family case of the slice computation): over the base `V` of a chart,
  the comparison `chartMor : chartModel⁻¹(j_*𝒱_Z) ⟶ chartEmbedding⁻¹(j_*𝒱)` on `V × Z` is an isomorphism. Its fibre
  case over the centre `s` is `ParabolicChart.isIso_fiberMor` (module `ParabolicFiberRestriction`), whose comparison
  map `fiberMor` is built from the same extension `extNat`. Filled from `ParabolicChart.isIso_chartMor` (module
  `ParabolicChartRestriction`): at a point `(v, z)` the stalk map of `chartMor` is the fibre computation of the chart
  re-centred at `v`.
* `higherDirectImage_fst_germ_bijective_aux` (item (d)): for a compact Hausdorff `Z`, a connected `V` and an abelian
  sheaf `G` on `Z`, every germ map over `V` of `R^q pr_{V*}(pr_Z⁻¹ G)` is bijective (that sheaf is the constant sheaf
  with stalk `H^q(Z, G)`). Module `ProductHigherDirectImage` reduces it to one input
  (`ProductHigherDirectImage.higherDirectImage_fst_germ_bijective_of_iso`): (d1) an isomorphism
  `prZ⁻¹ ⋙ prV_* ≅ Γ(Z) ⋙ c(V)`. The other two inputs of the paper route, (d2) `prV_*`-acyclicity of `prZ⁻¹ I`
  for injective `I` and (d3) exactness of `c(V)`, are shown there. Filled from (d1),
  `ProductPushforwardPullback.productPushforwardPullbackIso_nonempty` (degree-zero proper base change for the
  product, checked on stalks through F1's `Stacks.Topology.isIso_fiberStalkSectionsMap`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Stacks.Topology HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace ParabolicChartFamilyProofs

/-- Over the base of a chart, the comparison of `j_*𝒱` restricted along the chart embedding with `j_*𝒱_Z` pulled back
from the model fibre is an isomorphism, stalkwise through the chart re-centred at each base point
(`ParabolicChart.isIso_chartMor`). -/
theorem chartRestriction_isIso_aux {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    [LocallyPathConnectedSpace S] {π : C(X, S)} {D : Set X} {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}
    (C : ParabolicChart π D 𝒱 s) :
    IsIso C.chartMor :=
  C.isIso_chartMor

/-- The germ maps over a connected `V` of `R^q pr_{V*}(pr_Z⁻¹ G)` are bijective for a compact Hausdorff `Z`: the
assembly `ProductHigherDirectImage.higherDirectImage_fst_germ_bijective_of_iso` applied to input (d1),
`ProductPushforwardPullback.productPushforwardPullbackIso_nonempty`. -/
theorem higherDirectImage_fst_germ_bijective_aux {V Z : Type} [TopologicalSpace V] [ConnectedSpace V]
    [LocallyPathConnectedSpace V] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (G : Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{0}) (q : ℕ) (y : V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((higherDirectImageFunctor (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(V × Z, V))) q).obj
        ((sheafPullback (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(V × Z, Z)))).obj G)).obj ⊤ y
      trivial) := by
  obtain ⟨e⟩ := ProductPushforwardPullback.productPushforwardPullbackIso_nonempty V Z
  exact ProductHigherDirectImage.higherDirectImage_fst_germ_bijective_of_iso V Z e G q y

end ParabolicChartFamilyProofs

end HodgeLean.Foundations.Library.SheafLocalSystem
