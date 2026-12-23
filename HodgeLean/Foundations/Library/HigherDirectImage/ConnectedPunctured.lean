module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.ConnectedPuncturedProofs

/-! A step of `lem:gm` (G34 v1.5: "near a branch point a tame cover is `z ↦ zᵉ`, so
`p_*K = j_*p°_*K`"), as a general statement about abelian sheaves on topological spaces. For a
continuous map `p : X → Y`, an open `V ⊆ Y` with inclusion `j`, and a constant sheaf `F` on `X`: if
every point of `X` has a basis of neighbourhoods `W` with `W ∩ p⁻¹ V` connected, then the unit
`p_* F ⟶ j_* j^* p_* F` of `j^* ⊣ j_*` is an isomorphism
(`pushforward_iso_extension_of_connected_punctured`). Here `p° _* K` of the paper is `j^* p_* K`.

It is stated through two one-step statements: the constant sheaf restricts bijectively from any
open `U` to `U ∩ O` when every point has a basis of neighbourhoods meeting `O` in a connected set
(`constantSheaf_restrict_bijective_of_connected_punctured`); and the unit of `j^* ⊣ j_*` at a sheaf
`G` is an isomorphism when every restriction `G(U) → G(U ∩ V)` is bijective
(`isIso_unit_of_restrict_bijective`).

Hypotheses that this statement does not need: `p` proper, separated, with
finite fibres (the argument is local on `X` and does not use them), and density of `p⁻¹ V`
(it follows from `hloc`, since `IsConnected` includes nonemptiness; see
`ConnectedPuncturedChecks.dense_of_hloc`). Not claimed: anything about higher direct images
(unit C5), Leray (C6), or the G34 family (C8). -/

public section

noncomputable section

universe u

open CategoryTheory Opposite Topology TopologicalSpace

namespace HodgeLean.Foundations.Library.HigherDirectImage

/-- **Restriction of a constant sheaf to a connected-punctured open is bijective.** Let `O` be an
open subset of `X` such that every point `x` has a basis of neighbourhoods `W` with `W ∩ O`
connected. Then for every open `U`, restriction of sections of the constant sheaf with value `M`
from `U` to `U ∩ O` is bijective: a section over `U ∩ O` is locally constant, hence constant on
each connected `W ∩ O`, and these constants extend it to `U`; two sections agreeing on `U ∩ O`
agree because `O` is dense.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (`p_*K = j_*p°_*K` from the
local form `z ↦ zᵉ`; checked against source). PAPER: lem:gm proof l.472. -/
theorem constantSheaf_restrict_bijective_of_connected_punctured {X : TopCat.{u}} (O : Opens X)
    (hloc : ∀ x : X, (𝓝 x).HasBasis (fun W : Set X ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ (O : Set X))) id)
    (M : AddCommGrpCat.{u}) (U : Opens X) :
    Function.Bijective
      ((TopCat.Sheaf.presheaf
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M)).map
        (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) :=
  ConnectedPuncturedProofs.constantSheaf_restrict_bijective_of_connected_punctured_aux O hloc M U

/-- **The unit of `j^* ⊣ j_*` is an isomorphism when restrictions to `V` are bijective.** For an
open `V ⊆ Y` with inclusion `j` and an abelian sheaf `G` on `Y` whose restriction maps
`G(U) → G(U ∩ V)` are bijective for every open `U`, the unit `G ⟶ j_* j^* G` is an isomorphism:
on sections over `U` it is that restriction, read through `j^* G (j⁻¹ U) ≅ G(U ∩ V)`.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (`p_*K = j_*p°_*K`; checked
against source); Mathlib `TopCat.Sheaf.pullbackPushforwardAdjunction` and
`Topology.IsOpenEmbedding.sheafPullbackIso` (`Mathlib/Topology/Sheaves/Functors.lean`).
PAPER: lem:gm proof l.472. -/
theorem isIso_unit_of_restrict_bijective {Y : TopCat.{u}} (V : Opens Y)
    (G : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (hG : ∀ U : Opens Y,
      Function.Bijective ((TopCat.Sheaf.presheaf G).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').unit.app
      G) :=
  ConnectedPuncturedProofs.isIso_unit_of_restrict_bijective_aux V G hG

/-- **`p_* F ≅ j_* j^* p_* F` for a constant sheaf `F` (unit C4).** For a continuous map
`p : X ⟶ Y`, an open `V ⊆ Y` with inclusion `j`, and the constant abelian sheaf `F` with value
`M` on `X`: if every point of `X` has a basis of neighbourhoods `W` with `W ∩ p⁻¹ V` connected,
then the unit `p_* F ⟶ j_* j^* p_* F` is an isomorphism. The pushforward is the F1 layer's
`Stacks.Topology.pushforwardSheafFunctor`, the one higher direct images are derived from.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 ("near a branch point a tame
cover is `z ↦ zᵉ`, so `p_*K = j_*p°_*K`"; paraphrased, checked against source).
PAPER: lem:gm proof l.472. -/
theorem pushforward_iso_extension_of_connected_punctured {X Y : TopCat.{u}} (p : X ⟶ Y)
    (V : Opens Y)
    (hloc : ∀ x : X, (𝓝 x).HasBasis (fun W : Set X ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ p ⁻¹' V)) id)
    (M : AddCommGrpCat.{u}) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').unit.app
      ((Stacks.Topology.pushforwardSheafFunctor p).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M))) :=
  ConnectedPuncturedProofs.pushforward_iso_extension_of_connected_punctured_aux p V hloc M

-- The unit's source is the pushforward of the constant sheaf, as a sheaf on `Y`.
example {X Y : TopCat.{u}} (p : X ⟶ Y) (M : AddCommGrpCat.{u}) :
    TopCat.Sheaf.presheaf ((Stacks.Topology.pushforwardSheafFunctor p).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M)) =
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} p).obj (TopCat.Sheaf.presheaf
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj M)) :=
  rfl

end HodgeLean.Foundations.Library.HigherDirectImage
