module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstantDefs
public import HodgeLean.Foundations.Library.LocalSystem.VHSTransferDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian

@[expose] public section

/-!
# Locally trivial parabolic families and their first higher direct image: definitions (unit C11)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474 (`R¹π̄_*(j_*L′)` as a local system on the base `B`) and §6,
l.400 (parabolic cocycles on the standard loops).
Paper silent on local constancy; standard source: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, p. 7
(after Definition 2.1: locally on `S` the configuration `(X, D)` is topologically trivial, so the parabolic
cohomology of the fibres forms a local system; checked against source).

Unit C11 of the Leray chain C. Data:

* `ParabolicChartData π D s`: a topological trivialization `π⁻¹(V) ≅ V × Z` over an open connected `V ∋ s`, over
  `V`, carrying `D` to `V × D_Z`, with `Z` compact Hausdorff and locally path-connected;
* `ParabolicChartData.toComplement`, `ParabolicChartData.toModelComplement`: the two maps out of
  `π⁻¹(V) ∖ D`, to `Dᶜ` and (through the chart) to `D_Zᶜ`;
* `ParabolicChart π D 𝒱 s`: chart data with a model local system `𝒱_Z` on `D_Zᶜ` and a flat isomorphism between
  the two pullbacks of `𝒱` and `𝒱_Z` to `π⁻¹(V) ∖ D` (DW1's local triviality of `(X, D, 𝒱)`);
* `ParabolicFamily S`: a proper separated `π : X → S` with a closed `D ⊆ X`, a local system `𝒱` on `Dᶜ`, a chart at
  every point of `S`, and finite-dimensional first parabolic cohomology of every model fibre;
* `parabolicHigherDirectImage P q`: `R^q π_*(j_*𝒱)` (F1 right derived functors of the direct image);
* `LocallyConstantHigherDirectImage P q`: a locally constant sheaf of finite `ℚ`-modules on `S` whose underlying
  abelian sheaf is isomorphic to `R^q π_*(j_*𝒱)`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Stacks.Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- The sheaf `j_*𝒱` of a local system `𝒱` on the complement of `D ⊆ X`, pushed forward to `X` along the
inclusion `j : Dᶜ → X` (as an abelian sheaf). It is `d1_LocalSystem.pushforwardAbSheaf 𝒱 (complementInclusion D)`
of unit C10, written out so that this module stays outside C10's import closure.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, p. 4 (`H^n_p(U, 𝒱) := H^n(X, j_*𝒱)`; checked
against source); F1 `TopCat.SheafCohomology.sheafPushforward`. -/
def complementPushforward {X : Type} [TopologicalSpace X] (D : Set X)
    (𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)) :
    Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0} :=
  (TopCat.SheafCohomology.sheafPushforward
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Dᶜ : Set X), X)))).obj 𝒱.toAbSheaf

/-- A topological trivialization of `(X, D)` over an open connected neighbourhood `V` of `s`: a homeomorphism
`π⁻¹(V) ≅ V × Z` over `V` carrying `D ∩ π⁻¹(V)` onto `V × D_Z`, with `Z` compact Hausdorff and locally
path-connected and `D_Z ⊆ Z` closed.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (locally on `S` the configuration `(X, D)` is
topologically trivial; checked against source). -/
structure ParabolicChartData {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (π : C(X, S))
    (D : Set X) (s : S) where
  /-- The open neighbourhood of `s` over which the family is trivial. -/
  V : Opens S
  /-- `s ∈ V`. -/
  mem : s ∈ V
  /-- `V` is connected. -/
  isConnected : IsConnected (V : Set S)
  /-- The model fibre. -/
  Z : Type
  /-- Its topology. -/
  [topZ : TopologicalSpace Z]
  /-- The model fibre is compact. -/
  [compactZ : CompactSpace Z]
  /-- The model fibre is Hausdorff. -/
  [t2Z : T2Space Z]
  /-- The model fibre is locally path-connected. -/
  [lpcZ : LocallyPathConnectedSpace Z]
  /-- The model divisor. -/
  DZ : Set Z
  /-- The model divisor is closed. -/
  isClosed_DZ : IsClosed DZ
  /-- The trivialization. -/
  φ : ↥(π ⁻¹' (V : Set S)) ≃ₜ ↥(V : Set S) × Z
  /-- The trivialization lies over `V`. -/
  fst_φ : ∀ x : ↥(π ⁻¹' (V : Set S)), ((φ x).1 : S) = π x
  /-- The trivialization carries `D` onto `V × D_Z`. -/
  mem_D_iff : ∀ x : ↥(π ⁻¹' (V : Set S)), (x : X) ∈ D ↔ (φ x).2 ∈ DZ

attribute [instance] ParabolicChartData.topZ ParabolicChartData.compactZ ParabolicChartData.t2Z
  ParabolicChartData.lpcZ

namespace ParabolicChartData

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X} {s : S}

/-- The part `π⁻¹(V) ∖ D` of the chart domain off the divisor.
Source: `ParabolicChartData`. -/
abbrev Off (C : ParabolicChartData π D s) : Type :=
  {x : ↥(π ⁻¹' (C.V : Set S)) // (x : X) ∉ D}

/-- The inclusion of `π⁻¹(V) ∖ D` into `Dᶜ`.
Source: Mathlib `continuous_subtype_val`. -/
def toComplement (C : ParabolicChartData π D s) : C(C.Off, ↥(Dᶜ : Set X)) where
  toFun x := ⟨(x.1 : X), x.2⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The map `π⁻¹(V) ∖ D → D_Zᶜ`, the second coordinate of the chart.
Source: `ParabolicChartData.mem_D_iff`. -/
def toModelComplement (C : ParabolicChartData π D s) : C(C.Off, ↥(C.DZᶜ : Set C.Z)) where
  toFun x := ⟨(C.φ x.1).2, fun h ↦ x.2 ((C.mem_D_iff x.1).2 h)⟩
  continuous_toFun :=
    ((continuous_snd.comp C.φ.continuous).comp continuous_subtype_val).subtype_mk _

end ParabolicChartData

/-- A local trivialization of `(X, D, 𝒱)` at `s`: chart data, a model local system `𝒱_Z` on `D_Zᶜ`, and a flat
isomorphism between the pullbacks of `𝒱` and of `𝒱_Z` to `π⁻¹(V) ∖ D`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (the configuration is locally topologically
trivial, and the local system `𝒱` on `U` restricts on the fibres to the local systems `𝒱_s`; checked against
source). -/
structure ParabolicChart {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (π : C(X, S))
    (D : Set X) (𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)) (s : S) extends ParabolicChartData π D s where
  /-- The model local system on `D_Zᶜ`. -/
  𝒱Z : d1_LocalSystem ↥(DZᶜ : Set Z)
  /-- `𝒱` is the pullback of `𝒱_Z` through the chart, on `π⁻¹(V) ∖ D`. -/
  flatIso : d1_LocalSystem.FlatIso (𝒱.pullback toParabolicChartData.toComplement)
    (𝒱Z.pullback toParabolicChartData.toModelComplement)

/-- A locally trivial parabolic family over `S` (DW1 §2.1 in topological form): a proper separated map
`π : X → S`, a closed `D ⊆ X`, a rational local system `𝒱` on `Dᶜ`, a local trivialization at every point of
`S`, and finite-dimensional first parabolic cohomology `H¹(Z, j_*𝒱_Z)` of each model fibre (a surjection from
some `ℚⁿ`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (the setting of Definition 2.1; checked
against source); G34 v1.5 (weil-qsqrt3-v1.5.tex), §8.1, lem:gm l.466-469 (`π̄ : B × ℙ¹ → B`, `j_*L′`). -/
structure ParabolicFamily (S : Type) [TopologicalSpace S] where
  /-- The total space. -/
  X : Type
  /-- Its topology. -/
  [topX : TopologicalSpace X]
  /-- The projection. -/
  π : C(X, S)
  /-- The projection is proper. -/
  isProperMap : IsProperMap π
  /-- The projection is separated. -/
  isSeparatedMap : IsSeparatedMap π
  /-- The divisor. -/
  D : Set X
  /-- The divisor is closed. -/
  isClosed_D : IsClosed D
  /-- The local system on the complement of the divisor. -/
  𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)
  /-- A local trivialization at every point. -/
  chart : ∀ s, ParabolicChart π D 𝒱 s
  /-- The first parabolic cohomology of each model fibre is finite-dimensional. -/
  finite : ∀ s, ∃ (n : ℕ) (f : (Fin n → ℚ) →+
    Sheaf.H.{0} (complementPushforward (chart s).DZ (chart s).𝒱Z) 1), Function.Surjective f

attribute [instance] ParabolicFamily.topX

/-- The higher direct image `R^q π_*(j_*𝒱)` of a parabolic family, an abelian sheaf on `S`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, Definition 2.1, p. 7 (the parabolic cohomology of
the family as `R¹π_*(j_*𝒱)`; checked against source); F1 `Stacks.Topology.pushforwardSheafFunctor`. -/
def parabolicHigherDirectImage {S : Type} [TopologicalSpace S] (P : ParabolicFamily S) (q : ℕ) :
    Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0} :=
  ((pushforwardSheafFunctor (TopCat.ofHom P.π)).rightDerived q).obj (complementPushforward P.D P.𝒱)

/-- A rational, locally constant form of `R^q π_*(j_*𝒱)`: a locally constant sheaf of finite `ℚ`-modules on `S`
whose underlying abelian sheaf is isomorphic to the higher direct image. Source: Kashiwara–Schapira, *Sheaves on
Manifolds*, Grundlehren 292 (1990), §2.7 (locally constant sheaves; citation not checked against the text);
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (checked against source). -/
structure LocallyConstantHigherDirectImage {S : Type} [TopologicalSpace S] (P : ParabolicFamily S)
    (q : ℕ) where
  /-- The sheaf of `ℚ`-modules. -/
  sheaf : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S)
  /-- It is locally constant with finite stalks. -/
  isLocallyConstant : d1_LocalSystem.IsLocallyConstantSheaf sheaf
  /-- Its underlying abelian sheaf is `R^q π_*(j_*𝒱)`. -/
  iso : (sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj sheaf ≅
    parabolicHigherDirectImage P q

end HodgeLean.Foundations.Library.SheafLocalSystem
