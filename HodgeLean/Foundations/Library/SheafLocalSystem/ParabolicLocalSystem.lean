module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicLocalSystemProofs
public import HodgeLean.Foundations.Library.SheafLocalSystem.Parabolic

@[expose] public section

/-!
# The parabolic local system `R¹π̄_*(j_*𝒱)` of a locally trivial family (unit C11)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474 (`R¹π̄_*(j_*L′)` as a local system on the base `B`) and §6,
l.400 (parabolic cocycles on the standard loops).
Paper silent on local constancy; standard source: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after
Definition 2.1, p. 7 (local topological triviality of `(X, D)` makes `𝒲` a local system with fibre the
parabolic `H¹` of a fibre; checked against source and the paragraph after it).

Unit C11 of the Leray chain C. For a locally trivial parabolic family `P : ParabolicFamily S` (a
proper separated `π : X → S`, `D ⊆ X` closed, a local system `𝒱` on `Dᶜ`, a topological trivialization of
`(X, D, 𝒱)` near every point; DW1 §2.1 without the complex structure):

* `higherDirectImage_isLocallyConstant_of_locallyTrivial`: `R^q π_*(j_*𝒱)` has a rational form that is a locally
  constant sheaf of finite `ℚ`-modules, when the model fibres have finite `H^q(Z, j_*𝒱_Z)`;
* the fibre step `fiberRestriction_sheafH_equiv_model` (module `ParabolicFiberRestriction`): the cohomology of
  `j_*𝒱` on the fibre `π⁻¹(b)` is that of `j_*𝒱_Z` on the model fibre;
* `parabolicLocalSystem P`: `R¹π_*(j_*𝒱)` read as a `d1_LocalSystem` through unit C2
  (`d1_LocalSystem.ofLocallyConstant`);
* `parabolicLocalSystem_fiber`: its fibre at `b` is `H¹(Z_b, j_*𝒱_{Z_b})` of the model fibre at `b`;
* `parabolicLocalSystem_fiber_parabolicH1`: with disc charts at the model divisor, the fibre is the group of
  parabolic classes of unit C10 (`sheafH1_pushforward_equiv_parabolic`).

Consumers: C12, C16, C17, C19. Not claimed here: the reading of the fibre as `pc_Vpar` of a tuple, and anything
about the monodromy of `parabolicLocalSystem` (C12, C13).
-/

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- **Germ maps of `R^q π_*(j_*𝒱)` are locally bijective.** For a locally trivial parabolic family over a locally
path-connected base, every point `s` has an open neighbourhood `U` on which every germ map of `R^q π_*(j_*𝒱)` is
bijective (over a chart `V ∋ s`, `R^q π_*(j_*𝒱)|_V` is the constant sheaf with stalk `H^q(Z, j_*𝒱_Z)`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (local topological
triviality of `(X, D)` makes `R¹π̄_*(j_*𝒱)` a local system; checked against source); Kashiwara–Schapira, *Sheaves
on Manifolds*, Grundlehren 292 (1990), §2.7, Prop. 2.7.8 (higher direct images along a product with a compact
factor; citation not checked against the text). -/
theorem parabolicHigherDirectImage_germ_bijective {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ) (s : S) :
    ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ (parabolicHigherDirectImage P q).obj U y hy) :=
  ParabolicLocalSystemProofs.parabolicHigherDirectImage_germ_bijective_aux P q s

/-- **Rational coefficients of `R^q π_*(j_*𝒱)`.** Multiplication by a nonzero natural number is an isomorphism of
`R^q π_*(j_*𝒱)` (it is so on `j_*𝒱`, a sheaf of `ℚ`-modules, and `R^q π_*` is additive).
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §1.8, Prop. 1.8.2 (derived functors of
an additive functor are additive; citation not checked against the text). -/
theorem parabolicHigherDirectImage_isIso_nsmul {S : Type} [TopologicalSpace S]
    (P : ParabolicFamily S) (q n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 (parabolicHigherDirectImage P q)) :=
  ParabolicLocalSystemProofs.parabolicHigherDirectImage_isIso_nsmul_aux P q n hn

/-- **Rational form of a locally constant abelian sheaf.** An abelian sheaf `F` on which every `n ≠ 0` acts
invertibly, whose germ maps are bijective near every point and whose stalks are quotients of some `ℚⁿ`, is the
underlying abelian sheaf of a locally constant sheaf of finite `ℚ`-modules. Source: Kashiwara–Schapira,
*Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7, Def. 2.7.1 (locally constant sheaves; citation not
checked against the text); Iversen, *Cohomology of Sheaves*, Universitext (1986), §I.8 (citation not checked
against the text). -/
theorem rationalForm_of_germ_bijective {S : Type} [TopologicalSpace S]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of S)) AddCommGrpCat.{0})
    (hdiv : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 F))
    (hloc : ∀ s : S, ∃ U : Opens S, s ∈ U ∧ ∀ (y : S) (hy : y ∈ U),
      Function.Bijective (TopCat.Presheaf.germ F.obj U y hy))
    (hfin : ∀ s : S, ∃ (n : ℕ) (f : (Fin n → ℚ) →+ (Stacks.Topology.sheafStalkFunctor s).obj F),
      Function.Surjective f) :
    ∃ G : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S), d1_LocalSystem.IsLocallyConstantSheaf G ∧
      Nonempty ((sheafCompose _ (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).obj G ≅ F) :=
  ParabolicLocalSystemProofs.rationalForm_of_germ_bijective_aux F hdiv hloc hfin

/-- **Local constancy of `R^q π_*(j_*𝒱)` for a locally trivial parabolic family.** Let `π : X → S` be proper and
separated over a locally path-connected `S`, with `D ⊆ X` closed and a rational local system `𝒱` on `Dᶜ`, such
that `(X, D, 𝒱)` is topologically trivial near every point of `S` (`ParabolicFamily`). If the model fibres have
finite-dimensional `H^q(Z, j_*𝒱_Z)`, then `R^q π_*(j_*𝒱)` is the underlying abelian sheaf of a locally constant
sheaf of finite `ℚ`-modules on `S`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (topological triviality
of `(X, D)` gives that `𝒲 = R¹π̄_*(j_*𝒱)` is a local system; checked against source); proper base change at a
point, The Stacks Project (2026 online edition), Tag 09V5 (checked against source in F1's port,
`ProperBaseChangeAbelian.lean`).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474 (`R¹π̄_*(j_*L′)` read as a local system on `B`). -/
theorem higherDirectImage_isLocallyConstant_of_locallyTrivial {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ)
    (hfin : ∀ s, ∃ (n : ℕ) (f : (Fin n → ℚ) →+
      Sheaf.H.{0} (complementPushforward (P.chart s).DZ (P.chart s).𝒱Z) q), Function.Surjective f) :
    Nonempty (LocallyConstantHigherDirectImage P q) :=
  ParabolicLocalSystemProofs.higherDirectImage_isLocallyConstant_of_locallyTrivial_aux P q hfin

/-- A rational, locally constant form of `R¹π_*(j_*𝒱)` for a locally trivial parabolic family, chosen from
`higherDirectImage_isLocallyConstant_of_locallyTrivial` (not a construction: any two forms are isomorphic as
sheaves of abelian groups through `R¹π_*(j_*𝒱)`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, Definition 2.1 and the paragraph after it, p. 7
(checked against source). -/
-- choice-def: `higherDirectImage_isLocallyConstant_of_locallyTrivial` is an existence statement
def parabolicRationalForm {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) : LocallyConstantHigherDirectImage P 1 :=
  Classical.choice (higherDirectImage_isLocallyConstant_of_locallyTrivial P 1 P.finite)

/-- The parabolic local system `R¹π_*(j_*𝒱)` of a locally trivial parabolic family, as a rational local system on
the base: unit C2's `d1_LocalSystem.ofLocallyConstant` applied to the rational form `parabolicRationalForm P`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, Definition 2.1 and the paragraph after it, p. 7
(checked against source).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474. -/
def parabolicLocalSystem {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) : d1_LocalSystem S :=
  d1_LocalSystem.ofLocallyConstant (parabolicRationalForm P).sheaf
    (parabolicRationalForm P).isLocallyConstant

/-- **The fibre of the parabolic local system.** The fibre of `parabolicLocalSystem P` at `b` is the first
parabolic cohomology `H¹(Z_b, j_*𝒱_{Z_b})` of the model fibre of the chart at `b`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 ("`𝒲` is a local system
with fibre `W := H¹_par(U_0, 𝒱_0)`"; checked against source); The Stacks Project (2026 online edition), Tag 09V5
(proper base change at a point; checked against source in F1's port).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474. -/
theorem parabolicLocalSystem_fiber {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) (b : S) :
    Nonempty ((parabolicLocalSystem P).fiber b ≃+
      Sheaf.H.{0} (complementPushforward (P.chart b).DZ (P.chart b).𝒱Z) 1) :=
  ParabolicLocalSystemProofs.locallyConstantHigherDirectImage_fiber_aux P 1 (parabolicRationalForm P) b

/-- `complementPushforward D 𝒱` is unit C10's `j_*𝒱`, `𝒱.pushforwardAbSheaf (complementInclusion D)`.
Source: definitions of `complementPushforward`, `d1_LocalSystem.pushforwardAbSheaf` and `complementInclusion`. -/
theorem complementPushforward_eq_pushforwardAbSheaf {X : Type} [TopologicalSpace X] (D : Set X)
    (𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)) :
    complementPushforward D 𝒱 = 𝒱.pushforwardAbSheaf (complementInclusion D) :=
  rfl

/-- **The fibre as parabolic classes.** Given disc charts around the model divisor at `b`, the fibre of
`parabolicLocalSystem P` at `b` is the group of parabolic classes of `H¹(Z_b ∖ D_b, 𝒱_{Z_b})` (unit C10).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7, and §1.3, Prop. 1.1 (ii)
and Lemma 1.2, p. 4–5 (checked against source); `parabolicLocalSystem_fiber`,
`sheafH1_pushforward_equiv_parabolic`.
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474, and §6, l.400. -/
theorem parabolicLocalSystem_fiber_parabolicH1 {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (b : S)
    (Pd : PuncturedDiscs (P.chart b).Z (P.chart b).DZ) :
    Nonempty ((parabolicLocalSystem P).fiber b ≃+ (P.chart b).𝒱Z.parabolicH1 Pd.inclusion) := by
  obtain ⟨e₁⟩ := parabolicLocalSystem_fiber P b
  rw [complementPushforward_eq_pushforwardAbSheaf] at e₁
  have h₂ := sheafH1_pushforward_equiv_parabolic (P.chart b).DZ (P.chart b).isClosed_DZ Pd
    (P.chart b).𝒱Z
  exact h₂.elim fun e₂ _ ↦ ⟨e₁.trans e₂⟩

end HodgeLean.Foundations.Library.SheafLocalSystem
