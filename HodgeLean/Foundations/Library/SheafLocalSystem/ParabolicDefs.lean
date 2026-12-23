module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs

@[expose] public section

/-!
# Parabolic classes in first sheaf cohomology of a local system: definitions (unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is
[DW1, Lemma 2.2 and Theorem 2.5]"), read through DW1 §1.3, Lemma 1.2.

Unit C10 of the Leray chain C. Data for the two statements of
`HodgeLean.Foundations.Library.SheafLocalSystem.Parabolic`:

* `d1_LocalSystem.parabolicH1 L f`: the classes of `H¹(B, L)` whose pullback along every map
  `f i : B' i → B` vanishes (for `f i` the punctured discs around the points of `D`, the parabolic
  classes of DW1 §1.3);
* `pushforwardRestrictH1 j F`: the restriction `H¹(X, j_* F) → H¹(U, F)` along `j : U → X`;
* `unitDisc`, `puncturedUnitDisc`, `PuncturedDiscs X D` (a disc chart around each point of `D`
  meeting `D` only at its centre) and `PuncturedDiscs.inclusion`;
* `complementInclusion D : C(Dᶜ, X)` and `d1_LocalSystem.pushforwardAbSheaf` (`j_* L`).
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

/-- The parabolic part of `H¹(B, L)` relative to a family of maps `f i : B' i → B`: the classes
whose pullback `sheafH1Comap (f i)` vanishes for every `i`. For `f i` the inclusions of punctured
discs around the points removed from a compact surface, these are the classes of DW1 §1.3 that come
from cohomology with compact support (proof of Lemma 1.2 there). Source: Dettweiler–Wewers (2004),
arXiv:math/0310139v2, §1.3, proof of Lemma 1.2, p. 5 (checked against source: the class is parabolic
iff its image in `H²_D(X, j_!V) = ⊕_i H¹(U_i^*, V)` vanishes). PAPER: lem:gm (weil-qsqrt3-v1.5.tex
§8.1, l.466-474), proof l.473. -/
def parabolicH1 (L : d1_LocalSystem B) {ι : Type} {B' : ι → Type} [∀ i, TopologicalSpace (B' i)]
    (f : ∀ i, C(B' i, B)) : AddSubgroup (Sheaf.H.{0} L.toAbSheaf 1) :=
  ⨅ i, (L.sheafH1Comap (f i)).ker

/-- Membership in `parabolicH1`: every pullback vanishes.
Source: Mathlib `AddSubgroup.mem_iInf`, `AddMonoidHom.mem_ker`. -/
theorem mem_parabolicH1_iff (L : d1_LocalSystem B) {ι : Type} {B' : ι → Type}
    [∀ i, TopologicalSpace (B' i)] (f : ∀ i, C(B' i, B)) (c : Sheaf.H.{0} L.toAbSheaf 1) :
    c ∈ L.parabolicH1 f ↔ ∀ i, L.sheafH1Comap (f i) c = 0 := by
  simp only [parabolicH1, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

end d1_LocalSystem

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

open HodgeLean.Foundations.Program

/-- The restriction `H¹(X, j_* F) → H¹(U, F)` along a continuous map `j : U → X`: F1's pullback
`H¹(X, j_* F) → H¹(U, j⁻¹ j_* F)` followed by the counit `j⁻¹ j_* F ⟶ F`. Source: Iversen,
*Cohomology of Sheaves* (1986), ch. II, §5 (citation not checked against the text); F1
`TopCat.SheafCohomology.cohomologyPullback`, `TopCat.SheafCohomology.pullbackAdjunction`. -/
def pushforwardRestrictH1 {U X : Type} [TopologicalSpace U] [TopologicalSpace X] (j : C(U, X))
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{0}) :
    Sheaf.H.{0} ((TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom j)).obj F) 1 →+
      Sheaf.H.{0} F 1 :=
  (Sheaf.H.map ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom j)).counit.app F) 1).comp
    (TopCat.SheafCohomology.cohomologyPullback (TopCat.ofHom j)
      ((TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom j)).obj F) 1)

/-- The inclusion of the complement `Dᶜ` into `X`.
Source: Mathlib `continuous_subtype_val`. -/
def complementInclusion {X : Type} [TopologicalSpace X] (D : Set X) : C(↥(Dᶜ : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The open unit disc in `ℂ`.
Source: Mathlib `Metric.ball`. -/
abbrev unitDisc : Type := Metric.ball (0 : ℂ) 1

/-- The punctured open unit disc `{0 < |z| < 1}`.
Source: Mathlib `Metric.ball`. -/
abbrev puncturedUnitDisc : Type := {z : unitDisc // (z : ℂ) ≠ 0}

/-- The centre `0` of the unit disc.
Source: Mathlib `Metric.mem_ball_self`. -/
def unitDiscCentre : unitDisc := ⟨0, Metric.mem_ball_self one_pos⟩

/-- Disc charts around the points of `D ⊆ X`: for each `d ∈ D` an open embedding of the unit disc
sending `0` to `d` whose image meets `D` only in `d` (DW1's discs `U_i` with centre `x_i`). Source:
Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, proof of Lemma 1.2, p. 5 ("Let `U_i ⊂ X` be
pairwise disjoint disks with center `x_i`"; checked against source); disjointness is not needed
here. -/
structure PuncturedDiscs (X : Type) [TopologicalSpace X] (D : Set X) where
  /-- The disc chart at `d`. -/
  chart : D → C(unitDisc, X)
  /-- Each chart is an open embedding. -/
  isOpenEmbedding : ∀ d, Topology.IsOpenEmbedding (chart d)
  /-- The chart at `d` sends the centre to `d`. -/
  chart_centre : ∀ d, chart d unitDiscCentre = d
  /-- The chart at `d` meets `D` only at the centre. -/
  chart_mem_iff : ∀ d (z : unitDisc), chart d z ∈ D ↔ (z : ℂ) = 0

/-- The inclusion of the punctured disc at `d` into `U = Dᶜ`.
Source: `PuncturedDiscs.chart_mem_iff`. -/
def PuncturedDiscs.inclusion {X : Type} [TopologicalSpace X] {D : Set X} (P : PuncturedDiscs X D)
    (d : D) : C(puncturedUnitDisc, ↥(Dᶜ : Set X)) where
  toFun z := ⟨P.chart d z.1, fun h ↦ z.2 ((P.chart_mem_iff d z.1).1 h)⟩
  continuous_toFun := ((P.chart d).continuous.comp continuous_subtype_val).subtype_mk _

end HodgeLean.Foundations.Library.SheafLocalSystem

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

/-- The pushforward `j_* L` of the sheaf of flat sections of a local system on `U` along a
continuous map `j : U → X`, as an abelian sheaf on `X`. Source: Dettweiler–Wewers (2004),
arXiv:math/0310139v2, §1.3, p. 4 (`H^n_p(U, 𝒱) := H^n(X, j_*𝒱)`; checked against source); F1
`TopCat.SheafCohomology.sheafPushforward`. -/
def pushforwardAbSheaf {U X : Type} [TopologicalSpace U] [TopologicalSpace X]
    (L : d1_LocalSystem U) (j : C(U, X)) :
    Sheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0} :=
  (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom j)).obj L.toAbSheaf

end d1_LocalSystem

end HodgeLean.Foundations.Program
