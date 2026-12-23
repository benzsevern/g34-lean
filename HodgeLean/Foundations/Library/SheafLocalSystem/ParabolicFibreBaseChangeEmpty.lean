module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreBaseChange
public import HodgeLean.Foundations.Library.SheafLocalSystem.EmptyDivisor
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparison
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.HomotopyInvariance
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Modules.PullbackUnderlyingSheaf
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CohomologyOfClosedMap

@[expose] public section

/-!
# The fibre step of an empty-divisor chart is the constant-coefficient pullback (unit G4a, second statement, generic part)

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`; the paper
reads the local system structure of `R¹a_*K` as standard).
`chartFiberEquiv` at a chart re-centred at `x` is the chart-free identification composed with the `H¹` map
of the fibre coordinate. Paper silent; standard sources: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after
Definition 2.1, p. 7 (the trivialization identifies the fibres; as cited in C11), and The Stacks Project (2026 online
edition), Tag 01FF (pullback on cohomology; through F1's `cohomologyPullback`).

For a product chart `P : EmptyDivisor.LocalProduct π s Z` (unit G0), its C11 chart `C = P.toParabolicChart` (empty
divisor, constant system `ℚ`) re-centred at a point `x` of its neighbourhood, the fibre `T = π⁻¹(x)` with inclusion
`ι` and the fibre coordinate `e : T ≅ Z` of the chart:

* `fiberMor_comp_fibreConstantsIso`: C11's comparison `fiberMor : e⁻¹(j_*ℚ_Z) ⟶ ι⁻¹(j_*ℚ_X)` is, under
  `j_*ℚ ≅ ℚ` on both sides (unit G0's `complementPushforwardEmptyIso`), the canonical isomorphism
  `e⁻¹ℚ_Z ≅ ℚ_T`; both sides agree on the constant global sections, which determine maps out of a constant sheaf
  (`constantSheaf_hom_ext`);
* `fiberRestrictionSheafHEquiv_constants`: so C11's `fiberRestrictionSheafHEquiv` of the re-centred chart is the
  homeomorphism map `Hq(T; ℚ) ≃+ Hq(Z; ℚ)` of constant-coefficient sheaf cohomology along `e`, in every degree;
* generic helpers on `HomeomorphCohomology.sheafHEquivOfPullbackIso`: naturality in the sheaves
  (`sheafHEquivOfPullbackIso_map`), and for constant coefficients it is the inverse of F1's
  `constantCohomologyPullback` (`constantCohomologyPullback_sheafHEquivOfPullbackIso`,
  `sheafHEquivOfPullbackIso_constants_symm`).

Every map here is choice-free: F1's `cohomologyPullback` is the exact functor `e⁻¹` on `Ext`, and C11's `fiberMor`
comes from the pullback adjunction.

Not claimed: anything about a nonempty divisor or a non-constant local system, any statement on the stalk of the higher
direct image (F1's proper base change), or local constancy along the base.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace ParabolicFibreBaseChangeEmpty

/-! ### Generic statements on sheaf cohomology along a homeomorphism -/

/-- **`sheafHEquivOfPullbackIso` is natural in the sheaves.** For `e : X ≅ Y`, isomorphisms `α : e⁻¹G ≅ F`,
`α' : e⁻¹G' ≅ F'` and maps `g : G ⟶ G'`, `f : F ⟶ F'` with `α ≫ f = e⁻¹g ≫ α'`, the cohomology maps of `g` and `f`
commute with the two homeomorphism maps.
Source: The Stacks Project (2026 online edition), Tag 01FF (functoriality of pullback on cohomology; F1's
`cohomologyPullback_map`); `HomeomorphCohomology.sheafHEquivOfPullbackIso` (definition). -/
theorem sheafHEquivOfPullbackIso_map {X Y : TopCat.{0}} (e : X ≅ Y)
    {G G' : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (α : (TopCat.Sheaf.pullback AddCommGrpCat.{0} e.hom).obj G ≅ F)
    (α' : (TopCat.Sheaf.pullback AddCommGrpCat.{0} e.hom).obj G' ≅ F')
    (g : G ⟶ G') (f : F ⟶ F')
    (h : α.hom ≫ f = (TopCat.Sheaf.pullback AddCommGrpCat.{0} e.hom).map g ≫ α'.hom) (n : ℕ)
    (u : Sheaf.H.{0} F n) :
    Sheaf.H.map g n (HomeomorphCohomology.sheafHEquivOfPullbackIso e G F α n u) =
      HomeomorphCohomology.sheafHEquivOfPullbackIso e G' F' α' n (Sheaf.H.map f n u) := by
  have key : f ≫ α'.inv = α.inv ≫ (TopCat.Sheaf.pullback AddCommGrpCat.{0} e.hom).map g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hw : TopCat.SheafCohomology.cohomologyPullback e.hom G n
      (HomeomorphCohomology.sheafHEquivOfPullbackIso e G F α n u) = Sheaf.H.map α.inv n u :=
    (AddEquiv.ofBijective _ (HomeomorphCohomology.cohomologyPullback_bijective_of_iso e G n)).apply_symm_apply
      (Sheaf.H.map α.inv n u)
  symm
  change (AddEquiv.ofBijective _ (HomeomorphCohomology.cohomologyPullback_bijective_of_iso e G' n)).symm
      (Sheaf.H.map α'.inv n (Sheaf.H.map f n u)) = _
  rw [AddEquiv.symm_apply_eq]
  change Sheaf.H.map α'.inv n (Sheaf.H.map f n u) =
    TopCat.SheafCohomology.cohomologyPullback e.hom G' n
      (Sheaf.H.map g n (HomeomorphCohomology.sheafHEquivOfPullbackIso e G F α n u))
  rw [TopCat.SheafCohomology.cohomologyPullback_map, hw, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, key]

/-- **For constant coefficients, the homeomorphism map inverts F1's pullback.** Along `e : X ≅ Y`, with the canonical
`e⁻¹ℚ_Y ≅ ℚ_X`, F1's `constantCohomologyPullback e` undoes `sheafHEquivOfPullbackIso`.
Source: The Stacks Project (2026 online edition), Tag 01FF (F1's `constantCohomologyPullback`);
`SheafSingular.pullbackConstantsIso_eq` (main's `e⁻¹ℚ_Y ≅ ℚ_X` is F1's, inverted). -/
theorem constantCohomologyPullback_sheafHEquivOfPullbackIso {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ)
    (w : Sheaf.H.{0} (HodgeLean.Topology.RationalSheafComparison.constants X) n) :
    TopCat.SheafCohomology.constantCohomologyPullback e.hom (AddCommGrpCat.of ℚ) n
        (HomeomorphCohomology.sheafHEquivOfPullbackIso e
          (HodgeLean.Topology.RationalSheafComparison.constants Y)
          (HodgeLean.Topology.RationalSheafComparison.constants X)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n w) = w := by
  have hw : TopCat.SheafCohomology.cohomologyPullback e.hom
      (HodgeLean.Topology.RationalSheafComparison.constants Y) n
      (HomeomorphCohomology.sheafHEquivOfPullbackIso e
        (HodgeLean.Topology.RationalSheafComparison.constants Y)
        (HodgeLean.Topology.RationalSheafComparison.constants X)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n w) =
      Sheaf.H.map (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom
        (AddCommGrpCat.of ℚ)).inv n w :=
    (AddEquiv.ofBijective _ (HomeomorphCohomology.cohomologyPullback_bijective_of_iso e _ n)).apply_symm_apply
      (Sheaf.H.map (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom
        (AddCommGrpCat.of ℚ)).inv n w)
  rw [TopCat.SheafCohomology.constantCohomologyPullback_apply, hw, ← Sheaf.H.map_comp_apply,
    SheafSingular.pullbackConstantsIso_eq, Iso.symm_inv, Iso.app_hom, ← NatTrans.comp_app, Iso.hom_inv_id,
    NatTrans.id_app, Sheaf.H.map_id_apply]

/-- **The inverse homeomorphism map with constant coefficients is F1's pullback.**
Source: `constantCohomologyPullback_sheafHEquivOfPullbackIso`; Mathlib `AddEquiv.apply_symm_apply`. -/
theorem sheafHEquivOfPullbackIso_constants_symm {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ)
    (w : Sheaf.H.{0} (HodgeLean.Topology.RationalSheafComparison.constants Y) n) :
    (HomeomorphCohomology.sheafHEquivOfPullbackIso e
        (HodgeLean.Topology.RationalSheafComparison.constants Y)
        (HodgeLean.Topology.RationalSheafComparison.constants X)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n).symm w =
      TopCat.SheafCohomology.constantCohomologyPullback e.hom (AddCommGrpCat.of ℚ) n w := by
  have h := constantCohomologyPullback_sheafHEquivOfPullbackIso e n
    ((HomeomorphCohomology.sheafHEquivOfPullbackIso e
        (HodgeLean.Topology.RationalSheafComparison.constants Y)
        (HodgeLean.Topology.RationalSheafComparison.constants X)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)) n).symm w)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- **Maps out of a constant sheaf are determined by the constant global sections.** Two morphisms out of the constant
sheaf `A_T` agree once they agree on the global sections `a` (`a ∈ A`), through the adjunction between the constant
sheaf and global sections. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3 (the
constant sheaf functor is left adjoint to global sections; citation not checked against the text); F1's
`TopCat.SheafCohomology.constantSheafAdjunction`. -/
theorem constantSheaf_hom_ext {T : TopCat.{0}} {G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    {A : AddCommGrpCat.{0}} (f g : (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj A ⟶ G)
    (h : ∀ a : A, f.hom.app (op ⊤) ((TopCat.SheafCohomology.constantSheafAdjunction T).unit.app A a) =
      g.hom.app (op ⊤) ((TopCat.SheafCohomology.constantSheafAdjunction T).unit.app A a)) : f = g := by
  apply ((TopCat.SheafCohomology.constantSheafAdjunction T).homEquiv A G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext a
  exact h a

/-- Restricting the section of an inverse image induced by a section gives the section induced over the smaller open.
Source: ported Stacks `Stacks.Topology.ambientSection_eq` (The Stacks Project, Tag 008H); Mathlib
`CategoryTheory.Functor.map_comp`. -/
theorem map_ambientSection {A B : TopCat.{0}} (f : A ⟶ B) (F : TopCat.Sheaf AddCommGrpCat.{0} B) {U : Opens B}
    {V V' : Opens A} (h : V ≤ (Opens.map f).obj U) (hV : V' ≤ V) (s : ToType (F.presheaf.obj (op U))) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f).obj F).presheaf.map (homOfLE hV).op
        (Stacks.Topology.ambientSection f F h s) = Stacks.Topology.ambientSection f F (hV.trans h) s := by
  rw [Stacks.Topology.ambientSection_eq f F h, Stacks.Topology.ambientSection_eq f F (hV.trans h)]
  have hm : ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f).obj F).presheaf.map (homOfLE h).op ≫
      ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f).obj F).presheaf.map (homOfLE hV).op =
      ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f).obj F).presheaf.map (homOfLE (hV.trans h)).op := by
    rw [← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun m ↦
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).unit.app F).hom.app (op U) ≫ m) hm) s

/-! ### Constant sheaves on the total space and on a fibre -/

/-- `j_*ℚ` with empty divisor is the constant sheaf `ℚ` (main's spelling `RationalSheafComparison.constants`).
Source: unit G0's `complementPushforwardEmptyIso` and `constantSheafIsoConstants`. -/
def emptyConstantsIso (X : Type) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ) ≅
      HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of X) :=
  complementPushforwardEmptyIso X ≪≫ constantSheafIsoConstants (TopCat.of X)

/-- On the fibre `π⁻¹(x)`, the restriction of `j_*ℚ` (empty divisor) is the constant sheaf `ℚ`: `emptyConstantsIso`
restricted, then the pullback of a constant sheaf.
Source: `emptyConstantsIso`; `HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso`. -/
def fibreConstantsIso {X S : Type} [TopologicalSpace X] [TopologicalSpace S] [LocallyPathConnectedSpace X]
    (π : C(X, S)) (x : S) :
    (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).obj
        (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)) ≅
      HodgeLean.Topology.RationalSheafComparison.constants
        (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)) :=
  (Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).mapIso
      (emptyConstantsIso X) ≪≫
    HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
      (Stacks.subsetInclusion (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)) (AddCommGrpCat.of ℚ)

variable {X S Z : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Z]
  [LocallyConnectedSpace S] [CompactSpace Z] [T2Space Z] [LocallyPathConnectedSpace Z]
  [LocallyPathConnectedSpace X] {π : C(X, S)} {s : S}

/-- The extension through the chart of the constant flat section `a` of `ℚ_Z` is, as a section of the constant sheaf,
the constant section `a` over `φ⁻¹(V × Z)`: the flat isomorphism of an empty-divisor chart is the identity.
Source: `EmptyDivisor.LocalProduct.toParabolicChart` (its flat isomorphism is the identity); C11's
`ParabolicChart.extNat`; main `constantSheafSectionEquiv_constant`, `constantSheafSectionEquiv_restrict`. -/
theorem emptyConstantsIso_extNat (P : EmptyDivisor.LocalProduct π s Z) (x : S)
    (hx : x ∈ P.toParabolicChart.V) (a : ℚ) :
    (emptyConstantsIso X).hom.hom.app (op ((P.toParabolicChart.recenter x hx).chartOpen ⊤))
        ((P.toParabolicChart.recenter x hx).extNat.app (op ⊤)
          ((emptyConstantsIso Z).inv.hom.app (op ⊤)
            ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of Z)).unit.app (AddCommGrpCat.of ℚ) a))) =
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)).obj.map (homOfLE le_top).op
        ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a) := by
  have hZ : ∀ z : (⊤ : Opens (TopCat.of Z)),
      constantSheafSectionEquiv (AddCommGrpCat.of ℚ) ⊤
        ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of Z)).unit.app (AddCommGrpCat.of ℚ) a) z = a :=
    fun z ↦ constantSheafSectionEquiv_constant (AddCommGrpCat.of ℚ) ⊤ a z
  have hX : ∀ y : (⊤ : Opens (TopCat.of X)),
      constantSheafSectionEquiv (AddCommGrpCat.of ℚ) ⊤
        ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a) y = a :=
    fun y ↦ constantSheafSectionEquiv_constant (AddCommGrpCat.of ℚ) ⊤ a y
  apply (constantSheafSectionEquiv (X := TopCat.of X) (AddCommGrpCat.of ℚ)
    ((P.toParabolicChart.recenter x hx).chartOpen ⊤)).injective
  ext y
  refine (?_ : _ = a).trans ?_
  · change constantSheafSectionEquiv (AddCommGrpCat.of ℚ) _
        ((constantSheafSectionEquiv (AddCommGrpCat.of ℚ) _).symm (EmptyDivisor.flatSectionsEquiv _ _)) y = a
    rw [AddEquiv.apply_symm_apply]
    exact hZ _
  · exact ((constantSheafSectionEquiv_restrict (AddCommGrpCat.of ℚ) ⊤ _ le_top _ y).trans (hX _)).symm

/-- **C11's fibre comparison of an empty-divisor chart is the canonical one.** For the chart of a product chart
re-centred at `x`, with fibre coordinate `e : π⁻¹(x) ≅ Z`, C11's `fiberMor : e⁻¹(j_*ℚ_Z) ⟶ ι⁻¹(j_*ℚ_X)` followed by
`ι⁻¹(j_*ℚ_X) ≅ ℚ` is `e⁻¹(j_*ℚ_Z ≅ ℚ_Z)` followed by the canonical `e⁻¹ℚ_Z ≅ ℚ`. Both sides send the constant global
section `a` to `a` (`constantSheaf_hom_ext`, after precomposing with `ℚ ≅ e⁻¹ℚ_Z ≅ e⁻¹(j_*ℚ_Z)`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization identifies
the fibres; as cited in C11); C11's `ParabolicChart.fiberMor_ambientSection`; F1's
`TopCat.SheafCohomology.ambientSection_constantSheaf_unit`; ported Stacks `Stacks.Topology.ambientSection_naturality_apply`,
`Stacks.Topology.ambientSection_map_apply`, `Stacks.Topology.ambientSection_eq_unit`. -/
theorem fiberMor_comp_fibreConstantsIso (P : EmptyDivisor.LocalProduct π s Z) (x : S)
    (hx : x ∈ P.toParabolicChart.V) :
    (P.toParabolicChart.recenter x hx).fiberMor ≫ (fibreConstantsIso π x).hom =
      (TopCat.Sheaf.pullback AddCommGrpCat.{0} (P.toParabolicChart.recenter x hx).fiberIso.hom).map
          (emptyConstantsIso Z).hom ≫
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
          (P.toParabolicChart.recenter x hx).fiberIso.hom (AddCommGrpCat.of ℚ)).hom := by
  let C' := P.toParabolicChart.recenter x hx
  let φ := (TopCat.SheafCohomology.constantSheafIsoPullback C'.fiberIso.hom).app (AddCommGrpCat.of ℚ) ≪≫
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).mapIso (emptyConstantsIso Z).symm
  have hR : φ.hom ≫ ((TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).map (emptyConstantsIso Z).hom ≫
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso C'.fiberIso.hom
        (AddCommGrpCat.of ℚ)).hom) = 𝟙 _ := by
    change ((TopCat.SheafCohomology.constantSheafIsoPullback C'.fiberIso.hom).hom.app (AddCommGrpCat.of ℚ) ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).map (emptyConstantsIso Z).inv) ≫
        ((TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).map (emptyConstantsIso Z).hom ≫
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso C'.fiberIso.hom
            (AddCommGrpCat.of ℚ)).hom) = 𝟙 _
    rw [Category.assoc]
    refine (congrArg ((TopCat.SheafCohomology.constantSheafIsoPullback C'.fiberIso.hom).hom.app
        (AddCommGrpCat.of ℚ) ≫ ·)
      (((TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).mapIso (emptyConstantsIso Z)).inv_hom_id_assoc
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso C'.fiberIso.hom
          (AddCommGrpCat.of ℚ)).hom)).trans ?_
    rw [SheafSingular.pullbackConstantsIso_eq]
    exact (TopCat.SheafCohomology.constantSheafIsoPullback C'.fiberIso.hom).hom_inv_id_app (AddCommGrpCat.of ℚ)
  have hL : φ.hom ≫ (C'.fiberMor ≫ (fibreConstantsIso π x).hom) = 𝟙 _ := by
    refine constantSheaf_hom_ext _ _ fun a ↦ ?_
    let ι := Stacks.subsetInclusion (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)
    let t := (emptyConstantsIso Z).inv.hom.app (op ⊤)
      ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of Z)).unit.app (AddCommGrpCat.of ℚ) a)
    have h1 : (⊤ : Opens (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))) ≤
        (Opens.map C'.fiberIso.hom).obj ⊤ := (Opens.map_top _).ge
    -- the constant section, pulled back to `e⁻¹(j_*ℚ_Z)`
    have e12 : φ.hom.hom.app (op ⊤)
        ((TopCat.SheafCohomology.constantSheafAdjunction
          (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).unit.app (AddCommGrpCat.of ℚ) a) =
        Stacks.Topology.ambientSection C'.fiberIso.hom
          (complementPushforward (∅ : Set Z) (d1_constLocalSystem _ ℚ)) h1 t := by
      refine (congrArg (((TopCat.Sheaf.pullback AddCommGrpCat.{0} C'.fiberIso.hom).map
          (emptyConstantsIso Z).inv).hom.app (op ⊤))
        (TopCat.SheafCohomology.ambientSection_constantSheaf_unit C'.fiberIso.hom (AddCommGrpCat.of ℚ) a
          h1).symm).trans ?_
      exact Stacks.Topology.ambientSection_naturality_apply C'.fiberIso.hom (emptyConstantsIso Z).inv h1 _
    -- C11's `fiberMor` on it
    have e3 : C'.fiberMor.hom.app (op ⊤)
        (Stacks.Topology.ambientSection C'.fiberIso.hom
          (complementPushforward (∅ : Set Z) (d1_constLocalSystem _ ℚ)) h1 t) = C'.fiberNat.app (op ⊤) t :=
      C'.fiberMor_ambientSection ⊤ t
    have e4 : C'.fiberNat.app (op ⊤) t =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))).presheaf.map (C'.fiberOpensNat.app (op ⊤))
          (Stacks.Topology.ambientSection ι (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))
            (le_refl _) (C'.extNat.app (op ⊤) t)) := by
      have hu := Stacks.Topology.ambientSection_eq_unit ι
        (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)) (C'.chartOpen ⊤)
      exact (congrArg (fun g ↦ ((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))).presheaf.map
            (C'.fiberOpensNat.app (op ⊤)) (g (C'.extNat.app (op ⊤) t))) hu).symm
    -- `ι⁻¹(j_*ℚ ≅ ℚ)` on it
    have e5 : ((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).map
          (emptyConstantsIso X).hom).hom.app (op ⊤)
        (((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))).presheaf.map (C'.fiberOpensNat.app (op ⊤))
          (Stacks.Topology.ambientSection ι (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))
            (le_refl _) (C'.extNat.app (op ⊤) t))) =
        ((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of ℚ))).presheaf.map (C'.fiberOpensNat.app (op ⊤))
          (Stacks.Topology.ambientSection ι
            ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
            (le_refl _)
            ((emptyConstantsIso X).hom.hom.app (op (C'.chartOpen ⊤)) (C'.extNat.app (op ⊤) t))) := by
      refine (ConcreteCategory.congr_hom
        (((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).map
          (emptyConstantsIso X).hom).hom.naturality (C'.fiberOpensNat.app (op ⊤))) _).trans ?_
      exact congrArg _ (Stacks.Topology.ambientSection_naturality_apply ι (emptyConstantsIso X).hom (le_refl _) _)
    -- the value: the constant section `a`, restricted
    have h7 : C'.chartOpen ⊤ ≤ (⊤ : Opens (TopCat.of X)) := le_top
    have h8 : (Opens.map ι).obj (C'.chartOpen ⊤) ≤ (Opens.map ι).obj ⊤ := (Opens.map ι).monotone h7
    have e67 : Stacks.Topology.ambientSection ι
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
          (le_refl _) ((emptyConstantsIso X).hom.hom.app (op (C'.chartOpen ⊤)) (C'.extNat.app (op ⊤) t)) =
        Stacks.Topology.ambientSection ι
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
          h8 ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a) :=
      (congrArg _ (emptyConstantsIso_extNat P x hx a)).trans
        (Stacks.Topology.ambientSection_map_apply ι _ (homOfLE h7) (le_refl _) h8 _)
    have hfib : (⊤ : Opens (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))) ≤
        (Opens.map ι).obj (C'.chartOpen ⊤) :=
      (Opens.map_top C'.fiberIso.hom).ge.trans (le_of_eq (C'.map_chartOpen_eq ⊤))
    have e8 : ((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of ℚ))).presheaf.map (homOfLE hfib).op
          (Stacks.Topology.ambientSection ι
            ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
            h8 ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a)) =
        Stacks.Topology.ambientSection ι
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
          (hfib.trans h8)
          ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a) :=
      map_ambientSection ι _ h8 hfib _
    -- the canonical `ι⁻¹ℚ_X ≅ ℚ` on the induced constant section
    have e9 : (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι (AddCommGrpCat.of ℚ)).hom.hom.app
          (op ⊤)
          (Stacks.Topology.ambientSection ι
            ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))
            (hfib.trans h8)
            ((TopCat.SheafCohomology.constantSheafAdjunction (TopCat.of X)).unit.app (AddCommGrpCat.of ℚ) a)) =
        (TopCat.SheafCohomology.constantSheafAdjunction
          (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).unit.app (AddCommGrpCat.of ℚ) a := by
      rw [TopCat.SheafCohomology.ambientSection_constantSheaf_unit ι (AddCommGrpCat.of ℚ) a,
        SheafSingular.pullbackConstantsIso_eq]
      exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op ⊤))
        ((TopCat.SheafCohomology.constantSheafIsoPullback ι).hom_inv_id_app (AddCommGrpCat.of ℚ))) _
    change (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι (AddCommGrpCat.of ℚ)).hom.hom.app
        (op ⊤) (((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).map
          (emptyConstantsIso X).hom).hom.app (op ⊤) (C'.fiberMor.hom.app (op ⊤) (φ.hom.hom.app (op ⊤)
            ((TopCat.SheafCohomology.constantSheafAdjunction
              (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x))).unit.app (AddCommGrpCat.of ℚ) a)))) = _
    refine (congrArg (fun z ↦ (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι
        (AddCommGrpCat.of ℚ)).hom.hom.app (op ⊤)
        (((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).map
          (emptyConstantsIso X).hom).hom.app (op ⊤) (C'.fiberMor.hom.app (op ⊤) z))) e12).trans ?_
    refine (congrArg (fun z ↦ (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι
        (AddCommGrpCat.of ℚ)).hom.hom.app (op ⊤)
        (((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).map
          (emptyConstantsIso X).hom).hom.app (op ⊤) z)) (e3.trans e4)).trans ?_
    refine (congrArg (fun z ↦ (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι
        (AddCommGrpCat.of ℚ)).hom.hom.app (op ⊤) z) e5).trans ?_
    refine (congrArg (fun z ↦ (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι
        (AddCommGrpCat.of ℚ)).hom.hom.app (op ⊤)
        (((TopCat.Sheaf.pullback AddCommGrpCat.{0} ι).obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of ℚ))).presheaf.map (C'.fiberOpensNat.app (op ⊤)) z)) e67).trans ?_
    refine (congrArg (fun z ↦ (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ι
        (AddCommGrpCat.of ℚ)).hom.hom.app (op ⊤) z) e8).trans ?_
    exact e9
  exact (cancel_epi φ.hom).1 (hL.trans hR.symm)

/-- **The fibre step of an empty-divisor chart is the constant-coefficient homeomorphism map.** For the chart of a
product chart re-centred at `x`, C11's `fiberRestrictionSheafHEquiv q : Hq(π⁻¹(x), ι⁻¹(j_*ℚ)) ≃+ Hq(Z, j_*ℚ_Z)` is,
under `j_*ℚ ≅ ℚ` on both sides, the map `Hq(π⁻¹(x); ℚ) ≃+ Hq(Z; ℚ)` along the fibre coordinate `e`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization identifies
the fibres; as cited in C11); The Stacks Project (2026 online edition), Tag 01FF (pullback on cohomology);
`fiberMor_comp_fibreConstantsIso`, `sheafHEquivOfPullbackIso_map`. -/
theorem fiberRestrictionSheafHEquiv_constants [LocallyPathConnectedSpace S] (P : EmptyDivisor.LocalProduct π s Z)
    (x : S) (hx : x ∈ P.toParabolicChart.V) (q : ℕ)
    (u : Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of X)
      (ProperBaseChange.fiber (TopCat.ofHom π) x)).obj
        (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ))) q) :
    Sheaf.H.map (emptyConstantsIso Z).hom q
        ((P.toParabolicChart.recenter x hx).fiberRestrictionSheafHEquiv q u) =
      HomeomorphCohomology.sheafHEquivOfPullbackIso (P.toParabolicChart.recenter x hx).fiberIso
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of Z))
        (HodgeLean.Topology.RationalSheafComparison.constants
          (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) x)))
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
          (P.toParabolicChart.recenter x hx).fiberIso.hom (AddCommGrpCat.of ℚ)) q
        (Sheaf.H.map (fibreConstantsIso π x).hom q u) :=
  sheafHEquivOfPullbackIso_map (P.toParabolicChart.recenter x hx).fiberIso
    (asIso (P.toParabolicChart.recenter x hx).fiberMor)
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
      (P.toParabolicChart.recenter x hx).fiberIso.hom (AddCommGrpCat.of ℚ))
    (emptyConstantsIso Z).hom (fibreConstantsIso π x).hom (fiberMor_comp_fibreConstantsIso P x hx) q u

end ParabolicFibreBaseChangeEmpty

end HodgeLean.Foundations.Library.SheafLocalSystem
