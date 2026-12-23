module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
import all HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

@[expose] public section

/-!
# The tube map of a higher direct image and its germ law

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` is the cohomology of the fibre, with the local
system structure of `R¹π̄_*(j_*L′)` taken as standard). Contents: the tube map `H^q(π⁻¹W, A) → Γ(W, R^qπ_*A)` and its
germ law. Sources: The Stacks Project (2026 online edition), Tag 09V5 (proper base change,
`ProperBaseChangeAbelian.lean`; checked against source) and Tag 01E4 (the higher direct image is the sheaf associated
to `V ↦ H^q(f⁻¹V, A)`; citation not checked against the text).

Let `f : X ⟶ Y` be a continuous map, `A` an abelian sheaf on `X` and `W ⊆ Y` open. Cohomology of the tube `f⁻¹W` is
the right derived functor of `A ↦ Γ(f⁻¹W, A) = Γ(W, f_*A)`, and the higher direct images are the right derived functors
of `f_*`. Both are computed by one injective resolution `A → I^•`: `H^q(f⁻¹W, A) = H^q(Γ(W, f_*I^•))` and
`R^qf_*A = H^q(f_*I^•)`. Since `Γ(W, -)` preserves kernels, a cocycle of `Γ(W, f_*I^•)` is a section of the cocycle
sheaf of `f_*I^•`, and its class is a section of the cohomology sheaf over `W`. This is the tube map
`tubeMap f W q A : H^q(f⁻¹W, A) ⟶ Γ(W, R^qf_*A)` (Stacks 01E4's comparison, in derived-functor form). It is assembled
from a general statement on short complexes:

* `homologyComparison G S : H(G S) ⟶ G(H S)` for a functor `G` that preserves finite limits, and
  `homologyComparison_comp_mapHomologyIso_inv`: followed by a natural transformation `α : G ⟶ H` to an exact functor,
  it is `H(α_S)` read through `H(H S) ≅ H(H S)` (Mathlib's `mapHomologyIso`);
* `rightDerivedComparison F G n X : R^n(F ⋙ G)(X) ⟶ G(R^nF(X))`, the same on the injective resolution that Mathlib's
  `Functor.rightDerived` uses, and `rightDerivedComparison_comp_postcompose`: followed by `α` and the ported
  `rightDerivedPostcomposeIso` it is `R^n(F α)`.

**The germ law** (`tubeMap_germ`, `tubeMap_germ_sheafH`): for `y ∈ W`, the germ at `y` of the tube map, followed by
F1's proper base change at `y` (`ProperBaseChange.higherDirectImageStalkIso`, resp. `higherDirectImageStalkIsoSheafH`),
is the right derived functor of the restriction of sections from the tube to the fibre
(`tubeRestriction f W y hy : Γ(f⁻¹W, -) ⟶ Γ(f⁻¹(y), (-)|_{f⁻¹(y)})`, which in degree zero restricts a section to the
fibre, `tubeRestriction_app_apply`), followed by F1's own identification of the derived functors of the fibre
sections (`tubeFibreRestriction`). So proper base change is compatible with the tube maps: this is the functorial form
used over charts and for local constancy.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeTube

universe u

section ShortComplexComparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- For a functor `G` preserving finite limits, the cycles of `S.map G` map to `G` of the cycles of `S` (the kernel of
`G(g)` is `G` of the kernel of `g`).
Source: Mathlib `CategoryTheory.Limits.KernelFork.mapIsLimit`, `ShortComplex.cyclesIsKernel`. -/
def cyclesComparison (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] (S : ShortComplex C) :
    (S.map G).cycles ⟶ G.obj S.cycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel G).lift
    (KernelFork.ofι (S.map G).iCycles (S.map G).iCycles_g)

/-- `cyclesComparison` lies over the inclusions of the cycles.
Source: Mathlib `CategoryTheory.Limits.Fork.IsLimit.lift_ι`. -/
@[reassoc]
theorem cyclesComparison_comp_iCycles (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (S : ShortComplex C) : cyclesComparison G S ≫ G.map S.iCycles = (S.map G).iCycles :=
  Fork.IsLimit.lift_ι _

/-- `cyclesComparison` is compatible with the maps from `X₁` to the cycles.
Source: Mathlib `CategoryTheory.Limits.Fork.IsLimit.hom_ext`, `ShortComplex.toCycles_i`. -/
theorem toCycles_cyclesComparison (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (S : ShortComplex C) : (S.map G).toCycles ≫ cyclesComparison G S = G.map S.toCycles := by
  refine Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ S.cyclesIsKernel G) ?_
  change ((S.map G).toCycles ≫ cyclesComparison G S) ≫ G.map S.iCycles =
    G.map S.toCycles ≫ G.map S.iCycles
  rw [Category.assoc, cyclesComparison_comp_iCycles, ShortComplex.toCycles_i, ← G.map_comp,
    ShortComplex.toCycles_i]
  rfl

/-- **The comparison `H(G S) ⟶ G(H S)`** for a functor `G` preserving finite limits: the class of a cycle of `G S`
goes to `G` of the projection onto the homology of its image in `G` of the cycles of `S`.
Source: Mathlib `ShortComplex.descHomology`; Weibel, *An Introduction to Homological Algebra*, CUP 1994, §2.1 and
§5.8 (left exact functors and the edge maps; citation not checked against the text). -/
def homologyComparison (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] (S : ShortComplex C) :
    (S.map G).homology ⟶ G.obj S.homology :=
  (S.map G).descHomology (cyclesComparison G S ≫ G.map S.homologyπ) (by
    rw [← Category.assoc, toCycles_cyclesComparison, ← G.map_comp,
      ShortComplex.toCycles_comp_homologyπ, G.map_zero])

/-- `homologyComparison` on the class of a cycle.
Source: Mathlib `ShortComplex.π_descHomology`. -/
@[reassoc]
theorem homologyπ_homologyComparison (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (S : ShortComplex C) :
    (S.map G).homologyπ ≫ homologyComparison G S = cyclesComparison G S ≫ G.map S.homologyπ :=
  ShortComplex.π_descHomology _ _ _

/-- For an exact functor `H`, `H` of the projection onto the homology is the projection onto the homology of `S.map H`,
through Mathlib's identifications of cycles and homology.
Source: Mathlib `ShortComplex.LeftHomologyData.mapHomologyIso_eq`,
`ShortComplex.LeftHomologyData.mapCyclesIso_eq`, `ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom`. -/
theorem map_homologyπ_comp_mapHomologyIso_inv (H : C ⥤ D) [H.Additive] [H.PreservesHomology]
    (S : ShortComplex C) :
    H.map S.homologyπ ≫ (S.mapHomologyIso H).inv = (S.mapCyclesIso H).inv ≫ (S.map H).homologyπ := by
  rw [S.leftHomologyData.mapHomologyIso_eq H, S.leftHomologyData.mapCyclesIso_eq H]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
  rw [← H.map_comp_assoc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, H.map_comp_assoc]
  exact congrArg (H.map S.leftHomologyData.cyclesIso.hom ≫ ·)
    (S.leftHomologyData.map H).π_comp_homologyIso_inv

/-- `cyclesComparison` followed by a natural transformation to an exact functor is the map of cycles it induces.
Source: Mathlib `ShortComplex.cyclesMap_i`, `ShortComplex.mapCyclesIso_hom_iCycles`. -/
@[reassoc]
theorem cyclesComparison_comp_app (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] (H : C ⥤ D)
    [H.Additive] [H.PreservesHomology] (α : G ⟶ H) (S : ShortComplex C) :
    cyclesComparison G S ≫ α.app S.cycles ≫ (S.mapCyclesIso H).inv =
      ShortComplex.cyclesMap (S.mapNatTrans α) := by
  rw [← cancel_mono (S.map H).iCycles, ShortComplex.cyclesMap_i, Category.assoc, Category.assoc,
    ← S.mapCyclesIso_hom_iCycles H, Iso.inv_hom_id_assoc, ← α.naturality,
    cyclesComparison_comp_iCycles_assoc]
  rfl

/-- **`homologyComparison` and exact functors.** Followed by a natural transformation `α : G ⟶ H` to an exact functor,
`homologyComparison G S` is the map `H(α_S) : H(G S) ⟶ H(H S)` read through `H(H S) ≅ H(H S)`.
Source: Mathlib `ShortComplex.homologyπ_naturality`; `homologyπ_homologyComparison`,
`map_homologyπ_comp_mapHomologyIso_inv`, `cyclesComparison_comp_app`. -/
theorem homologyComparison_comp_mapHomologyIso_inv (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (H : C ⥤ D) [H.Additive] [H.PreservesHomology] (α : G ⟶ H) (S : ShortComplex C) :
    homologyComparison G S ≫ α.app S.homology ≫ (S.mapHomologyIso H).inv =
      ShortComplex.homologyMap (S.mapNatTrans α) := by
  rw [← cancel_epi (S.map G).homologyπ, ShortComplex.homologyπ_naturality,
    homologyπ_homologyComparison_assoc, α.naturality_assoc, map_homologyπ_comp_mapHomologyIso_inv,
    cyclesComparison_comp_app_assoc]

end ShortComplexComparison

section RightDerived

variable {A B E : Type*} [Category* A] [Category* B] [Category* E] [Abelian A] [Abelian B] [Abelian E]
  [HasInjectiveResolutions A]

/-- **The comparison `R^n(F ⋙ G)(X) ⟶ G(R^nF(X))`** for a functor `G` preserving finite limits: `homologyComparison`
on `F` of the injective resolution of `X` that Mathlib's `Functor.rightDerived` uses.
Source: Mathlib `CategoryTheory.Functor.rightDerived`, `CategoryTheory.injectiveResolutions`;
`homologyComparison`. -/
def rightDerivedComparison (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (n : ℕ) (X : A) : ((F ⋙ G).rightDerived n).obj X ⟶ G.obj ((F.rightDerived n).obj X) := by
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory HomotopyCategory.homologyFunctor
  exact homologyComparison G
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((injectiveResolutions A).obj X).as).sc n)

/-- **`rightDerivedComparison` and exact functors.** Followed by a natural transformation `α : G ⟶ H` to an exact
functor and the ported identification `R^nF ⋙ H ≅ R^n(F ⋙ H)`, `rightDerivedComparison F G n X` is the component at
`X` of `R^n(F α) : R^n(F ⋙ G) ⟶ R^n(F ⋙ H)`.
Source: ported Stacks `Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso` (The Stacks Project,
Tag 01E4, its supporting homological algebra); `homologyComparison_comp_mapHomologyIso_inv`. -/
theorem rightDerivedComparison_comp_postcompose (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] (H : B ⥤ E) [H.Additive] [H.PreservesHomology] (α : G ⟶ H) (n : ℕ) (X : A) :
    rightDerivedComparison F G n X ≫ α.app ((F.rightDerived n).obj X) ≫
        ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := F) H n).app X).hom =
      (NatTrans.rightDerived (Functor.whiskerLeft F α) n).app X := by
  unfold rightDerivedComparison Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
  dsimp [NatTrans.rightDerived, NatTrans.rightDerivedToHomotopyCategory]
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((injectiveResolutions A).obj X).as
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  simp only [Functor.comp_obj]
  unfold HomotopyCategory.homologyFunctor
  change homologyComparison G (K.sc n) ≫ α.app (K.sc n).homology ≫ ((K.sc n).mapHomologyIso H).inv =
    ShortComplex.homologyMap ((K.sc n).mapNatTrans α)
  exact homologyComparison_comp_mapHomologyIso_inv G H α (K.sc n)

end RightDerived

section Tube

open Stacks.Topology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Sections over an open `W ⊆ Y`, as a functor of abelian sheaves on `Y`.
Source: Mathlib `CategoryTheory.sheafToPresheaf`, `CategoryTheory.evaluation`. -/
abbrev sectionsOver (W : Opens Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⋙
    (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op W)

/-- The germ at a point `y ∈ W`, as a natural transformation from sections over `W` to the stalk at `y`.
Source: Mathlib `TopCat.Presheaf.germ`, `TopCat.Presheaf.stalkFunctor_map_germ`. -/
def germNat (W : Opens Y) (y : Y) (hy : y ∈ W) : sectionsOver W ⟶ sheafStalkFunctor y where
  app G := TopCat.Presheaf.germ ((sheafToPresheaf _ _).obj G) W y hy
  naturality _ _ φ :=
    (TopCat.Presheaf.stalkFunctor_map_germ W y hy ((sheafToPresheaf _ _).map φ)).symm

/-- **The tube map** `H^q(f⁻¹W, A) ⟶ Γ(W, R^qf_*A)`: the cohomology of the tube `f⁻¹W` is the right derived functor of
`Γ(W, f_*(-)) = Γ(f⁻¹W, -)`, and a class goes to the section of the cohomology sheaf of `f_*I^•` that its cocycle
defines. Source: The Stacks Project (2026 online edition), Tag 01E4 (the higher direct image is the sheaf associated
to `V ↦ H^q(f⁻¹V, A)`, and the tube map is the map to the sheafification; citation not checked against the text);
`rightDerivedComparison`. -/
def tubeMap (W : Opens Y) (q : ℕ) (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((pushforwardSheafFunctor f ⋙ sectionsOver W).rightDerived q).obj A ⟶
      (sectionsOver W).obj (((pushforwardSheafFunctor f).rightDerived q).obj A) :=
  rightDerivedComparison (pushforwardSheafFunctor f) (sectionsOver W) q A

/-- **Restriction from the tube to the fibre**, `Γ(f⁻¹W, -) ⟶ Γ(f⁻¹(y), (-)|_{f⁻¹(y)})` for `y ∈ W`: the germ at `y`
followed by F1's degree-zero comparison `(f_*A)_y ⟶ Γ(f⁻¹(y), A|_{f⁻¹(y)})`.
Source: ported Weil `TopologicalSpace.ProperBaseChange.stalkToFiberSections` (The Stacks Project, Tag 09V5, degree
zero; checked against source in F1's port); `germNat`. -/
def tubeRestriction (W : Opens Y) (y : Y) (hy : y ∈ W) :
    pushforwardSheafFunctor f ⋙ sectionsOver W ⟶ ProperBaseChange.fiberSectionsFunctor f y :=
  Functor.whiskerLeft (pushforwardSheafFunctor f) (germNat W y hy) ≫
    ProperBaseChange.stalkToFiberSections f y

/-- In degree zero, `tubeRestriction` restricts a section over the tube to the fibre.
Source: ported Stacks `Stacks.Topology.fiberStalkSectionsMap_germ` (The Stacks Project, Tag 09V5, degree zero). -/
theorem tubeRestriction_app_apply (W : Opens Y) (y : Y) (hy : y ∈ W)
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (s : ToType ((sectionsOver W).obj ((pushforwardSheafFunctor f).obj A))) :
    (tubeRestriction f W y hy).app A s =
      ambientSection (Stacks.subsetInclusion X ((f.hom : X → Y) ⁻¹' ({y} : Set Y))) A
        (top_le_map_openNhdsSet ((preimageNeighborhoodFunctor f y).obj (op ⟨W, hy⟩)).unop) s :=
  fiberStalkSectionsMap_germ f y A W hy s

/-- **The germ law of the tube map, in derived form.** For `y ∈ W`, the germ at `y` of the tube map followed by the
first two steps of F1's proper base change at `y` (stalks commute with `R^qf_*`, then the degree-zero comparison) is
the right derived functor of `tubeRestriction`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (proper base change; F1's
`ProperBaseChange.higherDirectImageStalkIso`, checked against source in F1's port);
`rightDerivedComparison_comp_postcompose`; Mathlib `CategoryTheory.NatTrans.rightDerived_comp`. -/
theorem tubeMap_germ_rightDerived (W : Opens Y) (y : Y) (hy : y ∈ W)
    (hclosed : IsClosedMap (f.hom : X → Y)) (hcompact : IsCompact (ProperBaseChange.fiber f y))
    (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ)
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    tubeMap f W q A ≫ (germNat W y hy).app _ ≫
        ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
          (F := pushforwardSheafFunctor f) (sheafStalkFunctor y) q).app A).hom ≫
        ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
          (ProperBaseChange.stalkIsoFiberSections y hclosed hcompact hsep) q).app A).hom =
      (NatTrans.rightDerived (tubeRestriction f W y hy) q).app A := by
  rw [tubeRestriction, NatTrans.rightDerived_comp, NatTrans.comp_app,
    ← rightDerivedComparison_comp_postcompose (pushforwardSheafFunctor f) (sectionsOver W)
      (sheafStalkFunctor y) (germNat W y hy) q A]
  simp only [Category.assoc]
  rfl

/-- **The germ law of the tube map, with F1's proper base change at `y`.**
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIso`;
checked against source in F1's port); `tubeMap_germ_rightDerived`. -/
@[reassoc]
theorem tubeMap_germ (W : Opens Y) (y : Y) (hy : y ∈ W)
    (hclosed : IsClosedMap (f.hom : X → Y)) (hcompact : IsCompact (ProperBaseChange.fiber f y))
    (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ)
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    tubeMap f W q A ≫ (germNat W y hy).app _ ≫
        (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q A).hom =
      (NatTrans.rightDerived (tubeRestriction f W y hy) q).app A ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
          (restrictionFunctor X (ProperBaseChange.fiber f y))
          (sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
          (fun I _ ↦ ProperBaseChange.rightAcyclic_sections_restriction_of_injective y hcompact hsep I) A
          (Functor.rightAcyclic_of_exact _ A) q).hom := by
  rw [← tubeMap_germ_rightDerived f W y hy hclosed hcompact hsep q A]
  simp only [ProperBaseChange.higherDirectImageStalkIso, Iso.trans_hom, Category.assoc]

/-- **Restriction from the tube to the fibre, in cohomology**: `H^q(f⁻¹W, A) ⟶ H^q(f⁻¹(y), A|_{f⁻¹(y)})` for `y ∈ W`,
the right derived functor of `tubeRestriction` read through F1's identifications of the derived functors of the fibre
sections with `Sheaf.H`.
Source: ported Weil `TopologicalSpace.ProperBaseChange.sheafHIsoRightDerivedSections`, ported Stacks
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` (The Stacks Project, Tag 015M; checked against source in
F1's port); `tubeRestriction`. -/
def tubeFibreRestriction (W : Opens Y) (y : Y) (hy : y ∈ W) (hf : IsProperMap (f.hom : X → Y))
    (hsep : IsSeparatedMap (f.hom : X → Y))
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{u})]
    (q : ℕ) (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((pushforwardSheafFunctor f ⋙ sectionsOver W).rightDerived q).obj A ⟶
      AddCommGrpCat.of (Sheaf.H.{u} ((restrictionFunctor X (ProperBaseChange.fiber f y)).obj A) q) :=
  (NatTrans.rightDerived (tubeRestriction f W y hy) q).app A ≫
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
      (restrictionFunctor X (ProperBaseChange.fiber f y))
      (sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
      (fun I _ ↦ ProperBaseChange.rightAcyclic_sections_restriction_of_injective y
        (hf.isCompact_preimage isCompact_singleton) hsep I) A
      (Functor.rightAcyclic_of_exact _ A) q).hom ≫
    (ProperBaseChange.sheafHIsoRightDerivedSections _ _ q).inv

/-- **The germ law of the tube map**: for a proper separated map and `y ∈ W`, F1's proper base
change at `y` (`higherDirectImageStalkIsoSheafH`) sends the germ at `y` of the tube map to the restriction from the
tube to the fibre; equivalently, the germ is `higherDirectImageStalkIsoSheafH⁻¹` of that restriction.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's
`ProperBaseChange.higherDirectImageStalkIsoSheafH`; checked against source in F1's port); `tubeMap_germ`. -/
theorem tubeMap_germ_sheafH (W : Opens Y) (y : Y) (hy : y ∈ W) (hf : IsProperMap (f.hom : X → Y))
    (hsep : IsSeparatedMap (f.hom : X → Y))
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{u})]
    (q : ℕ) (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    tubeMap f W q A ≫ (germNat W y hy).app _ ≫
        (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q A).hom =
      tubeFibreRestriction f W y hy hf hsep q A := by
  simp only [ProperBaseChange.higherDirectImageStalkIsoSheafH, Iso.trans_hom, Iso.symm_hom,
    tubeFibreRestriction]
  exact tubeMap_germ_assoc f W y hy hf.isClosedMap (hf.isCompact_preimage isCompact_singleton) hsep q A _

/-- `tubeMap_germ_sheafH` on elements: the germ at `y` of the tube map of a class `c` is the inverse of F1's proper base
change at `y` applied to the restriction of `c` to the fibre.
Source: `tubeMap_germ_sheafH`. -/
theorem tubeMap_germ_sheafH_apply (W : Opens Y) (y : Y) (hy : y ∈ W) (hf : IsProperMap (f.hom : X → Y))
    (hsep : IsSeparatedMap (f.hom : X → Y))
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{u})]
    (q : ℕ) (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (c : ToType (((pushforwardSheafFunctor f ⋙ sectionsOver W).rightDerived q).obj A)) :
    (germNat W y hy).app _ (tubeMap f W q A c) =
      (ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q A).inv
        (tubeFibreRestriction f W y hy hf hsep q A c) := by
  rw [← tubeMap_germ_sheafH f W y hy hf hsep q A]
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]

end Tube

end HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeTube
