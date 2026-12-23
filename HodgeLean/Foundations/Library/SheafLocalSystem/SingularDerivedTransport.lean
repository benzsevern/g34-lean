module

public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedSectionsDerivedMap
public import HodgeLean.Foundations.Library.Topology.RationalSheafDerivedComparison

/-!
# The comparison κ commutes with the derived transport along a homeomorphism (natcomp unit N4)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R^1 a_* K` at `b` is `H^1(C_b; K)`, compatibly with
transport and the deck action). C18 (`RationalSheafComparison`, `constants`, `pullbackConstantsIso`).

Main's choice-free transport `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo` of right derived global sections
along a homeomorphism `e : T ≅ Z`, read at the constant sheaves with C18's inverse-image identification
`pullbackConstantsIso e.inv`, is intertwined by κ (`RationalSheafDerivedComparison.singularToRightDerived`) with
singular pullback along `e⁻¹`:

* `derivedCohomologyMap_comp_map`: the ported pullback map on right derived sections at `φ ≫ f_*(ψ)` is the pullback
  map at `φ` followed by `R^pΓ(ψ)` (a lift of `φ` followed by a lift of `ψ` lifts the composite);
* `rightDerivedSectionsIsoOfHomeo_trans_hom`: the transport at `α ≪≫ β` is the transport at `α` followed by
  `R^qΓ(β)`;
* `rightDerivedSectionsIsoOfHomeo_constants_hom`: at the constants, the transport is the pullback map
  `derivedCohomologyMap e.inv (constantsFMap e.inv)` (unit N3b, then `derivedCohomologyMap_comp_map` and the
  adjunction identity `homEquiv g = unit ≫ f_*(g)`);
* `singularToRightDerived_homeo` (unit N4): the statement `SingularToRightDerivedHomeo`, from the
  previous item and unit N2 at `f := e.inv`.

No `Sheaf.H` and no per-space choice: the only choices are the structural ones of the ported constructions
(`InjectiveResolution.of`, `Classical.choose` of `derivedCohomologyMap`, each pinned by a uniqueness lemma).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Library.SheafLocalSystem.SingularDerivedTransport

universe u

/-- **Postcomposition with a map of target sheaves.** The pullback map on right derived sections at `φ ≫ f_*(ψ)`
is the pullback map at `φ` followed by `R^pΓ(U, ψ)`.
Source: ported `Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap`,
`Stacks.Cohomology.SpectralLimit.sectionsComplexMap_comp`; Mathlib
`CategoryTheory.InjectiveResolution.isoRightDerivedObj_inv_naturality`. -/
theorem derivedCohomologyMap_comp_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    {F F' : X.Sheaf AddCommGrpCat.{u}} {G : Y.Sheaf AddCommGrpCat.{u}}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) (ψ : F ⟶ F')
    (V : Opens Y) (U : Opens X) (h : U ≤ (Opens.map f).obj V) (p : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f
        (φ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ψ) V U h p =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f φ V U h p ≫
        ((Stacks.Cohomology.SpectralLimit.sections.{u, u} X U).rightDerived p).map ψ := by
  obtain ⟨ψ₁, hψ₁⟩ := Stacks.Cohomology.SpectralLimit.exists_lift f φ (InjectiveResolution.of G)
    (InjectiveResolution.of F)
  have hβ := InjectiveResolution.desc_commutes_zero ψ (InjectiveResolution.of F') (InjectiveResolution.of F)
  have hlift : (InjectiveResolution.of G).ι.f 0 ≫
      (ψ₁ ≫ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex _).map
        (InjectiveResolution.desc ψ (InjectiveResolution.of F') (InjectiveResolution.of F))).f 0 =
      (φ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ψ) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((InjectiveResolution.of F').ι.f 0) :=
    Stacks.Cohomology.SpectralLimit.comm_comp (𝟭 (X.Sheaf AddCommGrpCat.{u}))
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) ψ φ ((InjectiveResolution.of F').ι.f 0)
      ((InjectiveResolution.of F).ι.f 0) ((InjectiveResolution.of G).ι.f 0) (ψ₁.f 0)
      ((InjectiveResolution.desc ψ (InjectiveResolution.of F') (InjectiveResolution.of F)).f 0) hψ₁ hβ
  rw [← Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
      (⟨InjectiveResolution.of G, InjectiveResolution.of F', _, hlift, rfl⟩ :
        Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap f _ V U h p _),
    ← Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
      (⟨InjectiveResolution.of G, InjectiveResolution.of F, ψ₁, hψ₁, rfl⟩ :
        Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap f φ V U h p _),
    Stacks.Cohomology.SpectralLimit.sectionsComplexMap_comp, HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]
  rw [InjectiveResolution.isoRightDerivedObj_inv_naturality ψ (InjectiveResolution.of F)
    (InjectiveResolution.of F') _ hβ (Stacks.Cohomology.SpectralLimit.sections.{u, u} X U) p]
  rfl

/-- `derivedCohomologyMap_comp_map` at the top opens, in the `Stacks.Topology.sectionsFunctor` spelling of global
sections.
Source: `derivedCohomologyMap_comp_map`. -/
theorem derivedCohomologyMap_comp_map_top {X Y : TopCat.{0}} (f : X ⟶ Y)
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F) (ψ : F ⟶ F') (p : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f
        (φ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map ψ) ⊤ ⊤ le_top p =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f φ ⊤ ⊤ le_top p ≫
        ((Stacks.Topology.sectionsFunctor X).rightDerived p).map ψ :=
  derivedCohomologyMap_comp_map f φ ψ ⊤ ⊤ le_top p

/-- **The transport at a composite coefficient isomorphism.** Along `e : T ≅ Z`, the transport at `α ≪≫ β` is the
transport at `α` followed by `R^qΓ(Z, β)`.
Source: `RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfHomeoEq` (unit N3b); Mathlib
`CategoryTheory.Functor.map_comp`. -/
theorem rightDerivedSectionsIsoOfHomeo_trans_hom {T Z : TopCat.{0}} (e : T ≅ Z)
    (M : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    {N N' : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}}
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj M ≅ N) (β : N ≅ N') (q : ℕ) :
    (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N' (α ≪≫ β) q).hom =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N α q).hom ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map β.hom := by
  rw [RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfHomeoEq T Z e M N' (α ≪≫ β) q,
    RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfHomeoEq T Z e M N α q, Iso.trans_hom,
    CategoryTheory.Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- **The transport at the constants is the pullback map.** Along `e : T ≅ Z`, with C18's identification
`e⁻¹^* ℚ_T ≅ ℚ_Z`, the derived transport is `derivedCohomologyMap e.inv (constantsFMap e.inv)` on right derived
global sections.
Source: `RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfHomeoEq` (unit N3b),
`derivedCohomologyMap_comp_map_top`; Mathlib `CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem rightDerivedSectionsIsoOfHomeo_constants_hom {T Z : TopCat.{0}} (e : T ≅ Z) (q : ℕ) :
    (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
        (HodgeLean.Topology.RationalSheafComparison.constants T)
        (HodgeLean.Topology.RationalSheafComparison.constants Z)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q).hom =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e.inv (constantsFMap e.inv) ⊤ ⊤ le_top q := by
  refine (RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfHomeoEq T Z e _ _
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q).trans ?_
  refine (derivedCohomologyMap_comp_map_top e.inv
    ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app
      (HodgeLean.Topology.RationalSheafComparison.constants T))
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)).hom q).symm.trans ?_
  exact congrArg (fun φ => Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e.inv φ ⊤ ⊤ le_top q)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} e.inv).homEquiv_unit _ _
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)).hom).symm

/-- **Unit N4 (statement)**: κ commutes with the derived transport along a homeomorphism `e : T ≅ Z`, read at the
constant sheaves with C18's `pullbackConstantsIso e.inv`, and singular pullback along `e⁻¹`. Source: Bredon,
Sheaf Theory, second edition (1997), §III.1 (naturality of the singular comparison), citation not checked against
the text; `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`. -/
def SingularToRightDerivedHomeo : Prop :=
  ∀ (T Z : TopCat.{0}) (e : T ≅ Z) (hT : LocContr T) (hZ : LocContr Z) (n : ℕ) (v : Cohomology ℚ T n),
    (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
        (HodgeLean.Topology.RationalSheafComparison.constants T)
        (HodgeLean.Topology.RationalSheafComparison.constants Z)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) n).hom
        (singularToRightDerived T hT n v) =
      singularToRightDerived Z hZ n (cohomologyMap ℚ n e.inv v)

/-- **Unit N4.** κ commutes with the derived transport along every homeomorphism of locally contractible spaces. Source:
Bredon, Sheaf Theory, second edition (1997), §III.1, citation not checked against the text;
`rightDerivedSectionsIsoOfHomeo_constants_hom`; `RationalSheafDerivedComparison.singularToRightDerived_naturality` (unit
N2). -/
theorem singularToRightDerived_homeo : SingularToRightDerivedHomeo := by
  intro T Z e hT hZ n v
  rw [rightDerivedSectionsIsoOfHomeo_constants_hom e n]
  exact singularToRightDerived_naturality Z T hZ hT e.inv n v

end HodgeLean.Foundations.Library.SheafLocalSystem.SingularDerivedTransport

end
