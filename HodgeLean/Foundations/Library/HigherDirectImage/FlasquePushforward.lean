/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Stacks, https://github.com/AxiomMath/Stacks
Commit: c496df0d9beea9deaeabcea8492605f9a0a2313b
File: StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/InjectiveSheavesRestrictOnto.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.HigherDirectImageStalk
public import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import HodgeLean.Ported.Stacks.StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise

/-!
# Injective sheaves of modules are flasque, and flasque sheaves are acyclic for `f_*`

Two general facts used by unit C7 of the Leray chain C (the free case of
`isotypicHomSheaf_isZero_higherDirectImage_free`):

* `isFlasque_moduleSheaf_of_injective`: an injective object of `TopCat.Sheaf (ModuleCat R) X`, for a ring `R`,
  has surjective restriction maps. This is the constant-ring analogue of the ported
  `Stacks.Topology.isFlasque_toSheaf_of_injective`, which is stated for `SheafOfModules` over a
  sheaf of rings; the argument is the same (maps out of the sheaf of sections supported in `U'`,
  [Stacks, Tag 01EA]) and is copied from the ported abelian version
  `Stacks.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective`, with
  submodules in place of subgroups.
* `isZero_rightDerived_pushforward_of_isFlasque`: a flasque abelian sheaf has vanishing higher
  direct images along any continuous map. Flasque sheaves form a class adapted to `f_*`, by the
  same resolving-class argument as the ported
  `Stacks.Cohomology.FlasqueAbelian.rightAcyclic_abSections_of_isFlasque`, applied section by
  section over `f⁻¹ V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

universe u

namespace ModuleSheafRestriction

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- Restricting twice in `(Opens X)ᵒᵖ` agrees with restricting along any single map with
the same source and target, because the hom-sets are subsingletons. -/
theorem map_comp_eq (M : TopCat.Presheaf (ModuleCat.{u} R) X)
    {V W Z : (Opens X)ᵒᵖ} (f : V ⟶ W) (g : W ⟶ Z) (h : V ⟶ Z) (s : M.obj V) :
    M.map g (M.map f s) = M.map h s :=
  (Functor.map_comp_apply M f g s).symm.trans
    (congrArg (fun k => M.map k s) (Subsingleton.elim _ _))

/-- Restricting twice along inclusions of opens is restricting along the composite. -/
theorem restrict_comp (M : TopCat.Sheaf (ModuleCat.{u} R) X)
    {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (s : M.obj.obj (op C)) :
    M.obj.map (homOfLE hAB).op (M.obj.map (homOfLE hBC).op s) =
      M.obj.map (homOfLE (hAB.trans hBC)).op s :=
  map_comp_eq M.obj _ _ _ s

/-- Sections over `V` locally zero outside `U` form a submodule.
Source: Stacks Project, Tag 01EA (proof: the extension by zero `j_!(I|_U)`); copied from the
ported `Stacks.Cohomology.InjectiveRestriction.Abelian.supportedSubgroup`. -/
def supportedSubmodule (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U V : Opens X) :
    Submodule R (M.obj.obj (op V)) where
  carrier := {s | ∀ x ∈ V, x ∉ U → ∃ (W : Opens X) (hWV : W ≤ V),
    x ∈ W ∧ M.obj.map (homOfLE hWV).op s = 0}
  zero_mem' := by
    intro x hx _
    exact ⟨V, le_rfl, hx, map_zero _⟩
  add_mem' := by
    intro s t hs ht x hx hxU
    obtain ⟨W, hW, hxW, hsW⟩ := hs x hx hxU
    obtain ⟨Z, hZ, hxZ, htZ⟩ := ht x hx hxU
    refine ⟨W ⊓ Z, inf_le_left.trans hW, ⟨hxW, hxZ⟩, ?_⟩
    rw [map_add, ← restrict_comp M inf_le_left hW,
      ← restrict_comp M inf_le_right hZ, hsW, htZ, map_zero, map_zero, add_zero]
  smul_mem' := by
    intro r s hs x hx hxU
    obtain ⟨W, hW, hxW, hsW⟩ := hs x hx hxU
    refine ⟨W, hW, hxW, ?_⟩
    change (M.obj.map (homOfLE hW).op).hom (r • s) = 0
    rw [map_smul]
    change r • (M.obj.map (homOfLE hW).op) s = 0
    rw [hsW, smul_zero]

/-- Restriction carries sections locally zero outside `U` to sections locally zero
outside `U`. -/
theorem supportedSubmodule_map (M : TopCat.Sheaf (ModuleCat.{u} R) X)
    (U : Opens X) {V W : (Opens X)ᵒᵖ} (f : V ⟶ W)
    {s : M.obj.obj V} (hs : s ∈ supportedSubmodule M U V.unop) :
    M.obj.map f s ∈ supportedSubmodule M U W.unop := by
  intro x hx hxU
  obtain ⟨Z, hZ, hxZ, hsZ⟩ := hs x (leOfHom f.unop hx) hxU
  refine ⟨Z ⊓ W.unop, inf_le_right, ⟨hxZ, hx⟩, ?_⟩
  rw [← Functor.map_comp_apply]
  have he : f ≫ (homOfLE (show Z ⊓ W.unop ≤ W.unop from inf_le_right)).op =
      (homOfLE hZ).op ≫ (homOfLE (show Z ⊓ W.unop ≤ Z from inf_le_left)).op :=
    Subsingleton.elim _ _
  rw [he, Functor.map_comp_apply, hsZ, map_zero]

/-- The subfunctor of sections locally zero outside `U`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.supportedSubfunctor`. -/
def supportedSubfunctor (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    Subfunctor (M.obj ⋙ forget (ModuleCat.{u} R)) where
  obj V := {s | s ∈ supportedSubmodule M U V.unop}
  map f _ hs := supportedSubmodule_map M U f hs

/-- The presheaf of sections locally zero outside `U`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.supportedPresheaf`. -/
def supportedPresheaf (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    TopCat.Presheaf (ModuleCat.{u} R) X where
  obj V := ModuleCat.of R (supportedSubmodule M U V.unop)
  map f := ModuleCat.ofHom ((M.obj.map f).hom.restrict
    fun _ hs => supportedSubmodule_map M U f hs)
  map_id V := by
    ext s
    change M.obj.map (𝟙 V) s.1 = s.1
    rw [M.obj.map_id]
    rfl
  map_comp f g := by
    ext s
    change M.obj.map (f ≫ g) s.1 = M.obj.map g (M.obj.map f s.1)
    exact Functor.map_comp_apply M.obj f g s.1

/-- The sheaf of sections locally zero outside `U`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.supportedSheaf`. -/
def supportedSheaf (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X where
  obj := supportedPresheaf M U
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{u} R))
    rw [isSheaf_iff_isSheaf_of_type]
    change Presieve.IsSheaf _ (supportedSubfunctor M U).toFunctor
    rw [(supportedSubfunctor M U).isSheaf_iff
      ((isSheaf_iff_isSheaf_of_type _ _).mp
        (GrothendieckTopology.HasSheafCompose.isSheaf _ M.property))]
    intro V s hs x hx hxU
    obtain ⟨W, f, hf, hxW⟩ := hs x hx
    obtain ⟨Z, hZ, hxZ, hsZ⟩ := hf x hxW hxU
    refine ⟨Z, hZ.trans (leOfHom f), hxZ, ?_⟩
    change M.obj.map (homOfLE hZ).op (M.obj.map f.op s) = 0 at hsZ
    exact (map_comp_eq M.obj f.op (homOfLE hZ).op _ s).symm.trans hsZ

/-- The inclusion of the sheaf of sections locally zero outside `U` into `M`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.supportedSheafι`. -/
def supportedSheafι (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    supportedSheaf M U ⟶ M :=
  ⟨{ app V := ModuleCat.ofHom (supportedSubmodule M U V.unop).subtype }⟩

/-- Two sections of a type-valued sheaf on opens that agree locally everywhere are equal. -/
theorem eq_of_locally_eq {F : (Opens X)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (Opens.grothendieckTopology X) F) {V : Opens X} (s t : F.obj (op V))
    (h : ∀ x ∈ V, ∃ (W : Opens X) (hWV : W ≤ V),
      x ∈ W ∧ F.map (homOfLE hWV).op s = F.map (homOfLE hWV).op t) : s = t := by
  choose W hW hxW heq using fun x : V => h x.1 x.2
  apply (hF.isSheafFor (.ofArrows W fun x => homOfLE (hW x)) ?_).isSeparatedFor.ext
  · rintro _ _ ⟨x⟩
    exact heq x
  · intro x hx
    exact ⟨W ⟨x, hx⟩, homOfLE (hW _), Sieve.ofArrows_mk _ _ _, hxW _⟩

/-- A section of a sheaf of modules that vanishes locally everywhere is zero. -/
theorem eq_zero_of_locally_zero (M : TopCat.Sheaf (ModuleCat.{u} R) X)
    {V : Opens X} (s : M.obj.obj (op V))
    (hs : ∀ x ∈ V, ∃ (W : Opens X) (hWV : W ≤ V),
      x ∈ W ∧ M.obj.map (homOfLE hWV).op s = 0) : s = 0 :=
  eq_of_locally_eq (F := M.obj ⋙ forget (ModuleCat.{u} R))
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (GrothendieckTopology.HasSheafCompose.isSheaf _ M.property)) s 0 fun x hx => by
    obtain ⟨W, hWV, hxW, h⟩ := hs x hx
    exact ⟨W, hWV, hxW, h.trans (map_zero (M.obj.map (homOfLE hWV).op).hom).symm⟩

/-- The direct image along the inclusion of an open subset of the restriction of `M`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.directImageRestriction`. -/
abbrev directImageRestriction (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X :=
  ((Over.star U).sheafPushforwardContinuous (ModuleCat.{u} R)
    (Opens.grothendieckTopology X) ((Opens.grothendieckTopology X).over U)).obj (M.over U)

/-- The canonical map from `M` to the direct image of its restriction to `U`.
Source: Stacks Project, Tag 01EA (proof); copied from the ported
`Stacks.Cohomology.InjectiveRestriction.Abelian.toDirectImageRestriction`. -/
def toDirectImageRestriction (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    M ⟶ directImageRestriction M U :=
  ⟨{ app V := M.obj.map prod.snd.op
     naturality V W f := by
       ext s
       exact (map_comp_eq M.obj f (prod.snd : U ⨯ W.unop ⟶ W.unop).op
           (f ≫ (prod.snd : U ⨯ W.unop ⟶ W.unop).op) s).trans
         (map_comp_eq M.obj (prod.snd : U ⨯ V.unop ⟶ V.unop).op
           (((Over.star U).map f.unop).left).op
           (f ≫ (prod.snd : U ⨯ W.unop ⟶ W.unop).op) s).symm }⟩

/-- The sheaf of sections locally zero outside `U` includes monomorphically into the direct
image of the restriction to `U`. -/
theorem supportedSheaf_toDirectImageRestriction_mono
    (M : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) :
    Mono (supportedSheafι M U ≫ toDirectImageRestriction M U) := by
  apply (sheafToPresheaf _ _).mono_of_mono_map
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro V
  apply ConcreteCategory.mono_of_injective
  apply (injective_iff_map_eq_zero _).2
  intro s hs
  apply Subtype.ext
  apply eq_zero_of_locally_zero M s.val
  intro x hx
  by_cases hxU : x ∈ U
  · let f : U ⊓ V.unop ⟶ U ⨯ V.unop :=
      prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right)
    refine ⟨U ⊓ V.unop, inf_le_right, ⟨hxU, hx⟩, ?_⟩
    change M.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op s.val = 0 at hs
    exact (map_comp_eq M.obj (prod.snd : U ⨯ V.unop ⟶ V.unop).op f.op _ s.val).symm.trans
      (by rw [hs, map_zero])
  · exact s.property x hx hxU

end ModuleSheafRestriction

open ModuleSheafRestriction in
/-- **An injective sheaf of modules over a ring has surjective restriction maps.** The section
`y` over `U'` is a section of the sheaf of sections supported in `U'`; that sheaf embeds in the
direct image of the restriction to `U'`, where `y` extends to `U`, and injectivity of `I` extends
the inclusion along this embedding.
Source: The Stacks Project, Tag 01EA (Lemma: an injective sheaf of modules is flasque; ported as
`Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective`); R. Hartshorne,
Algebraic Geometry, GTM 52 (1977), Ch. III, Lemma 2.4 (citation not checked against the text). -/
theorem injective_moduleSheaf_restriction_surjective {X : TopCat.{u}} {R : Type u} [Ring R]
    (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] {U' U : Opens X} (h : U' ≤ U) :
    Function.Surjective (I.obj.map (homOfLE h).op) := by
  intro y
  let j := supportedSheafι I U' ≫ toDirectImageRestriction I U'
  have : Mono j := supportedSheaf_toDirectImageRestriction_mono I U'
  let k := Injective.factorThru (supportedSheafι I U') j
  let t : (directImageRestriction I U').obj.obj (op U) :=
    I.obj.map (prod.fst : U' ⨯ U ⟶ U').op y
  let y₀ : (supportedSheaf I U').obj.obj (op U') :=
    ⟨y, fun _ hx hxU => (hxU hx).elim⟩
  have ht : (directImageRestriction I U').obj.map (homOfLE h).op t =
      j.hom.app (op U') y₀ := by
    change I.obj.map (prod.map (𝟙 U') (homOfLE h)).op
      (I.obj.map (prod.fst : U' ⨯ U ⟶ U').op y) =
        I.obj.map (prod.snd : U' ⨯ U' ⟶ U').op y
    exact map_comp_eq I.obj _ _ _ y
  have hy := congrArg (fun f => f.hom.app (op U') y₀)
    (Injective.comp_factorThru (supportedSheafι I U') j)
  change k.hom.app (op U') (j.hom.app (op U') y₀) = y at hy
  refine ⟨k.hom.app (op U) t, ?_⟩
  change I.obj.map (homOfLE h).op (k.hom.app (op U) t) = y
  rw [← ConcreteCategory.comp_apply, ← k.hom.naturality, ConcreteCategory.comp_apply, ht]
  exact hy

/-- **An injective sheaf of modules over a ring is flasque.**
Source: The Stacks Project, Tag 01EA (Lemma: an injective sheaf of modules is flasque; ported as
`Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective`); R. Hartshorne,
Algebraic Geometry, GTM 52 (1977), Ch. III, Lemma 2.4 (citation not checked against the text). -/
theorem isFlasque_moduleSheaf_of_injective {X : TopCat.{u}} {R : Type u} [Ring R]
    (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] : I.IsFlasque where
  epi {V W} i := by
    have hi : I.obj.map i = I.obj.map (homOfLE (leOfHom i.unop)).op :=
      congrArg _ (Subsingleton.elim _ _)
    rw [hi]
    exact (ModuleCat.epi_iff_surjective _).2
      (injective_moduleSheaf_restriction_surjective I (leOfHom i.unop))

/-- **Flasque abelian sheaves form a class adapted to `f_*`:** every abelian sheaf embeds into
an injective, hence flasque, one; and for a short exact sequence with flasque first two terms,
the third is flasque and sections over every `f⁻¹ V` stay short exact.
Source: R. Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Exercise 1.16 (b), (c)
(citation not checked against the text); Mathlib `TopCat.Sheaf.IsFlasque.epi_of_shortExact` and
`TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂`. -/
theorem pushforward_adapted_of_isFlasque {X Y : TopCat.{u}} (f : X ⟶ Y)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact)
    (h₁ : S.X₁.IsFlasque) (h₂ : S.X₂.IsFlasque) :
    S.X₃.IsFlasque ∧ (S.map (Stacks.Topology.pushforwardSheafFunctor f)).ShortExact := by
  refine ⟨TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS, ?_⟩
  have hMap := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (Stacks.Topology.pushforwardSheafFunctor f)).mp inferInstance S hS
  refine { exact := hMap.1, mono_f := hMap.2, epi_g := ?_ }
  apply (sheafToPresheaf _ _).epi_of_epi_map
  refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
  intro V
  exact TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := (Opens.map f).obj V.unop) hS

attribute [local instance] HasDerivedCategory.standard in
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso in
/-- **A flasque abelian sheaf has vanishing higher direct images** along any continuous map: flasque
sheaves are adapted to `f_*` ([Stacks, Tag 05T8]), so a flasque sheaf is right acyclic for `f_*`,
and for the left exact `f_*` that is the vanishing of `R^p f_*` for `p > 0` ([Stacks, Tag 015C]).
Source: R. Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Corollary 8.2 (citation not
checked against the text); The Stacks Project, Tag 05T8 and Tag 015C (ported as
`CategoryTheory.Functor.le_rightAcyclic` and
`Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived`). -/
theorem isZero_rightDerived_pushforward_of_isFlasque {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hF : F.IsFlasque) (p : ℕ) (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived p).obj F) := by
  have hI₁ : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      ∃ H, ∃ (_ : TopCat.Sheaf.IsFlasque H), ∃ i : G ⟶ H, Mono i := by
    intro G
    obtain ⟨q⟩ := EnoughInjectives.presentation G
    let _ := q.injective
    refine ⟨q.J, ⟨fun {_ _} i => ?_⟩, q.f, q.mono⟩
    have hi : q.J.obj.map i = q.J.obj.map (homOfLE (leOfHom i.unop)).op :=
      congrArg _ (Subsingleton.elim _ _)
    rw [hi]
    exact (AddCommGrpCat.epi_iff_surjective _).2
      (Stacks.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective q.J
        (leOfHom i.unop))
  have hac := Functor.le_rightAcyclic (Stacks.Topology.pushforwardSheafFunctor f)
    (fun G : TopCat.Sheaf AddCommGrpCat.{u} X => TopCat.Sheaf.IsFlasque G) hI₁
    (fun S hS h₁ h₂ => pushforward_adapted_of_isFlasque f S hS h₁ h₂) F hF
  exact (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).1 hac p hp

end HodgeLean.Foundations.Library.HigherDirectImage
