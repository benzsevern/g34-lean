module

public import HodgeLean.Foundations.Library.HigherDirectImage.IsotypicHomDefs
public import HodgeLean.Foundations.Library.HigherDirectImage.FlasquePushforward
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ProperBaseChangeAtAPoint
public import HodgeLean.Ported.Stacks.StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise
public import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Abelian.Exact

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

universe u

theorem isotypicHom_exact_aux {K G : Type u} [Field K] [Group G] [Finite G]
    [NeZero (Nat.card G : K)] (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    (S : ShortComplex (ModuleCat.{u} (MonoidAlgebra K G))) (hS : S.Exact) :
    (S.map (isotypicHom (MonoidAlgebra K G) V)).Exact := by
  haveI : Module.Projective (MonoidAlgebra K G) V :=
    Module.projective_of_isSemisimpleRing (MonoidAlgebra K G) V
  exact (hS.map (preadditiveCoyonedaObj (ModuleCat.of (MonoidAlgebra K G) V))).map
    (forget₂ _ AddCommGrpCat.{u})

/-- The pushforward of sheaves and the sectionwise σ-multiplicity commute on the nose: both are
computed on sections over `f⁻¹ U`. -/
def isotypicHom_pushforward_aux {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙ isotypicHomSheaf R V Y ≅
      isotypicHomSheaf R V X ⋙ Stacks.Topology.pushforwardSheafFunctor f :=
  Iso.refl _

/-- The sectionwise `Hom_R(V, –)` preserves finite limits: limits of sheaves are computed on
presheaves, where `Hom_R(V, –)` acts objectwise and preserves limits. -/
theorem isotypicHomSheaf_preservesFiniteLimits_step (R : Type u) [Ring R] (V : Type u)
    [AddCommGroup V] [Module R V] (X : TopCat.{u}) :
    PreservesFiniteLimits (isotypicHomSheaf R V X) := by
  constructor
  intro K _ _
  haveI : PreservesLimitsOfShape K (isotypicHomSheaf R V X ⋙
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    show PreservesLimitsOfShape K
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
        (Functor.whiskeringRight _ _ _).obj (isotypicHom R V)) from inferInstance
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- For a finitely generated projective `V`, the sectionwise `Hom_R(V, –)` sends epimorphisms of
sheaves (locally surjective maps) to locally surjective maps: the images of finitely many
generators lift on a common neighbourhood, and projectivity lifts the whole map. -/
theorem isotypicHomSheaf_map_epi_step (R : Type u) [Ring R] (V : Type u) [AddCommGroup V]
    [Module R V] [Module.Finite R V] [Module.Projective R V] (X : TopCat.{u})
    {P Q : TopCat.Sheaf (ModuleCat.{u} R) X} (f : P ⟶ Q) [Epi f] :
    Epi ((isotypicHomSheaf R V X).map f) := by
  have hf : TopCat.Presheaf.IsLocallySurjective f.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hf
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hxU
  let t' : ModuleCat.of R V ⟶ Q.obj.obj (op U) := t
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := V)
  choose W hWU hsex hxW using fun v : V => hf U (t' v) x hxU
  choose s hs using hsex
  let W0 : Opens X := ⟨(U : Set X) ∩ ⋂ v ∈ S, (W v : Set X),
    U.isOpen.inter (isOpen_biInter_finset fun v _ => (W v).isOpen)⟩
  have hW0U : W0 ≤ U := fun y hy => hy.1
  have hW0 : ∀ v ∈ S, W0 ≤ W v := fun v hv y hy => Set.mem_iInter₂.mp hy.2 v hv
  have hxW0 : x ∈ W0 := ⟨hxU, Set.mem_iInter₂.mpr fun v _ => hxW v⟩
  have key : ∀ v (hv : v ∈ S), f.hom.app (op W0)
      (TopCat.Presheaf.restrictOpen (F := P.obj) (s v) W0 (hW0 v hv)) =
      TopCat.Presheaf.restrictOpen (F := Q.obj) (t' v) W0 hW0U := by
    intro v hv
    rw [TopCat.Presheaf.map_restrict, hs v, TopCat.Presheaf.restrict_restrict]
  let g : P.obj.obj (op W0) →ₗ[R] Q.obj.obj (op W0) := (f.hom.app (op W0)).hom
  let t0 : V →ₗ[R] Q.obj.obj (op W0) := (Q.obj.map (homOfLE hW0U).op).hom ∘ₗ t'.hom
  have hrange : LinearMap.range t0 ≤ LinearMap.range g := by
    rw [LinearMap.range_eq_map, ← hS, Submodule.map_span_le]
    intro v hv
    exact LinearMap.mem_range.mpr ⟨_, key v hv⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g.rangeRestrict
    (t0.codRestrict (LinearMap.range g) fun v => hrange (LinearMap.mem_range_self t0 v))
    g.surjective_rangeRestrict
  refine ⟨W0, hW0U, ⟨(ModuleCat.ofHom h : ModuleCat.of R V ⟶ P.obj.obj (op W0)), ?_⟩, hxW0⟩
  show ModuleCat.ofHom h ≫ f.hom.app (op W0) = t' ≫ Q.obj.map (homOfLE hW0U).op
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact congrArg Subtype.val (LinearMap.congr_fun hh v)

theorem isotypicHomSheaf_preservesHomology_aux (R : Type u) [Ring R] (V : Type u)
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V] (X : TopCat.{u}) :
    (isotypicHomSheaf R V X).PreservesHomology := by
  haveI := isotypicHomSheaf_preservesFiniteLimits_step R V X
  haveI : (isotypicHomSheaf R V X).PreservesEpimorphisms :=
    ⟨fun {_ _} f _ => isotypicHomSheaf_map_epi_step R V X f⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- For a projective `V`, the sectionwise `Hom_R(V, –)` of a flasque sheaf of `R`-modules is
flasque: a map `V → I(U')` lifts along the surjective restriction `I(U) → I(U')`. -/
theorem isFlasque_isotypicHomSheaf_of_isFlasque (R : Type u) [Ring R] (V : Type u)
    [AddCommGroup V] [Module R V] [Module.Projective R V] {X : TopCat.{u}}
    (I : TopCat.Sheaf (ModuleCat.{u} R) X) (hI : I.IsFlasque) :
    ((isotypicHomSheaf R V X).obj I).IsFlasque where
  epi {U W} i := by
    have hs : Function.Surjective (I.obj.map i) :=
      (ModuleCat.epi_iff_surjective _).1 (hI.epi i)
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun φ => ?_
    let φ' : ModuleCat.of R V ⟶ I.obj.obj W := φ
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (I.obj.map i).hom φ'.hom hs
    refine ⟨(ModuleCat.ofHom h : ModuleCat.of R V ⟶ I.obj.obj U), ?_⟩
    show ModuleCat.ofHom h ≫ I.obj.map i = φ'
    exact ModuleCat.hom_ext hh

theorem isotypicHomSheaf_isZero_higherDirectImage_free_aux {X Y : TopCat.{u}} (f : X ⟶ Y)
    (R : Type u) [Ring R] (n : ℕ) (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] (p : ℕ)
    (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived p).obj
      ((isotypicHomSheaf R (Fin n → R) X).obj I)) :=
  isZero_rightDerived_pushforward_of_isFlasque f _
    (isFlasque_isotypicHomSheaf_of_isFlasque R (Fin n → R) I (isFlasque_moduleSheaf_of_injective I)) p hp

theorem isotypicHomSheaf_isZero_higherDirectImage_aux {X Y : TopCat.{u}} (f : X ⟶ Y)
    (R : Type u) [Ring R] (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Projective R V] (I : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective I] (p : ℕ)
    (hp : 0 < p) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived p).obj
      ((isotypicHomSheaf R V X).obj I)) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R V
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let ηπ : isotypicHom R V ⟶ isotypicHom R (Fin n → R) :=
    preadditiveCoyoneda.map (ModuleCat.ofHom π).op
  let ηs : isotypicHom R (Fin n → R) ⟶ isotypicHom R V :=
    preadditiveCoyoneda.map (ModuleCat.ofHom s).op
  have hη : ηπ ≫ ηs = 𝟙 _ := by
    simp only [ηπ, ηs]
    rw [← Functor.map_comp, ← op_comp, ← ModuleCat.ofHom_comp, hs, ModuleCat.ofHom_id, op_id,
      CategoryTheory.Functor.map_id]
  let a : (isotypicHomSheaf R V X).obj I ⟶ (isotypicHomSheaf R (Fin n → R) X).obj I :=
    (sheafCompose_map (Opens.grothendieckTopology X) ηπ).app I
  let b : (isotypicHomSheaf R (Fin n → R) X).obj I ⟶ (isotypicHomSheaf R V X).obj I :=
    (sheafCompose_map (Opens.grothendieckTopology X) ηs).app I
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b]
    rw [← NatTrans.comp_app, ← sheafCompose_comp, hη, sheafCompose_id]
    rfl
  have hY := isotypicHomSheaf_isZero_higherDirectImage_free_aux f R n I p hp
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  let Rp := (Stacks.Topology.pushforwardSheafFunctor f).rightDerived p
  calc 𝟙 (Rp.obj ((isotypicHomSheaf R V X).obj I)) = Rp.map (a ≫ b) := by rw [hab, Rp.map_id]
    _ = Rp.map a ≫ Rp.map b := Rp.map_comp a b
    _ = Rp.map a ≫ 0 := by rw [hY.eq_of_src (Rp.map b) 0]
    _ = 0 := Limits.comp_zero

attribute [local instance] HasDerivedCategory.standard in
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso in
/-- **The σ-multiplicity commutes with higher direct images, as data.** The isomorphism
`Hom_R(V, R^q f_* F) ≅ R^q f_* Hom_R(V, F)` behind `isotypicHom_higherDirectImage`: the exact
outer functor (`Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso`), the on-the-nose
commutation with `f_*` (`isotypicHom_pushforward_aux`), then Leray for the composite
(`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`), acyclicity on injectives by
`isotypicHomSheaf_isZero_higherDirectImage_aux`. -/
def isotypicHomHigherDirectImageIso {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (q : ℕ) :
    (isotypicHomSheaf R V Y).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).rightDerived q).obj F) ≅
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((isotypicHomSheaf R V X).obj F) :=
  haveI := isotypicHomSheaf_preservesHomology_aux R V X
  haveI := isotypicHomSheaf_preservesHomology_aux R V Y
  haveI : PreservesFiniteLimits (isotypicHomSheaf R V X) :=
    (isotypicHomSheaf R V X).preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits (isotypicHomSheaf R V X) :=
    (isotypicHomSheaf R V X).preservesFiniteColimits_of_preservesHomology
  have hFG : ∀ I : TopCat.Sheaf (ModuleCat.{u} R) X, Injective I →
      (Stacks.Topology.pushforwardSheafFunctor f).rightAcyclic
        ((isotypicHomSheaf R V X).obj I) := fun I _ =>
    (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ _).2
      (fun p hp => isotypicHomSheaf_isZero_higherDirectImage_aux f R V I p hp)
  Stacks.Cohomology.ProperBaseChange.rightDerivedCompObjIso
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f) (isotypicHomSheaf R V Y) F q ≪≫
    (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso (isotypicHom_pushforward_aux f R V) q).app F ≪≫
    Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso _ _ hFG F
      ((isotypicHomSheaf R V X).rightAcyclic_of_exact F) q

theorem isotypicHom_higherDirectImage_aux {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [Ring R]
    (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (q : ℕ) :
    Nonempty ((isotypicHomSheaf R V Y).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).rightDerived q).obj F) ≅
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q).obj
        ((isotypicHomSheaf R V X).obj F)) :=
  ⟨isotypicHomHigherDirectImageIso f R V F q⟩

end HodgeLean.Foundations.Library.HigherDirectImage
