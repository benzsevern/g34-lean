module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneExtension
public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomologyDefs

@[expose] public section

/-!
# Pullback of an extension class of a local system (piece (1) of the inflation map of unit C9)

For a rational local system `L` on `B`, a continuous map `f : B' → B` and a short exact sequence
of abelian sheaves `0 → L → M → ℤ_B → 0` on `B`, the pulled-back class
`L.sheafH1Comap f [M] ∈ H¹(B', f^*L)` vanishes exactly when the comparison map
`f⁻¹ L → f^*L` (the adjoint of `toAbSheafComapHom f`) extends along `f⁻¹ L → f⁻¹ M`.
This is the form in which Grothendieck's torsor argument uses the kernel of pullback to a
covering: such an extension `r : p⁻¹ M → p^*L` on `E` moved by the deck group gives a cocycle.

Route: `sheafH1Comap` is `Ext.mapExactFunctor` along `f⁻¹`, then precomposition with the
isomorphism `ℤ_{B'} ≅ f⁻¹ ℤ_B` and postcomposition with the comparison; `mapExactFunctor_extClass`
turns the first step into the class of the image sequence, the isomorphism does not change
vanishing, and `ExtOneExtension.extClass_comp_mk₀_eq_zero_iff` handles the last step.
General sheaf cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits Abelian TopologicalSpace
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneComap

open HodgeLean.Foundations.Program

universe u

section General

variable {X Y : TopCat.{0}}

/-- **Pullback of an extension class, pushed along a map, vanishes iff the map extends.** For a
continuous map `f : X → Y`, a short exact sequence `0 → F → M → ℤ_Y → 0` of abelian sheaves on `Y`
and a morphism `v : f⁻¹ F → G` of abelian sheaves on `X`, the class `v_* f^*[M] ∈ H¹(X, G)` vanishes
exactly when `v` extends along `f⁻¹ F → f⁻¹ M`. Source: Mac Lane, *Homology*, Grundlehren 114
(1963), ch. III, §3, Thm. 3.4 (citation not checked against the text); Iversen, *Cohomology of
Sheaves* (1986), ch. II, §5 (inverse image on cohomology via an exact functor; citation not checked
against the text); Mathlib `Abelian.Ext.mapExactFunctor_extClass`. -/
theorem cohomologyPullback_extClass_comp_eq_zero_iff (f : X ⟶ Y)
    {F M : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (v : (sheafPullback f).obj F ⟶ G) (i : F ⟶ M)
    (q : M ⟶ (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    (w : i ≫ q = 0) (hS : (ShortComplex.mk i q w).ShortExact) :
    Sheaf.H.map v 1 (TopCat.SheafCohomology.cohomologyPullback f F 1 hS.extClass) = 0 ↔
      ∃ r : (sheafPullback f).obj M ⟶ G, (sheafPullback f).map i ≫ r = v := by
  have : (sheafPullback f).PreservesZeroMorphisms :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesZeroMorphisms _
  have : PreservesFiniteLimits (sheafPullback f) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits _
  have : PreservesFiniteColimits (sheafPullback f) :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits _
  have : (sheafPullback f).Additive :=
    Stacks.Cohomology.AbelianColimit.sheafPullback_additive _
  have hF := hS.map_of_exact (sheafPullback f)
  let e := (TopCat.SheafCohomology.constantSheafIsoPullback f).app
    (AddCommGrpCat.of (ULift.{0} ℤ))
  have key₁ : Sheaf.H.map v 1 (TopCat.SheafCohomology.cohomologyPullback f F 1 hS.extClass) =
      ((Ext.mk₀ e.hom).comp (hS.extClass.mapExactFunctor (sheafPullback f))
        (zero_add 1)).comp (Ext.mk₀ v) (add_zero 1) := rfl
  have key₂ : hS.extClass.mapExactFunctor (sheafPullback f) = hF.extClass :=
    Ext.mapExactFunctor_extClass _ hS
  have key : Sheaf.H.map v 1 (TopCat.SheafCohomology.cohomologyPullback f F 1 hS.extClass) =
      (Ext.mk₀ e.hom).comp (hF.extClass.comp (Ext.mk₀ v) (add_zero 1)) (zero_add 1) := by
    rw [key₁, key₂]
    exact Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) rfl
  rw [key]
  refine Iff.trans ?_ (ExtOneExtension.extClass_comp_mk₀_eq_zero_iff hF v)
  constructor
  · intro h
    have h' := congrArg (fun y ↦ (Ext.mk₀ e.inv).comp y (zero_add 1)) h
    simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h'
  · intro h
    rw [h, Ext.comp_zero]

/-- **The degree-one edge map of the Leray spectral sequence is injective.** For a continuous map
`f : X → Y` and an abelian sheaf `G` on `X`, the map `H¹(Y, f_* G) → H¹(X, G)` (pullback to
`H¹(X, f⁻¹ f_* G)`, then the counit `f⁻¹ f_* G → G`) is injective. Route: a class is the class of an
extension `0 → f_* G → M → ℤ_Y → 0` (`ExtOneExtension.exists_shortExact_extClass_eq`); if its image
vanishes, the counit extends to `r : f⁻¹ M → G` (`cohomologyPullback_extClass_comp_eq_zero_iff`),
the adjoint of `r` is a retraction of `f_* G → M`, and the extension splits
(`ExtOneExtension.extClass_eq_zero_iff`). Source: Godement, *Topologie algébrique et théorie des
faisceaux* (1958), ch. II, §4.17, Thm. 4.17.1 (the Leray spectral sequence and its exact sequence of
low degrees `0 → H¹(Y, f_* G) → H¹(X, G) → H⁰(Y, R¹f_* G)`; citation not checked against the text);
Hartshorne, *Algebraic Geometry*, GTM 52 (1977), ch. III, Ex. 8.1 (citation not checked against the
text). -/
theorem cohomologyPullback_counit_injective (f : X ⟶ Y)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Function.Injective
      ((Sheaf.H.map ((TopCat.SheafCohomology.pullbackAdjunction f).counit.app G) 1).comp
        (TopCat.SheafCohomology.cohomologyPullback f
          ((TopCat.SheafCohomology.sheafPushforward f).obj G) 1)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨M, i, q, w, hS, rfl⟩ := ExtOneExtension.exists_shortExact_extClass_eq c
  obtain ⟨r, hr⟩ := (cohomologyPullback_extClass_comp_eq_zero_iff f _ i q w hS).1 hc
  rw [ExtOneExtension.extClass_eq_zero_iff]
  have hret : i ≫ (TopCat.SheafCohomology.pullbackAdjunction f).homEquiv _ _ r = 𝟙 _ := by
    rw [← Adjunction.homEquiv_naturality_left, hr, Adjunction.homEquiv_unit,
      Adjunction.right_triangle_components]
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction _ hS.exact _ hret hS.epi_g⟩

/-- **Kernel of pullback through a pushforward embedding is the image of the connecting map.** For a
continuous map `f : X → Y`, abelian sheaves `F` on `Y` and `G` on `X`, and a short exact sequence
`0 → F → f_* G → Q → 0` whose first map is `j`, a class `c ∈ H¹(Y, F)` is killed by `v_* f^*` for
the adjoint `v : f⁻¹ F → G` of `j` exactly when it is the image of a global section of `Q` under the
connecting map `δ : H⁰(Y, Q) → H¹(Y, F)`. Route: `v_* f^* = edge ∘ j_*` (naturality of
`cohomologyPullback` and `v = f⁻¹ j ≫ counit`), the edge map is injective
(`cohomologyPullback_counit_injective`), and `ker j_* = range δ` by the long exact sequence. Source:
Godement, *Topologie algébrique et théorie des faisceaux* (1958), ch. II, §4.17, Thm. 4.17.1
(citation not checked against the text); Mathlib `CategoryTheory.Sheaf.H.longSequence_exact₁`. -/
theorem cohomologyPullback_adjoint_eq_zero_iff_mem_range_δ (f : X ⟶ Y)
    {F Q : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (j : F ⟶ (TopCat.SheafCohomology.sheafPushforward f).obj G)
    (π : (TopCat.SheafCohomology.sheafPushforward f).obj G ⟶ Q) (w : j ≫ π = 0)
    (hS : (ShortComplex.mk j π w).ShortExact) (c : Sheaf.H.{0} F 1) :
    Sheaf.H.map (((TopCat.SheafCohomology.pullbackAdjunction f).homEquiv _ _).symm j) 1
        (TopCat.SheafCohomology.cohomologyPullback f F 1 c) = 0 ↔
      c ∈ (Sheaf.H.δ hS 0 1 rfl).range := by
  have hedge : Sheaf.H.map (((TopCat.SheafCohomology.pullbackAdjunction f).homEquiv _ _).symm j) 1
        (TopCat.SheafCohomology.cohomologyPullback f F 1 c) =
      ((Sheaf.H.map ((TopCat.SheafCohomology.pullbackAdjunction f).counit.app G) 1).comp
        (TopCat.SheafCohomology.cohomologyPullback f
          ((TopCat.SheafCohomology.sheafPushforward f).obj G) 1)) (Sheaf.H.map j 1 c) := by
    rw [AddMonoidHom.comp_apply, TopCat.SheafCohomology.cohomologyPullback_map,
      ← Sheaf.H.map_comp_apply, Adjunction.homEquiv_counit]
  rw [hedge, (injective_iff_map_eq_zero' _).1 (cohomologyPullback_counit_injective f G)]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Sheaf.H.longSequence_exact₁ hS c h (zero_add 1)
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    show ((x.comp hS.extClass (zero_add 1)).comp (Ext.mk₀ j) (add_zero 1)) = 0
    rw [Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) rfl]
    have h0 : hS.extClass.comp (Ext.mk₀ (ShortComplex.mk j π w).f) (add_zero 1) = 0 :=
      hS.extClass_comp
    exact (congrArg (fun y ↦ x.comp y (zero_add 1)) h0).trans (Ext.comp_zero _ _ _ _ _)

end General

/-- **Pullback of an extension class of a local system vanishes iff the comparison extends.** For a
short exact sequence `0 → L → M → ℤ_B → 0` of abelian sheaves on `B` and `f : B' → B`,
`L.sheafH1Comap f [M] = 0` exactly when the comparison `f⁻¹ L → f^*L` factors through
`f⁻¹ L → f⁻¹ M`. Source: Mac Lane, *Homology*, Grundlehren 114 (1963), ch. III, §3, Thm. 3.4
(citation not checked against the text); `cohomologyPullback_extClass_comp_eq_zero_iff`. -/
theorem sheafH1Comap_extClass_eq_zero_iff {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] (L : d1_LocalSystem B) (f : C(B', B))
    {M : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}}
    (i : L.toAbSheaf ⟶ M)
    (q : M ⟶ (constantSheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (w : i ≫ q = 0) (hS : (ShortComplex.mk i q w).ShortExact) :
    L.sheafH1Comap f hS.extClass = 0 ↔
      ∃ r : (sheafPullback (TopCat.ofHom f)).obj M ⟶ (L.pullback f).toAbSheaf,
        (sheafPullback (TopCat.ofHom f)).map i ≫ r =
          ((TopCat.SheafCohomology.pullbackAdjunction (TopCat.ofHom f)).homEquiv _ _).symm
            (L.toAbSheafComapHom f) :=
  cohomologyPullback_extClass_comp_eq_zero_iff (TopCat.ofHom f) _ i q w hS

/-- **Kernel of pullback of `H¹` of a local system is the image of a connecting map.** For
`f : B' → B` and a short exact sequence `0 → L → f_*((f^*L)) → Q → 0` whose first map is
`toAbSheafComapHom f`, `L.sheafH1Comap f c = 0` exactly when `c` is the image of a global section of
`Q` under the connecting map. Source: Godement, *Topologie algébrique et théorie des faisceaux*
(1958), ch. II, §4.17, Thm. 4.17.1 (citation not checked against the text);
`cohomologyPullback_adjoint_eq_zero_iff_mem_range_δ`. -/
theorem sheafH1Comap_eq_zero_iff_mem_range_δ {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] (L : d1_LocalSystem B) (f : C(B', B))
    {Q : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}}
    (π : (TopCat.SheafCohomology.sheafPushforward (TopCat.ofHom f)).obj (L.pullback f).toAbSheaf ⟶
      Q)
    (w : L.toAbSheafComapHom f ≫ π = 0)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom f) π w).ShortExact)
    (c : Sheaf.H.{0} L.toAbSheaf 1) :
    L.sheafH1Comap f c = 0 ↔ c ∈ (Sheaf.H.δ hS 0 1 rfl).range :=
  cohomologyPullback_adjoint_eq_zero_iff_mem_range_δ (TopCat.ofHom f) _ π w hS c

/-- **Pulling back flat sections along a surjection is injective.** For a surjective continuous
`f : B' → B`, the morphism `L.toAbSheafComapHom f : L → f_*(f^*L)` of abelian sheaves is a
monomorphism, so `0 → L → f_*(f^*L) → coker → 0` is short exact. Source: Kashiwara–Schapira,
*Sheaves on Manifolds*, Grundlehren 292 (1990), §2.3 (citation not checked against the text);
Mathlib `CategoryTheory.Sheaf.Hom.mono_of_presheaf_mono`, `AddCommGrpCat.mono_iff_injective`. -/
theorem toAbSheafComapHom_mono {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (L : d1_LocalSystem B) (f : C(B', B)) (hf : Function.Surjective f) :
    Mono (L.toAbSheafComapHom f) := by
  have hU : ∀ U, Mono ((L.toAbSheafComapHom f).hom.app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro s t hst
    apply Subtype.ext
    funext x
    obtain ⟨xv, hxU⟩ := x
    obtain ⟨y, rfl⟩ := hf xv
    exact congrArg (fun r ↦ r.1 ⟨y, hxU⟩) hst
  have : Mono (L.toAbSheafComapHom f).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

/-- The short exact sequence `0 → L → f_*(f^*L) → coker → 0` of a surjective map `f`.
Source: `toAbSheafComapHom_mono`; Mathlib `ShortComplex.exact_cokernel`. -/
theorem toAbSheafComapHom_shortExact {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (L : d1_LocalSystem B) (f : C(B', B)) (hf : Function.Surjective f) :
    (ShortComplex.mk (L.toAbSheafComapHom f) (cokernel.π (L.toAbSheafComapHom f))
      (cokernel.condition _)).ShortExact :=
  have := toAbSheafComapHom_mono L f hf
  { exact := ShortComplex.exact_cokernel _ }

end HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneComap
