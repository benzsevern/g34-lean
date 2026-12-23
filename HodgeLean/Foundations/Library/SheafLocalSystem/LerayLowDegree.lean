/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Weil, https://github.com/AxiomMath/Weil
Commit: 27cdb2049be62ee2911429b47f54774078450e32
File: Weil/Topology/Sheaves/Cohomology/HomotopyInvariance.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.SheafLocalSystem.PushforwardEdgeMap
public import HodgeLean.Foundations.Library.RationalHomologyManifold.SheafImageLocalLifting

@[expose] public section

/-!
# Low-degree Leray for `H¹`: the range of the edge map and local vanishing of classes

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 (the Leray spectral sequence for
`R¹a_*K`), read through DW1 (arXiv:math/0310139v2) §1.3: Prop. 1.1 (ii) (the map
`H¹_p(U, 𝒱) → H¹(U, 𝒱)` is injective, with image described locally) and the proof of Lemma 1.2
(a class restricts to zero on a smaller disc around each puncture).
Paper silent; standard source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §5 and
ch. III (the exact sequence of low degree of the Leray spectral sequence, local vanishing of
cohomology classes in positive degree; citation not checked against the text).

For a continuous map `f : X ⟶ Y` and an abelian sheaf `G` on `X`:

* `pushforwardCohomologyMap_one_mem_range_iff` (F-A of unit C10): a class `c ∈ H¹(X, G)` lies in
  the image of the edge map `H¹(Y, f_* G) → H¹(X, G)` exactly when every point of `Y` has an open
  neighbourhood `V` such that `c` restricts to zero on `f⁻¹ V`;
* `sheafH_one_exists_opens_eq_zero` (F-B of unit C10): every class of `H¹(X, G)` restricts to zero
  on some open neighbourhood of any given point.

Route. An injective presentation `0 → G → I → Q → 0` writes `c` as the image of a global section
`s` of `Q` under the connecting map. The restriction of `c` to an open `W` vanishes exactly when
`s|_W` lifts to `I(W)` (`cohomologyPullback_δ_eq_zero_iff`, `exists_lift_of_restrict`,
`exists_restrict_of_lift`); for the inclusion `ι` of `W`, the unit `F ⟶ ι_* ι⁻¹ F` is bijective on
sections over `W` because `ι⁻¹` and restriction are both left adjoint to `ι_*`
(`unit_app_bijective`). F-B then follows from local surjectivity of `I → Q`. F-A uses the
presentation `0 → f_* G → f_* I → Im → 0` of `PushforwardEdgeMap.pushforwardCohomologyMap_one_injective`:
sections of the image sheaf lift locally, and a section of `f_* Q` that lifts locally to `f_* I`
maps to zero in the cokernel of `f_* I → f_* Q` by separatedness, so it factors through `Im`.

Consumer: the range half of `ParabolicProofs.sheafH1_pushforward_restrict_injective_range_aux`.
General sheaf cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open TopCat.SheafCohomology
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace HodgeLean.Foundations.Library.SheafLocalSystem.LerayLowDegree

open HodgeLean.Foundations.Library.SheafLocalSystem

/-- The inclusion of an open subset `V` of a space `X`, as a morphism of topological spaces.
Source: Mathlib `TopologicalSpace.Opens.inclusion'` (the same map). -/
def opensInclusion {X : TopCat.{0}} (V : Opens X) : TopCat.of ↥V ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of an open subset is an open embedding.
Source: Mathlib `IsOpen.isOpenEmbedding_subtypeVal`. -/
theorem opensInclusion_isOpenEmbedding {X : TopCat.{0}} (V : Opens X) :
    Topology.IsOpenEmbedding (opensInclusion V) :=
  V.isOpen.isOpenEmbedding_subtypeVal

/-! ### Sections -/

/-- A presheaf of abelian groups sends a morphism between two opens with the same underlying set
to a bijection.
Source: Mathlib `CategoryTheory.Functor.map_comp`, `CategoryTheory.Functor.map_id`. -/
theorem presheaf_map_bijective_of_ge {Z : TopCat.{0}} (P : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{0})
    {U V : Opens Z} (m : op V ⟶ op U) (h : V ≤ U) : Function.Bijective (P.map m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨P.map (homOfLE h).op, fun x => ?_, fun x => ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← P.map_comp,
      show m ≫ (homOfLE h).op = 𝟙 (op V) from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      P.map_id, ConcreteCategory.id_apply]
  · rw [← ConcreteCategory.comp_apply, ← P.map_comp,
      show (homOfLE h).op ≫ m = 𝟙 (op U) from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      P.map_id, ConcreteCategory.id_apply]

/-- An isomorphism of abelian sheaves is bijective on sections over every open.
Source: Mathlib `CategoryTheory.Iso.hom_inv_id`, `CategoryTheory.Iso.inv_hom_id`. -/
theorem sheafIso_app_bijective {Z : TopCat.{0}}
    {A B : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}} (e : A ≅ B)
    (U : (Opens Z)ᵒᵖ) : Function.Bijective (e.hom.hom.app U) := by
  refine Function.bijective_iff_has_inverse.2 ⟨e.inv.hom.app U, fun x => ?_, fun x => ?_⟩
  · exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) e.hom_inv_id) x
  · exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) e.inv_hom_id) x

/-- For the inclusion `ι` of an open subset `W`, the unit `F ⟶ ι_* ι⁻¹ F` of the inverse image
adjunction is bijective on sections over `W`. Route: `ι⁻¹` and restriction (precomposition with
`V ↦ ι(V)`) are both left adjoint to `ι_*`; the unit of the second is the restriction of `F` along
`ι(ι⁻¹ W) = W`. Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §4 (inverse image along an
open embedding is restriction; citation not checked against the text); Mathlib
`Adjunction.sheafPushforwardContinuous`, `IsOpenMap.adjunction`,
`Adjunction.unit_leftAdjointUniq_hom_app`. -/
theorem unit_app_bijective {X : TopCat.{0}} (W : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Function.Bijective (((pullbackAdjunction (opensInclusion W)).unit.app F).hom.app (op W)) := by
  have hf := opensInclusion_isOpenEmbedding W
  have := hf.functor_isContinuous
  have : (Opens.map (opensInclusion W)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of ↥W)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  let adj₂ : hf.functor.sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of ↥W)) (Opens.grothendieckTopology X) ⊣
      sheafPushforward (opensInclusion W) :=
    hf.isOpenMap.adjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{0})
      (Opens.grothendieckTopology (TopCat.of ↥W)) (Opens.grothendieckTopology X)
  let e := ((pullbackAdjunction (opensInclusion W)).leftAdjointUniq adj₂).app F
  have hcomp : ∀ a, e.hom.hom.app (op ((Opens.map (opensInclusion W)).obj W))
      (((pullbackAdjunction (opensInclusion W)).unit.app F).hom.app (op W) a) =
      (adj₂.unit.app F).hom.app (op W) a := fun a =>
    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op W))
      ((pullbackAdjunction (opensInclusion W)).unit_leftAdjointUniq_hom_app adj₂ F)) a
  have hW : W ≤ hf.functor.obj ((Opens.map (opensInclusion W)).obj W) :=
    fun x hx => ⟨⟨x, hx⟩, hx, rfl⟩
  have hr0 : Function.Bijective
      (((hf.isOpenMap.adjunction.op.whiskerLeft _).unit.app F.obj).app (op W)) := by
    rw [Adjunction.whiskerLeft_unit_app_app]
    exact presheaf_map_bijective_of_ge F.obj _ hW
  have hr : Function.Bijective ((adj₂.unit.app F).hom.app (op W)) := hr0
  have he := sheafIso_app_bijective e (op ((Opens.map (opensInclusion W)).obj W))
  refine ⟨fun a b hab => hr.1 ?_, fun y => ?_⟩
  · rw [← hcomp, ← hcomp, hab]
  · obtain ⟨a, ha⟩ := hr.2 (e.hom.hom.app _ y)
    exact ⟨a, he.1 ((hcomp a).trans ha)⟩

/-- The class in `H⁰(X, F)` of a morphism `φ : ℤ_X ⟶ F` corresponds to the global section given
by `φ` at `1`.
Source: Mathlib `CategoryTheory.Sheaf.H.equiv₀`, `CategoryTheory.Abelian.Ext.addEquiv₀`. -/
theorem equiv₀_mk₀ {X : TopCat.{0}} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) :
    Sheaf.H.equiv₀ F isTerminalTop (Ext.mk₀ φ : Sheaf.H.{0} F 0) =
      ((constantSheafAdjunction X).homEquiv _ _ φ) (ULift.up 1) := by
  have h : Ext.addEquiv₀ (Ext.mk₀ φ) = φ := Ext.addEquiv₀.apply_symm_apply φ
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, h]
  rfl

/-- The adjoint transpose of `ℤ_Z ≅ ι⁻¹ ℤ_X ⟶ ι⁻¹ F` is the transpose of `φ : ℤ_X ⟶ F` followed by
the unit `F ⟶ ι_* ι⁻¹ F` on global sections.
Source: F1 `TopCat.SheafCohomology.constantSheafIsoPullback_unit`; Mathlib
`CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem homEquiv_constantSheafIsoPullback {X Z : TopCat.{0}} (ι : Z ⟶ X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (φ : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) :
    (constantSheafAdjunction Z).homEquiv _ _
        ((constantSheafIsoPullback ι).hom.app (AddCommGrpCat.of (ULift.{0} ℤ)) ≫
          (sheafPullback ι).map φ) =
      (constantSheafAdjunction X).homEquiv _ _ φ ≫
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((pullbackAdjunction ι).unit.app F) := by
  have h : ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
        ((pullbackAdjunction ι).unit.app ((constantSheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)))) ≫
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((sheafPushforward ι).map ((sheafPullback ι).map φ)) =
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map φ ≫
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op ⊤)).map
          ((pullbackAdjunction ι).unit.app F) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (op ⊤)).map ((pullbackAdjunction ι).unit.naturality φ).symm
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    constantSheafIsoPullback_unit]
  exact (Category.assoc _ _ _).trans ((congrArg
    ((constantSheafAdjunction X).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)) ≫ ·) h).trans
      (Category.assoc _ _ _).symm)

/-- The pullback `H⁰(X, F) → H⁰(Z, ι⁻¹ F)` on global sections is the unit of the inverse image
adjunction at the top open.
Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §5 (citation not checked against the text);
`homEquiv_constantSheafIsoPullback`. -/
theorem equiv₀_cohomologyPullback {X Z : TopCat.{0}} (ι : Z ⟶ X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (x : Sheaf.H.{0} F 0) :
    Sheaf.H.equiv₀ _ isTerminalTop (cohomologyPullback ι F 0 x) =
      ((pullbackAdjunction ι).unit.app F).hom.app (op ⊤) (Sheaf.H.equiv₀ F isTerminalTop x) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [cohomologyPullback_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, equiv₀_mk₀, equiv₀_mk₀,
    homEquiv_constantSheafIsoPullback]
  exact ConcreteCategory.comp_apply _ _ _

/-- The edge map `H⁰(Y, f_* G) → H⁰(X, G)` is the identity on global sections. Source: Iversen,
*Cohomology of Sheaves* (1986), ch. II, §5 (citation not checked against the text); Mathlib
`CategoryTheory.Adjunction.right_triangle_components`. -/
theorem equiv₀_pushforwardCohomologyMap_zero {X Y : TopCat.{0}} (f : X ⟶ Y)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (z : Sheaf.H.{0} ((sheafPushforward f).obj G) 0) :
    Sheaf.H.equiv₀ G isTerminalTop (pushforwardCohomologyMap f G 0 z) =
      Sheaf.H.equiv₀ _ isTerminalTop z := by
  have h1 := Sheaf.H.equiv₀_naturality (hT := isTerminalTop)
    (f := (pullbackAdjunction f).counit.app G)
    (x := cohomologyPullback f ((sheafPushforward f).obj G) 0 z)
  have h2 := equiv₀_cohomologyPullback f ((sheafPushforward f).obj G) z
  have h3 := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op ⊤))
    ((pullbackAdjunction f).right_triangle_components G)) (Sheaf.H.equiv₀ _ isTerminalTop z)
  rw [pushforwardCohomologyMap_apply]
  exact h1.symm.trans ((congrArg (((pullbackAdjunction f).counit.app G).hom.app (op ⊤)) h2).trans h3)

/-! ### Vanishing of the restriction of a connecting image -/

/-- The pullback of the connecting image `δ x₃` of a short exact sequence vanishes exactly when the
pullback of `x₃` lifts along the pulled-back sequence. Source: Iversen, *Cohomology of Sheaves*
(1986), ch. II, §5 (inverse image is exact; citation not checked against the text); Mathlib
`Abelian.Ext.mapExactFunctor_extClass`, `Abelian.Ext.covariant_sequence_exact₃`. -/
theorem cohomologyPullback_δ_eq_zero_iff {X Z : TopCat.{0}} (ι : Z ⟶ X)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (x₃ : Sheaf.H.{0} S.X₃ 0) :
    cohomologyPullback ι S.X₁ 1 (x₃.comp hS.extClass (zero_add 1)) = 0 ↔
      ∃ x₂ : Sheaf.H.{0} ((sheafPullback ι).obj S.X₂) 0,
        Sheaf.H.map ((sheafPullback ι).map S.g) 0 x₂ = cohomologyPullback ι S.X₃ 0 x₃ := by
  have hF := hS.map_of_exact (sheafPullback ι)
  have key : cohomologyPullback ι S.X₁ 1 (x₃.comp hS.extClass (zero_add 1)) =
      (cohomologyPullback ι S.X₃ 0 x₃).comp hF.extClass (zero_add 1) := by
    rw [cohomologyPullback_apply, cohomologyPullback_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass]
    exact (Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega)).symm
  rw [key]
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hF _ (zero_add 1) h
    exact ⟨x₂, (Sheaf.H.map_apply _ x₂).trans hx₂⟩
  · rintro ⟨x₂, hx₂⟩
    rw [← hx₂, Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero]
    have h0 : (Ext.mk₀ ((sheafPullback ι).map S.g)).comp hF.extClass (zero_add 1) = 0 :=
      hF.comp_extClass
    rw [h0, Ext.comp_zero]

/-- If the restriction to an open `W` of the global section given by `x₃ ∈ H⁰(X, S.X₃)` lifts to
`S.X₂(W)`, then the pullback of `x₃` to `W` lifts along the pulled-back sequence. Source: Iversen,
*Cohomology of Sheaves* (1986), ch. II, §4 (citation not checked against the text); naturality of
the unit of the inverse image adjunction. -/
theorem exists_lift_of_restrict {X : TopCat.{0}} (W : Opens X)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (x₃ : Sheaf.H.{0} S.X₃ 0)
    (h : ∃ t : S.X₂.obj.obj (op W), S.g.hom.app (op W) t =
      S.X₃.obj.map (homOfLE le_top).op (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃)) :
    ∃ x₂ : Sheaf.H.{0} ((sheafPullback (opensInclusion W)).obj S.X₂) 0,
      Sheaf.H.map ((sheafPullback (opensInclusion W)).map S.g) 0 x₂ =
        cohomologyPullback (opensInclusion W) S.X₃ 0 x₃ := by
  obtain ⟨t, ht⟩ := h
  have hW : (Opens.map (opensInclusion W)).obj ⊤ ≤ (Opens.map (opensInclusion W)).obj W :=
    fun x _ => x.2
  have hR₂ := presheaf_map_bijective_of_ge ((sheafPullback (opensInclusion W)).obj S.X₂).obj
    ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op hW
  have hR₃ := presheaf_map_bijective_of_ge ((sheafPullback (opensInclusion W)).obj S.X₃).obj
    ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op hW
  obtain ⟨τ, hτ⟩ := hR₂.2 (((pullbackAdjunction (opensInclusion W)).unit.app S.X₂).hom.app
    (op W) t)
  obtain ⟨x₂, hx₂⟩ := (Sheaf.H.equiv₀ ((sheafPullback (opensInclusion W)).obj S.X₂)
    isTerminalTop).surjective τ
  refine ⟨x₂, ?_⟩
  apply (Sheaf.H.equiv₀ _ isTerminalTop).injective
  rw [← Sheaf.H.equiv₀_naturality, hx₂, equiv₀_cohomologyPullback]
  apply hR₃.1
  have n1 : ((sheafPullback (opensInclusion W)).map S.g).hom.app
        (op ((Opens.map (opensInclusion W)).obj W))
        (((sheafPullback (opensInclusion W)).obj S.X₂).obj.map
          ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op τ) =
      ((sheafPullback (opensInclusion W)).obj S.X₃).obj.map
        ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
        (((sheafPullback (opensInclusion W)).map S.g).hom.app (op ⊤) τ) :=
    ConcreteCategory.congr_hom (((sheafPullback (opensInclusion W)).map S.g).hom.naturality
      ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op) τ
  have n2 : ((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op W)
        (S.g.hom.app (op W) t) =
      ((sheafPullback (opensInclusion W)).map S.g).hom.app
        (op ((Opens.map (opensInclusion W)).obj W))
        (((pullbackAdjunction (opensInclusion W)).unit.app S.X₂).hom.app (op W) t) :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op W))
      ((pullbackAdjunction (opensInclusion W)).unit.naturality S.g)) t
  have n3 : ((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op W)
        (S.X₃.obj.map (homOfLE (le_top : W ≤ ⊤)).op (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃)) =
      ((sheafPullback (opensInclusion W)).obj S.X₃).obj.map
        ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
        (((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op ⊤)
          (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃)) :=
    ConcreteCategory.congr_hom (((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.naturality
      (homOfLE (le_top : W ≤ ⊤)).op) _
  refine n1.symm.trans ((congrArg (((sheafPullback (opensInclusion W)).map S.g).hom.app
    (op ((Opens.map (opensInclusion W)).obj W))) hτ).trans (n2.symm.trans ?_))
  exact (congrArg (((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op W)) ht).trans n3

/-- Conversely, if the pullback of `x₃ ∈ H⁰(X, S.X₃)` to an open `W` lifts along the pulled-back
sequence, then the restriction to `W` of the global section given by `x₃` lifts to `S.X₂(W)`.
Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §4 (citation not checked against the text);
`unit_app_bijective`. -/
theorem exists_restrict_of_lift {X : TopCat.{0}} (W : Opens X)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (x₃ : Sheaf.H.{0} S.X₃ 0)
    (h : ∃ x₂ : Sheaf.H.{0} ((sheafPullback (opensInclusion W)).obj S.X₂) 0,
      Sheaf.H.map ((sheafPullback (opensInclusion W)).map S.g) 0 x₂ =
        cohomologyPullback (opensInclusion W) S.X₃ 0 x₃) :
    ∃ t : S.X₂.obj.obj (op W), S.g.hom.app (op W) t =
      S.X₃.obj.map (homOfLE le_top).op (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃) := by
  obtain ⟨x₂, hx₂⟩ := h
  have hτ := congrArg (Sheaf.H.equiv₀ _ isTerminalTop) hx₂
  rw [← Sheaf.H.equiv₀_naturality, equiv₀_cohomologyPullback] at hτ
  obtain ⟨t, ht⟩ := (unit_app_bijective W S.X₂).2
    (((sheafPullback (opensInclusion W)).obj S.X₂).obj.map
      ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
      (Sheaf.H.equiv₀ _ isTerminalTop x₂))
  refine ⟨t, (unit_app_bijective W S.X₃).1 ?_⟩
  have n1 : ((sheafPullback (opensInclusion W)).map S.g).hom.app
        (op ((Opens.map (opensInclusion W)).obj W))
        (((sheafPullback (opensInclusion W)).obj S.X₂).obj.map
          ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
          (Sheaf.H.equiv₀ _ isTerminalTop x₂)) =
      ((sheafPullback (opensInclusion W)).obj S.X₃).obj.map
        ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
        (((sheafPullback (opensInclusion W)).map S.g).hom.app (op ⊤)
          (Sheaf.H.equiv₀ _ isTerminalTop x₂)) :=
    ConcreteCategory.congr_hom (((sheafPullback (opensInclusion W)).map S.g).hom.naturality
      ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op) _
  have n2 : ((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op W)
        (S.g.hom.app (op W) t) =
      ((sheafPullback (opensInclusion W)).map S.g).hom.app
        (op ((Opens.map (opensInclusion W)).obj W))
        (((pullbackAdjunction (opensInclusion W)).unit.app S.X₂).hom.app (op W) t) :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op W))
      ((pullbackAdjunction (opensInclusion W)).unit.naturality S.g)) t
  have n3 : ((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op W)
        (S.X₃.obj.map (homOfLE (le_top : W ≤ ⊤)).op (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃)) =
      ((sheafPullback (opensInclusion W)).obj S.X₃).obj.map
        ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op
        (((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.app (op ⊤)
          (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃)) :=
    ConcreteCategory.congr_hom (((pullbackAdjunction (opensInclusion W)).unit.app S.X₃).hom.naturality
      (homOfLE (le_top : W ≤ ⊤)).op) _
  refine n2.trans ((congrArg (((sheafPullback (opensInclusion W)).map S.g).hom.app
    (op ((Opens.map (opensInclusion W)).obj W))) ht).trans (n1.trans ?_))
  exact (congrArg (((sheafPullback (opensInclusion W)).obj S.X₃).obj.map
    ((Opens.map (opensInclusion W)).map (homOfLE (le_top : W ≤ ⊤))).op) hτ).trans n3.symm

/-! ### F-B and F-A -/

/-- **Classes of `H¹` are locally zero** (F-B of unit C10). Every class of `H¹(X, G)` restricts to
zero on some open neighbourhood of any given point. Route: write the class as the connecting image
of a global section `s` of `Q` in an injective presentation `0 → G → I → Q → 0`; `I → Q` is locally
surjective, so `s` lifts near the point. Source: Iversen, *Cohomology of Sheaves* (1986), ch. III
(local vanishing of cohomology classes in positive degree; citation not checked against the text);
DW1 (arXiv:math/0310139v2), proof of Lemma 1.2 (checked against source: the restriction of a class
to a smaller disc vanishes). -/
theorem sheafH_one_exists_opens_eq_zero {X : TopCat.{0}}
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (c : Sheaf.H.{0} G 1) (x : X) :
    ∃ V : Opens X, x ∈ V ∧ cohomologyPullback (opensInclusion V) G 1 c = 0 := by
  let I : InjectivePresentation G := Classical.arbitrary _
  have : Mono I.f := I.mono
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective S.X₂ := I.injective
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS c (Ext.eq_zero_of_injective _)
    (zero_add 1)
  have hls := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 hS.epi_g
  obtain ⟨V, _hι, ⟨t, ht⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1 hls ⊤
    (Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃) x trivial
  exact ⟨V, hxV, (cohomologyPullback_δ_eq_zero_iff _ hS x₃).2
    (exists_lift_of_restrict V x₃ ⟨t, ht⟩)⟩

/-- **Low-degree Leray, range of the edge map** (F-A of unit C10). A class `c ∈ H¹(X, G)` lies in the
image of the edge map `H¹(Y, f_* G) → H¹(X, G)` exactly when every point of `Y` has an open
neighbourhood `V` such that `c` restricts to zero on `f⁻¹ V`.
Route: injective presentation `0 → G → I → Q → 0` and the sequence `0 → f_* G → f_* I → Im → 0`
(`Im ⊆ f_* Q`) of `PushforwardEdgeMap.pushforwardCohomologyMap_one_injective`; a class is in the
image exactly when its global section of `f_* Q` lies in `Im`, which is the local lifting
condition (`exists_lift_of_restrict`, `exists_restrict_of_lift`, separatedness of the cokernel of
`f_* I → f_* Q`).
Source: Iversen, *Cohomology of Sheaves* (1986), ch. II, §5 (the exact sequence of low degree
`0 → H¹(Y, f_* G) → H¹(X, G) → H⁰(Y, R¹f_* G)`, with `R¹f_* G` the sheaf associated with
`V ↦ H¹(f⁻¹ V, G)`; citation not checked against the text). -/
theorem pushforwardCohomologyMap_one_mem_range_iff {X Y : TopCat.{0}} (f : X ⟶ Y)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (c : Sheaf.H.{0} G 1) :
    c ∈ Set.range (pushforwardCohomologyMap f G 1) ↔
      ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧
        cohomologyPullback (opensInclusion ((Opens.map f).obj V)) G 1 c = 0 := by
  let I : InjectivePresentation G := Classical.arbitrary _
  have : Mono I.f := I.mono
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective S.X₂ := I.injective
  have hinj : Injective ((sheafPushforward f).obj S.X₂) :=
    Adjunction.map_injective (pullbackAdjunction f) S.X₂ inferInstance
  have hmono : Mono ((sheafPushforward f).map S.f) := by
    have := hS.mono_f
    infer_instance
  have hex : (S.map (sheafPushforward f)).Exact :=
    hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
  let g' := (sheafPushforward f).map S.g
  let S' := ShortComplex.mk ((sheafPushforward f).map S.f) (Limits.factorThruImage g') (by
    apply (cancel_mono (Limits.image.ι g')).1
    rw [Category.assoc, Limits.image.fac, zero_comp, ← Functor.map_comp, S.zero, Functor.map_zero])
  let ψ : S' ⟶ S.map (sheafPushforward f) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Limits.image.ι g'
      comm₁₂ := by rw [Category.comp_id, Category.id_comp]; rfl
      comm₂₃ := by rw [Category.id_comp]; exact (Limits.image.fac g').symm }
  have : Epi ψ.τ₁ := show Epi (𝟙 _) from inferInstance
  have : IsIso ψ.τ₂ := show IsIso (𝟙 _) from inferInstance
  have : Mono ψ.τ₃ := show Mono (Limits.image.ι g') from inferInstance
  have hS'ex : S'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hex
  have hepi : Epi S'.g := show Epi (Limits.factorThruImage g') from inferInstance
  have hS' : S'.ShortExact := ShortComplex.ShortExact.mk' hS'ex hmono hepi
  have hinj' : Injective S'.X₂ := hinj
  have hedge : ∀ w : Sheaf.H.{0} S'.X₃ 0,
      pushforwardCohomologyMap f G 1 (w.comp hS'.extClass (zero_add 1)) =
        (pushforwardCohomologyMap f S.X₃ 0 (Sheaf.H.map ψ.τ₃ 0 w)).comp hS.extClass
          (zero_add 1) := by
    intro w
    have h := PushforwardEdgeMap.pushforwardCohomologyMap_comp_extClass_of_hom f hS hS' ψ w
    rwa [show ψ.τ₁ = 𝟙 _ from rfl, Sheaf.H.map_id_apply] at h
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS c (Ext.eq_zero_of_injective _)
    (zero_add 1)
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' d (Ext.eq_zero_of_injective _)
      (zero_add 1)
    rw [hedge w] at hd
    intro y
    obtain ⟨V, hV, t, hyV, ht⟩ :=
      HodgeLean.Foundations.RationalHomologyManifold.sheaf_image_section_locally_lifts Y g' ⊤
        (Sheaf.H.equiv₀ _ isTerminalTop w) y trivial
    refine ⟨V, hyV, ?_⟩
    have hlift : S.g.hom.app (op ((Opens.map f).obj V)) t =
        S.X₃.obj.map (homOfLE le_top).op (Sheaf.H.equiv₀ S.X₃ isTerminalTop
          (pushforwardCohomologyMap f S.X₃ 0 (Sheaf.H.map ψ.τ₃ 0 w))) := by
      rw [equiv₀_pushforwardCohomologyMap_zero, ← Sheaf.H.equiv₀_naturality]
      exact ht.trans (ConcreteCategory.congr_hom ((Limits.image.ι g').hom.naturality
        (homOfLE hV).op) (Sheaf.H.equiv₀ _ isTerminalTop w))
    have key := (cohomologyPullback_δ_eq_zero_iff (opensInclusion ((Opens.map f).obj V)) hS
      _).2 (exists_lift_of_restrict _ _ ⟨t, hlift⟩)
    rw [hd] at key
    exact key
  · intro hloc
    choose V hyV hV using hloc
    obtain ⟨z, hz⟩ := (pushforwardCohomologyMap_zero_bijective f S.X₃).2 x₃
    have hsec : Sheaf.H.equiv₀ S.X₃ isTerminalTop x₃ = Sheaf.H.equiv₀ _ isTerminalTop z := by
      rw [← hz, equiv₀_pushforwardCohomologyMap_zero]
    have hlift : ∀ y, ∃ t : S.X₂.obj.obj (op ((Opens.map f).obj (V y))),
        g'.hom.app (op (V y)) t = ((sheafPushforward f).obj S.X₃).obj.map
          (homOfLE (le_top : V y ≤ ⊤)).op (Sheaf.H.equiv₀ _ isTerminalTop z) := by
      intro y
      obtain ⟨t, ht⟩ := exists_restrict_of_lift _ x₃
        ((cohomologyPullback_δ_eq_zero_iff _ hS x₃).1 (hV y))
      exact ⟨t, ht.trans (congrArg (S.X₃.obj.map
        (homOfLE (le_top : (Opens.map f).obj (V y) ≤ ⊤)).op) hsec)⟩
    have hzero : Sheaf.H.map (cokernel.π g') 0 z = 0 := by
      apply (Sheaf.H.equiv₀ _ isTerminalTop).injective
      rw [← Sheaf.H.equiv₀_naturality, map_zero]
      refine TopCat.Sheaf.eq_of_locally_eq' (cokernel g') V ⊤ (fun y => homOfLE le_top)
        (fun y _ => Opens.mem_iSup.2 ⟨y, hyV y⟩) _ _ (fun y => ?_)
      obtain ⟨t, ht⟩ := hlift y
      rw [map_zero]
      have hc := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op (V y)))
        (cokernel.condition g')) t
      exact (ConcreteCategory.congr_hom ((cokernel.π g').hom.naturality
        (homOfLE (le_top : V y ≤ ⊤)).op) (Sheaf.H.equiv₀ _ isTerminalTop z)).symm.trans
          ((congrArg ((cokernel.π g').hom.app (op (V y))) ht.symm).trans (hc.trans rfl))
    obtain ⟨ζ, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    have hζ : ζ ≫ cokernel.π g' = 0 := by
      rw [Sheaf.H.map_apply, Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at hzero
      exact hzero
    let ξ := kernel.lift _ ζ hζ ≫ (Abelian.imageIsoImage g').hom
    have hξ : ξ ≫ ψ.τ₃ = ζ := by
      show (kernel.lift _ ζ hζ ≫ (Abelian.imageIsoImage g').hom) ≫ Limits.image.ι g' = ζ
      rw [Category.assoc, Abelian.imageIsoImage_hom_comp_image_ι, kernel.lift_ι]
    refine ⟨(Ext.mk₀ ξ).comp hS'.extClass (zero_add 1), ?_⟩
    rw [hedge, Sheaf.H.map_apply, Ext.mk₀_comp_mk₀, hξ, hz]

end HodgeLean.Foundations.Library.SheafLocalSystem.LerayLowDegree
