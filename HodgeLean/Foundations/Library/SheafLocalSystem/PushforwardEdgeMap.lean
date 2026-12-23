/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Weil, https://github.com/AxiomMath/Weil
Commit: 27cdb2049be62ee2911429b47f54774078450e32
File: Weil/Topology/Sheaves/Cohomology/HomotopyInvariance.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.HomotopyInvariance

@[expose] public section

/-!
# The edge map `H¹(Y, f_* G) → H¹(X, G)` is injective

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473, read through DW1 §1.3, Prop. 1.1 (ii)
(`H¹_p(U, 𝒱) → H¹(U, 𝒱)` is injective).
Paper silent; standard source: the low-degree exact sequence of the Leray spectral sequence, Iversen,
*Cohomology of Sheaves* (1986), ch. II, §5 (citation not checked against the text).

For a continuous map `f : X ⟶ Y` of topological spaces and an abelian sheaf `G` on `X`, F1's edge map
`TopCat.SheafCohomology.pushforwardCohomologyMap f G 1 : H¹(Y, f_* G) → H¹(X, G)` is injective
(`pushforwardCohomologyMap_one_injective`). Consumer: the injectivity half of
`ParabolicProofs.sheafH1_pushforward_restrict_injective_range_aux` (unit C10), where
`pushforwardRestrictH1 j F` is this edge map for `j : Dᶜ → X`.

* `pushforwardCohomologyMap_comp_extClass_of_hom`: the edge map commutes with connecting maps along a morphism
  from a short exact sequence on `Y` into the direct image of one on `X`;
* `sheafH_map_zero_injective_of_mono`: a monomorphism induces an injection on `H⁰`;
* `pushforwardCohomologyMap_one_injective`.

General sheaf cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.PushforwardEdgeMap

section EdgeMap

open TopCat.SheafCohomology CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.Cohomology.AbelianColimit (sheafPullback)

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The edge map `Hⁿ(Y, f_* G) → Hⁿ(X, G)` commutes with connecting maps along a morphism `ψ`
from a short exact sequence on `Y` into the direct image of a short exact sequence on `X`.
Source: Mathlib `ShortComplex.ShortExact.extClass_naturality`, `Ext.mapExactFunctor_extClass`;
F1 `TopCat.SheafCohomology.pushforwardCohomologyMap_comp_extClass` (the case `ψ = 𝟙`). -/
theorem pushforwardCohomologyMap_comp_extClass_of_hom
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})} (hS : S.ShortExact)
    {S' : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})}
    (hS' : S'.ShortExact) (ψ : S' ⟶ S.map (sheafPushforward f)) {n : ℕ}
    (x : Sheaf.H.{0} S'.X₃ n) :
    pushforwardCohomologyMap f S.X₁ (n + 1)
        (Sheaf.H.map ψ.τ₁ (n + 1) (x.comp hS'.extClass rfl)) =
      (pushforwardCohomologyMap f S.X₃ n (Sheaf.H.map ψ.τ₃ n x)).comp hS.extClass rfl := by
  let φ₀ : (S.map (sheafPushforward f)).map (sheafPullback f) ⟶ S :=
    { τ₁ := (pullbackAdjunction f).counit.app S.X₁
      τ₂ := (pullbackAdjunction f).counit.app S.X₂
      τ₃ := (pullbackAdjunction f).counit.app S.X₃
      comm₁₂ := ((pullbackAdjunction f).counit.naturality S.f).symm
      comm₂₃ := ((pullbackAdjunction f).counit.naturality S.g).symm }
  let φ₁ : S'.map (sheafPullback f) ⟶ S := (sheafPullback f).mapShortComplex.map ψ ≫ φ₀
  let φ : S'.map (sheafPullback f) ⟶ S :=
    { τ₁ := (sheafPullback f).map ψ.τ₁ ≫ (pullbackAdjunction f).counit.app S.X₁
      τ₂ := (sheafPullback f).map ψ.τ₂ ≫ (pullbackAdjunction f).counit.app S.X₂
      τ₃ := (sheafPullback f).map ψ.τ₃ ≫ (pullbackAdjunction f).counit.app S.X₃
      comm₁₂ := φ₁.comm₁₂
      comm₂₃ := φ₁.comm₂₃ }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (hS'.map_of_exact (sheafPullback f)) hS φ
  rw [pushforwardCohomologyMap_apply, pushforwardCohomologyMap_apply, cohomologyPullback_map,
    cohomologyPullback_map, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    cohomologyPullback_apply, cohomologyPullback_apply, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, hnat, Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm

/-- In degree `0`, the map induced by a monomorphism of abelian sheaves is injective.
Source: Mathlib `Ext.postcomp_mk₀_injective_of_mono`. -/
theorem sheafH_map_zero_injective_of_mono {Z : TopCat.{0}}
    {A B : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}} (φ : A ⟶ B) [Mono φ] :
    Function.Injective (Sheaf.H.map φ 0) :=
  Ext.postcomp_mk₀_injective_of_mono _ φ

/-- The edge map `H¹(Y, f_* G) → H¹(X, G)` is injective, for every continuous map `f` and every
abelian sheaf `G` on `X` (the first map of the low-degree exact sequence of the Leray spectral
sequence of `f`). Route: an injective presentation `0 → G → I → Q → 0`, the short exact sequence
`0 → f_* G → f_* I → Im → 0` with `Im ⊆ f_* Q`, vanishing of `H¹(Y, f_* I)` (`f_*` keeps
injectives), and bijectivity of the edge map in degree `0`. Source: Iversen, *Cohomology of Sheaves*
(1986), ch. II, §5 (citation not checked against the text); F1
`TopCat.SheafCohomology.pushforwardCohomologyMap_zero_bijective`. -/
theorem pushforwardCohomologyMap_one_injective
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Function.Injective (pushforwardCohomologyMap f G 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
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
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' x (Ext.eq_zero_of_injective _) rfl
  have h1 : pushforwardCohomologyMap f G 1 (x₃.comp hS'.extClass rfl) =
      (pushforwardCohomologyMap f S.X₃ 0 (Sheaf.H.map ψ.τ₃ 0 x₃)).comp hS.extClass rfl := by
    have h := pushforwardCohomologyMap_comp_extClass_of_hom f hS hS' ψ x₃
    rwa [show ψ.τ₁ = 𝟙 _ from rfl, Sheaf.H.map_id_apply] at h
  rw [h1] at hx
  obtain ⟨y₂, hy₂⟩ := Ext.covariant_sequence_exact₃ _ hS _ rfl hx
  obtain ⟨z, rfl⟩ := (pushforwardCohomologyMap_zero_bijective f S.X₂).2 y₂
  have h2 : pushforwardCohomologyMap f S.X₃ 0 (Sheaf.H.map ψ.τ₃ 0 x₃) =
      pushforwardCohomologyMap f S.X₃ 0 (Sheaf.H.map g' 0 z) := by
    rw [pushforwardCohomologyMap_map, Sheaf.H.map_apply S.g]
    exact hy₂.symm
  have h3 : Sheaf.H.map ψ.τ₃ 0 x₃ = Sheaf.H.map ψ.τ₃ 0 (Sheaf.H.map S'.g 0 z) := by
    rw [(pushforwardCohomologyMap_zero_bijective f S.X₃).1 h2, ← Sheaf.H.map_comp_apply]
    exact congrArg (fun g ↦ Sheaf.H.map g 0 z) (Limits.image.fac g').symm
  rw [sheafH_map_zero_injective_of_mono ψ.τ₃ h3, Sheaf.H.map_apply,
    Ext.comp_assoc_of_second_deg_zero, hS'.comp_extClass, Ext.comp_zero]

end EdgeMap

end HodgeLean.Foundations.Library.SheafLocalSystem.PushforwardEdgeMap
