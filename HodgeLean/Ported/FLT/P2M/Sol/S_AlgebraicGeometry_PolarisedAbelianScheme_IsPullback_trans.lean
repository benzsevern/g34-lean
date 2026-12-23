/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_trans.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace BenchR_ED8

universe u

open _root_.AlgebraicGeometry.Scheme.Modules in

noncomputable def pbCompObj {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback (f ≫ g)).obj M ≅ (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) :=
  ((pullbackComp f g).symm).app M

theorem mul_fst_congr' {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {x₁ y₁ : SchemeHomOver t₁ f} {x₂ y₂ : SchemeHomOver t₂ f} (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst ht
  rw [Subtype.ext hx, Subtype.ext hy]

theorem specMap_ofHom_comp {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    (φ : S →+* S') (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

end BenchR_ED8

open BenchR_ED8 in
public theorem solution
    {g d n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (u : PolarisedAbelianScheme g d n S) (v : PolarisedAbelianScheme g d n S') (w : PolarisedAbelianScheme g d n S'')
    (h₁ : PolarisedAbelianScheme.IsPullback φ u v) (h₂ : PolarisedAbelianScheme.IsPullback ψ v w) :
    PolarisedAbelianScheme.IsPullback (ψ.comp φ) u w := by
  obtain ⟨g₁, hg₁, hmul₁, hP₁, ⟨φ₁⟩⟩ := h₁
  obtain ⟨g₂, hg₂, hmul₂, hP₂, ⟨φ₂⟩⟩ := h₂
  have e : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := specMap_ofHom_comp φ ψ
  have hg : CategoryTheory.IsPullback (g₂ ≫ g₁) w.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [e]; exact hg₂.paste_horiz hg₁
  refine ⟨g₂ ≫ g₁, hg, ?_, ?_, ⟨?_⟩⟩
  · intro T t' x y
    rw [← Category.assoc, hmul₂, hmul₁]
    exact mul_fst_congr' _ (by rw [e, Category.assoc]) (by simp) (by simp)
  · intro i
    rw [← Category.assoc, hP₂, Category.assoc, hP₁, ← Category.assoc, ← e]
  · exact pbCompObj g₂ g₁ u.pol ≪≫ (Scheme.Modules.pullback g₂).mapIso φ₁ ≪≫ φ₂
