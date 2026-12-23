/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_map_eq_comp.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_eq_of_preimage_basicOpen_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_of_commSq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_projMap
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_GradedOAlgebraToProj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_map_eq_comp

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

public theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (ϑ : R →ₐ[S] R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hirr : HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡'))
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (θ' : X' ⟶ Proj 𝓡') (hθ' : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f' L' R' 𝓡' ι' θ') :
    θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr = c ≫ θ := by

  have hsq : c ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := hc.w

  have hPB := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_of_commSq S' f f' c hsq L L' e R 𝓡 ι θ hθ

  have hMAP := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_projMap S' f' L' R 𝓡 R' 𝓡' ι' ϑ hϑdeg hirr θ' hθ'

  have hι : (fun (n : ℕ) (x : 𝓡 n) => ι' n ⟨ϑ x, hϑdeg n x x.2⟩) =
      (fun (n : ℕ) (x : 𝓡 n) =>
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) := by
    funext n x; exact hϑ n x
  rw [hι] at hMAP

  have hPRE := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.preimage_basicOpen_comp_projMap_eq S' f f' c hc L hL L' e
    R 𝓡 ι hR R' 𝓡' ι' hR' ϑ hϑdeg hϑ hirr θ hθ θ' hθ'
  exact AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.eq_of_preimage_basicOpen_eq
    (f' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) L' R 𝓡 _ _ _ hMAP hPB
    (fun n hn σ => (hPRE n hn σ).1) (fun n hn σ k => (hPRE n hn σ).2 k)
