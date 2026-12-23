/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: NYLL, https://github.com/n-yamaguchi-0729/NYLL
Commit: 21896ca9a10770a5ae31421357b003e76d06c965
File: Nyll/SchemeTheory/ProjectiveSpace/TwistingSheafSerreVanishing.lean
  Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.BaseChange.CechFiniteExact
public import HodgeLean.Foundations.Library.BaseChange.FiniteFreeCechH0

@[expose] public section

/-! # Finite degree-zero cohomology after sufficiently large twists -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- The native kernel of finite global generators is coherent on a
locally Noetherian scheme.
Source: Hartshorne, Algebraic Geometry, II.5.7. -/
theorem coherent_kernel_generatingSections
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (A : SheafOfModules.{u} X.ringCatSheaf) [A.IsQuasicoherent]
    (G : A.GeneratingSections) [G.IsFiniteType] :
    (kernel G.π).IsQuasicoherent ∧ (kernel G.π).IsFiniteType := by
  have : Finite G.I := SheafOfModules.GeneratingSections.IsFiniteType.finite (σ := G)
  let P : SheafOfModules.{u} X.ringCatSheaf := SheafOfModules.free G.I
  have : P.IsQuasicoherent := inferInstance
  have : P.IsFiniteType := by
    let H : P.GeneratingSections :=
      SheafOfModules.free.generatingSections (R := X.ringCatSheaf) G.I
    let q : P.LocalGeneratorsData := H.localGeneratorsData
    have hq : q.IsFiniteType := by
      constructor
      intro U
      exact { finite := (show Finite G.I from inferInstance) }
    exact q.isFiniteType hq
  exact ⟨SheafOfModules.isQuasicoherent_kernel_native (X := X) G.π,
    SheafOfModules.isFiniteType_kernel_on_locallyNoetherian (X := X) G.π⟩

#print axioms coherent_kernel_generatingSections
end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Every sufficiently large twist of a coherent native module on projective
space has finite H⁰ over the original coefficient ring. This uses native
finite generators and Serre vanishing for their coherent kernel.
Source: Hartshorne, Algebraic Geometry, III.5.2 and III.5.3. -/
theorem exists_twisting_bound_finite_H0
    (F : (Proj 𝒜).Modules)
    [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F] :
    ∃ c : ℕ, ∀ d : ℕ, c ≤ d →
      Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n)
        (F ⊗ (twistingSheaf R n).tensorPow d)).H0
          (stdCoverPullback (𝟙 (Proj 𝒜)))) := by
  have : IsLocallyNoetherian (Proj 𝒜) :=
    LocallyOfFiniteType.isLocallyNoetherian (π R n)
  obtain ⟨a, ha⟩ := exists_twisting_bound_generatingSections R n F
  obtain ⟨G, hG⟩ := ha a le_rfl
  have : G.IsFiniteType := hG
  have hGI : Finite G.I := SheafOfModules.GeneratingSections.IsFiniteType.finite (σ := G)
  let L := twistingSheaf R n
  let A : (Proj 𝒜).Modules := F ⊗ L.tensorPow a
  have hAqc : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) A :=
    isQuasicoherent_tensor_twistingSheaf R n F a
  let Q : SheafOfModules.{u} (Proj 𝒜).ringCatSheaf := kernel G.π
  obtain ⟨hQqc, hQft⟩ := coherent_kernel_generatingSections A G
  obtain ⟨b, hb⟩ := exists_twisting_bound_subsingleton_HSucc R n
    (show (Proj 𝒜).Modules from Q)
  let E : (Proj 𝒜).Modules ≌ SheafOfModules.{u} (Proj 𝒜).ringCatSheaf :=
    sheafOfModulesEquivalence (Proj 𝒜)
  let S₀ : ShortComplex (SheafOfModules.{u} (Proj 𝒜).ringCatSheaf) :=
    ShortComplex.mk (kernel.ι G.π) G.π (kernel.condition G.π)
  have : Epi G.π := G.epi
  have hS₀ : S₀.ShortExact := {
    exact := ShortComplex.exact_kernel G.π
    mono_f := inferInstance
    epi_g := G.epi }
  have : E.inverse.IsLeftAdjoint := E.symm.toAdjunction.isLeftAdjoint
  have : E.inverse.IsRightAdjoint := E.toAdjunction.isRightAdjoint
  let S : ShortComplex (Proj 𝒜).Modules := S₀.map E.inverse
  have hS : S.ShortExact := hS₀.map_of_exact E.inverse
  refine ⟨a + b, ?_⟩
  intro d hd
  let t := d - a
  have hbt : b ≤ t := by dsimp only [t]; omega
  have hat : a + t = d := by dsimp only [t]; omega
  have : (tensorRight (L.tensorPow t)).IsLeftAdjoint := inferInstance
  have : PreservesFiniteLimits (tensorRight (L.tensorPow t)) :=
    (isInvertible_twistingSheaf R n).tensorRight_tensorPow_preservesFiniteLimits t
  let T : ShortComplex (Proj 𝒜).Modules := S.map (tensorRight (L.tensorPow t))
  have hT : T.ShortExact := hS.map_of_exact (tensorRight (L.tensorPow t))
  have : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) T.X₂ :=
    isQuasicoherent_tensor_twistingSheaf R n
      (show (Proj 𝒜).Modules from SheafOfModules.free G.I) t
  have : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) T.X₃ :=
    isQuasicoherent_tensor_twistingSheaf R n A t
  have : Subsingleton ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) T.X₁).HSucc
      (stdCoverPullback (𝟙 (Proj 𝒜))) 0) := hb t hbt 0
  have : Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) T.X₂).H0
      (stdCoverPullback (𝟙 (Proj 𝒜)))) := finiteFreeTwisting_finite_H0 R n t G.I
  let seq := toOModulePresheafAffSES ((𝟙 (Proj 𝒜)) ≫ π R n) T hT
  have hfin : Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n)
      (A ⊗ L.tensorPow t)).H0 (stdCoverPullback (𝟙 (Proj 𝒜)))) :=
    seq.finite_H0_quotient (stdCoverPullback (𝟙 (Proj 𝒜)))
  let ePow : L.tensorPow a ⊗ L.tensorPow t ≅ L.tensorPow d :=
    tensorPowAdd L a t ≪≫ eqToIso (congrArg L.tensorPow hat)
  let e : A ⊗ L.tensorPow t ≅ F ⊗ L.tensorPow d :=
    (α_ F (L.tensorPow a) (L.tensorPow t)) ≪≫ whiskerLeftIso F ePow
  exact Module.Finite.equiv
    (OModulePresheaf.kernelEquivOfCommuting (R := R) _ _
      (cochainEquivOfIso ((𝟙 (Proj 𝒜)) ≫ π R n) (stdCoverPullback (𝟙 (Proj 𝒜))) e 0)
      (cochainEquivOfIso ((𝟙 (Proj 𝒜)) ≫ π R n) (stdCoverPullback (𝟙 (Proj 𝒜))) e 1)
      (fun x => LinearMap.congr_fun
        ((toOModulePresheafHom ((𝟙 (Proj 𝒜)) ≫ π R n) e.hom).toAffHom.cochainMap_comp_d
          (stdCoverPullback (𝟙 (Proj 𝒜))) 0) x))

#print axioms exists_twisting_bound_finite_H0
end AlgebraicGeometry.ProjSpace
