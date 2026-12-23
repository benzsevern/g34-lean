module

public import HodgeLean.Foundations.Library.BaseChange.CoordinateTwistMono
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentImage
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeQuotient

@[expose] public section

/-! # Finite native coherent cohomology on projective space -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra Abelian.hasFiniteBiproducts
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

set_option maxHeartbeats 400000 in
/-- A coherent module embeds in a coherent positive-cohomology-acyclic module,
with coherent cokernel. The embedding uses actual coordinate-power tensors.
Source: Hartshorne, Algebraic Geometry, III.5.2–5.3, Serre vanishing and dimension shifting. -/
theorem exists_coherent_acyclic_embedding
    (F : (Proj 𝒜).Modules) [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F] :
    ∃ S : ShortComplex (Proj 𝒜).Modules,
      S.X₁ = F ∧ S.ShortExact ∧ SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) S.X₂ ∧
        SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) S.X₂ ∧
        SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) S.X₃ ∧
        SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) S.X₃ ∧
        ∀ q, Subsingleton ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) S.X₂).HSucc
          (stdCoverPullback (𝟙 (Proj 𝒜))) q) := by
  obtain ⟨d, hd⟩ := exists_twisting_bound_subsingleton_HSucc R n F
  let A : (Proj 𝒜).Modules := F ⊗ (twistingSheaf R n).tensorPow d
  have : A.IsQuasicoherent := isQuasicoherent_tensor_twistingSheaf R n F d
  have : A.IsFiniteType := isFiniteType_tensor_twistingSheaf R n F d
  let B : (Proj 𝒜).Modules := ⨁ (fun _ : ULift.{u} (Fin (n + 1)) => A)
  have hBqc : B.IsQuasicoherent := isQuasicoherent_finite_biproduct (fun _ : ULift.{u} (Fin (n + 1)) => A)
  have hBft : B.IsFiniteType := isFiniteType_finite_biproduct (fun _ : ULift.{u} (Fin (n + 1)) => A)
  let φ : F ⟶ B := coordinateTwistEmbedding R n F d
  have : Mono φ := coordinateTwistEmbedding_mono R n F d
  let E := sheafOfModulesEquivalence (Proj 𝒜)
  have : (E.functor.obj F).IsQuasicoherent := inferInstanceAs F.IsQuasicoherent
  have : (E.functor.obj B).IsQuasicoherent := hBqc
  have : (E.functor.obj B).IsFiniteType := hBft
  let φ' := E.functor.map φ
  have : Mono φ' := inferInstance
  have hCqc : (cokernel φ').IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_cokernel_native φ'
  have hCft : (cokernel φ').IsFiniteType :=
    SheafOfModules.isFiniteType_of_epi (R := (Proj 𝒜).ringCatSheaf)
      (cokernel.π φ')
  let S₀ : ShortComplex (SheafOfModules.{u} (Proj 𝒜).ringCatSheaf) :=
    ShortComplex.mk φ' (cokernel.π φ') (cokernel.condition φ')
  have hS₀ : S₀.ShortExact := {
    exact := ShortComplex.exact_cokernel φ'
    mono_f := inferInstance
    epi_g := inferInstance }
  have : E.inverse.IsLeftAdjoint := E.symm.toAdjunction.isLeftAdjoint
  have : E.inverse.IsRightAdjoint := E.toAdjunction.isRightAdjoint
  let S : ShortComplex (Proj 𝒜).Modules := S₀.map E.inverse
  refine ⟨S, rfl, hS₀.map_of_exact E.inverse, hBqc, hBft, hCqc, hCft, ?_⟩
  intro q
  have : Subsingleton ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) A).HSucc
      (stdCoverPullback (𝟙 (Proj 𝒜))) q) := hd d le_rfl q
  have := finiteFreeTensor_subsingleton_HSucc ((𝟙 (Proj 𝒜)) ≫ π R n) A
    (ULift.{u} (Fin (n + 1))) (stdCoverPullback (𝟙 (Proj 𝒜))) q
  exact subsingleton_HSucc_of_iso ((𝟙 (Proj 𝒜)) ≫ π R n)
    (stdCoverPullback (𝟙 (Proj 𝒜))) (finiteFreeTensorIsoBiproduct (ULift.{u} (Fin (n + 1))) A) q

/-- Every coherent native sheaf on projective space has finite Čech
cohomology in all degrees for the ordered standard cover.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem coherent_finite_cohomology
    (F : (Proj 𝒜).Modules) [SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) F] :
    Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) F).H0
      (stdCoverPullback (𝟙 (Proj 𝒜)))) ∧
      ∀ q, Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) F).HSucc
        (stdCoverPullback (𝟙 (Proj 𝒜))) q) := by
  refine ⟨coherent_finite_H0 R n F, ?_⟩
  suffices h : ∀ q (G : (Proj 𝒜).Modules), SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) G →
      SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) G →
      Module.Finite R ((toOModulePresheaf ((𝟙 (Proj 𝒜)) ≫ π R n) G).HSucc
        (stdCoverPullback (𝟙 (Proj 𝒜))) q) from
    fun q => h q F inferInstance inferInstance
  intro q
  induction q with
  | zero =>
    intro G hGqc hGft
    obtain ⟨S, hG, hS, hBqc, hBft, hCqc, hCft, hv⟩ :=
      exists_coherent_acyclic_embedding R n G
    subst hG
    have := hv 0
    have := coherent_finite_H0 R n S.X₃
    exact (toOModulePresheafAffSES ((𝟙 (Proj 𝒜)) ≫ π R n) S hS).finite_H1_kernel _
  | succ q ih =>
    intro G hGqc hGft
    obtain ⟨S, hG, hS, hBqc, hBft, hCqc, hCft, hv⟩ :=
      exists_coherent_acyclic_embedding R n G
    subst hG
    have := hv (q + 1)
    have := ih S.X₃ hCqc hCft
    exact (toOModulePresheafAffSES ((𝟙 (Proj 𝒜)) ≫ π R n) S hS).finite_HSucc_kernel _ q

#print axioms exists_coherent_acyclic_embedding
#print axioms coherent_finite_cohomology
end AlgebraicGeometry.ProjSpace
