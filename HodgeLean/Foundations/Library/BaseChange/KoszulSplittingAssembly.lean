module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs

/-! # The Koszul splitting on a closed subscheme from its one-step propositions

`closedImmersionKoszulSplitting_of_steps`: pull the locally split Koszul sequences of standard
projective space back along the closed immersion and tensor them with `M`. The pulled-back
sequences stay short exact by `LocallySplitPullbackTensor`, their terms are quasi-coherent by
`ModulesTensorQuasicoherent` and quasi-coherence of pullbacks, and pullback followed by `M ⊗ -`
is additive (`M ⊗ -` is a left adjoint), so it commutes with the finite biproducts in the middle.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
  (ClosedImmersionKoszulSplitting)
open HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps
  (ProjectiveKoszulLocallySplit LocallySplitPullbackTensor ModulesTensorQuasicoherent)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulSplittingAssembly

universe u

/-- Pullback followed by tensor product with a module commutes with the biproduct of finitely many
copies of a module: `M ⊗ j^* (⨁ A) ≅ ⨁ (M ⊗ j^* A)`.
Source: Mathlib, `CategoryTheory.Functor.mapBiproduct` and
`CategoryTheory.preservesFiniteColimits_le_additiveFunctor`. -/
def pullbackTensorBiproductIso {X Y : Scheme.{u}} (j : X ⟶ Y) (M : X.Modules) (m : ℕ)
    (A : Y.Modules) :
    M ⊗ (Scheme.Modules.pullback j).obj (⨁ fun _ : Fin m => A) ≅
      ⨁ fun _ : Fin m => M ⊗ (Scheme.Modules.pullback j).obj A := by
  have hcolim : PreservesFiniteColimits (tensorLeft M) := inferInstance
  have : (tensorLeft M).Additive :=
    preservesFiniteColimits_le_additiveFunctor X.Modules X.Modules (tensorLeft M) hcolim
  exact (Scheme.Modules.pullback j ⋙ tensorLeft M).mapBiproduct (fun _ : Fin m => A)

/-- The Koszul splitting on a closed subscheme of standard projective space from the locally split
Koszul complex on projective space, exactness of locally split sequences under pullback and tensor
product, and quasi-coherence of tensor products. Source: Stacks Project (2026), Lemma 36.16.2 (Tag
0BQS) and §17.16, citation not checked against the text. -/
theorem closedImmersionKoszulSplitting_of_steps (hK : ProjectiveKoszulLocallySplit.{u})
    (hL : LocallySplitPullbackTensor.{u}) (hQ : ModulesTensorQuasicoherent.{u}) :
    ClosedImmersionKoszulSplitting.{u} := by
  intro k _ n X j _ M _ _ d
  dsimp only
  have hobt := @hK k _ n d
  dsimp only at hobt
  obtain ⟨W, ⟨w₀⟩, ⟨wₙ⟩, hT⟩ := hobt
  have hP : ∀ A : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules,
      SheafOfModules.IsQuasicoherent
        (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf) A →
      (M ⊗ (Scheme.Modules.pullback j).obj A).IsQuasicoherent :=
    fun A hA => hQ M _ inferInstance
      (@Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent _ _ j A hA)
  refine ⟨fun i => M ⊗ (Scheme.Modules.pullback j).obj (W i),
    ⟨whiskerLeftIso M ((Scheme.Modules.pullback j).mapIso w₀)⟩,
    ⟨whiskerLeftIso M ((Scheme.Modules.pullback j).mapIso wₙ)⟩, ?_⟩
  intro i hi
  have hTi := hT i hi
  obtain ⟨T, hTex, hq₁, hq₂, hq₃, ⟨t₁⟩, ⟨t₂⟩, ⟨t₃⟩, hsplit⟩ := hTi
  have hSi := hL j M T hTex hsplit
  obtain ⟨S, hS, ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩⟩ := hSi
  refine ⟨S, hS, ?_, ?_, ?_,
    ⟨s₁ ≪≫ whiskerLeftIso M ((Scheme.Modules.pullback j).mapIso t₁)⟩,
    ⟨s₂ ≪≫ whiskerLeftIso M ((Scheme.Modules.pullback j).mapIso t₂) ≪≫
      pullbackTensorBiproductIso j M (Nat.choose (n + 1) (i + 1))
        ((ProjSpace.twistingSheaf k n).tensorPow (d + (i + 1)))⟩,
    ⟨s₃ ≪≫ whiskerLeftIso M ((Scheme.Modules.pullback j).mapIso t₃)⟩⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso s₁.symm (hP T.X₁ hq₁)
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso s₂.symm (hP T.X₂ hq₂)
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso s₃.symm (hP T.X₃ hq₃)

#print axioms pullbackTensorBiproductIso
#print axioms closedImmersionKoszulSplitting_of_steps

end HodgeLean.Foundations.Library.BaseChange.KoszulSplittingAssembly
