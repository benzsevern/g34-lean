module

public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexStepsDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType

/-! # The projective Koszul splitting from the Koszul complex

`projectiveKoszulLocallySplit_of_complex`: apply `LocallyContractibleComplexSplits` to the locally
contractible Koszul complex of `ProjectiveKoszulComplexLocallyContractible`. Its terms are finite
biproducts of twists, quasi-coherent by `biproduct_isQuasicoherent` (checked on the spectra of the
affine opens, where each term is the tilde of a biproduct of modules) and
`twistingSheaf_tensorPow_isQuasicoherent`; the end terms are biproducts of one copy
(`C(n + 1, 0) = C(n + 1, n + 1) = 1`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps (ProjectiveKoszulLocallySplit)
open HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
  (ProjectiveKoszulComplexLocallyContractible LocallyContractibleComplexSplits)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulComplexAssembly

universe u

/-- On an affine scheme, the biproduct of finitely many copies of a quasi-coherent module is
quasi-coherent: it is the tilde of the biproduct of copies of its global sections. -/
theorem spec_biproduct_isQuasicoherent {R : CommRingCat.{u}} (m : ℕ) (P : (Spec R).Modules)
    [P.IsQuasicoherent] :
    SheafOfModules.IsQuasicoherent (R := (Spec R).ringCatSheaf)
      ((⨁ fun _ : Fin m => P : (Spec R).Modules)) := by
  let B : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj P
  let f : (tilde.functor R).obj B ⟶ P := Scheme.Modules.fromTildeΓ (R := R) P
  have hf : IsIso (C := (Spec R).Modules) f :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) P
  let eP : (tilde.functor R).obj B ≅ P := asIso (C := (Spec R).Modules) f
  let e : (tilde.functor R).obj (⨁ fun _ : Fin m => B) ≅ ⨁ fun _ : Fin m => P :=
    (tilde.functor R).mapBiproduct (fun _ : Fin m => B) ≪≫ biproduct.mapIso (fun _ => eP)
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e inferInstance

/-- On a scheme, the biproduct of finitely many copies of a quasi-coherent module is
quasi-coherent.
Source: Hartshorne, Algebraic Geometry (1977), Chapter II, Proposition 5.2 (direct sums of
quasi-coherent sheaves are quasi-coherent), citation not checked against the text. -/
theorem biproduct_isQuasicoherent {X : Scheme.{u}} (m : ℕ) (A : X.Modules)
    (hA : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) A) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) ((⨁ fun _ : Fin m => A : X.Modules)) := by
  refine Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions _ fun U hU => ?_
  let F := Scheme.Modules.restrictFunctor hU.fromSpec
  have hcolim : PreservesFiniteColimits F := inferInstance
  have : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ F hcolim
  have : (A.restrict hU.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec A
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (F.mapBiproduct (fun _ : Fin m => A)).symm
    (spec_biproduct_isQuasicoherent m (A.restrict hU.fromSpec))

/-- A module whose tensor product with the unit is quasi-coherent is quasi-coherent. -/
theorem isQuasicoherent_of_unit_tensor {X : Scheme.{u}} (M : X.Modules)
    (h : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
      (Scheme.Modules.tensor (𝟙_ X.Modules) M)) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso (MonoidalCategory.leftUnitor M)) h

/-- Every tensor power of the twisting sheaf on standard projective space is quasi-coherent. -/
theorem twistingSheaf_tensorPow_isQuasicoherent (k : Type u) [Field k] (n e : ℕ) :
    SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf)
      ((ProjSpace.twistingSheaf k n).tensorPow e) :=
  have hO := Scheme.Modules.isQuasicoherent_unit_module
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
  isQuasicoherent_of_unit_tensor _
    (@ProjSpace.isQuasicoherent_tensor_twistingSheaf k _ n _ hO e)

/-- The projective Koszul splitting from the locally contractible Koszul complex and the splitting
of locally contractible complexes of quasi-coherent modules. Source: Stacks Project (2026), §15.28
and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text. -/
theorem projectiveKoszulLocallySplit_of_complex
    (hB : ProjectiveKoszulComplexLocallyContractible.{u})
    (hA : LocallyContractibleComplexSplits.{u}) : ProjectiveKoszulLocallySplit.{u} := by
  intro k _ n d
  dsimp only
  have hobt := @hB k _ n d
  dsimp only at hobt
  obtain ⟨δ, hδ, hloc⟩ := hobt
  have hq : ∀ j, SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf)
      ((⨁ fun _ : Fin (Nat.choose (n + 1) j) => (ProjSpace.twistingSheaf k n).tensorPow (d + j) :
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules)) :=
    fun j => biproduct_isQuasicoherent _ _ (twistingSheaf_tensorPow_isQuasicoherent k n (d + j))
  have hsplit := hA n
    (fun j => ⨁ fun _ : Fin (Nat.choose (n + 1) j) =>
      (ProjSpace.twistingSheaf k n).tensorPow (d + j)) δ hδ hq hloc
  obtain ⟨W, ⟨w₀⟩, ⟨wₙ⟩, hT⟩ := hsplit
  have u₀ : Unique (Fin (Nat.choose (n + 1) 0)) := by
    rw [Nat.choose_zero_right]
    infer_instance
  have uₙ : Unique (Fin (Nat.choose (n + 1) (n + 1))) := by
    rw [Nat.choose_self]
    infer_instance
  exact ⟨W, ⟨w₀ ≪≫ biproductUniqueIso _⟩, ⟨wₙ ≪≫ biproductUniqueIso _⟩, hT⟩

#print axioms biproduct_isQuasicoherent
#print axioms twistingSheaf_tensorPow_isQuasicoherent
#print axioms projectiveKoszulLocallySplit_of_complex

end HodgeLean.Foundations.Library.BaseChange.KoszulComplexAssembly
