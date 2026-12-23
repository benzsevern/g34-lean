module

public import HodgeLean.Foundations.Library.Hilbert.GradedTwistSectionsDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistGlobalSurjective
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjection
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit

/-! # Surjectivity of the graded section map in high degree

`gradedTwistSectionMap_surjective_eventually`: over a Noetherian ring `R`, the graded section map
`R[x]_d → Γ(Z, O_Z(d))` of a closed subscheme `ι : Z ⟶ ℙⁿ_R` is surjective for `d ≫ 0`. The proof is Serre vanishing on `ℙⁿ_R`
(`projSpace_twist_sections_surjective_eventually`) applied to the epimorphism
`O_{ℙⁿ} ⟶ ι_* ι^* O_{ℙⁿ}` (`closedImmersion_unit_epi`), the projection formula for the invertible
sheaf `O(d)` (`pushforwardPullbackUnit_tensor_iso`) and the computation of `Γ(ℙⁿ_R, O(d))`
(`projectiveTwistSectionEquiv`).
Not claimed: a bound on `d`, the kernel (module `GradedTwistSections`), base change.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert.GradedTwistSurjective

open HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The unit of `ι^* ⊣ ι_*` at `O(d)` is surjective on global sections for `d ≫ 0`. -/
theorem unit_twist_app_top_surjective_eventually (R : Type) [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {Z : Scheme.{0}} (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R))
    [IsClosedImmersion ι] :
    ∃ c : ℕ, ∀ d ≥ c, Function.Surjective
      (((pullbackPushforwardAdjunction ι).unit.app
        ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤) := by
  let X := Proj (homogeneousSubmodule (Fin (n + 1)) R)
  let O : X.Modules := 𝟙_ X.Modules
  let φ : O ⟶ (pushforward ι).obj ((Scheme.Modules.pullback ι).obj O) :=
    (pullbackPushforwardAdjunction ι).unit.app O
  haveI hOqc : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) O :=
    isQuasicoherent_unit_module X
  haveI hOft : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) O :=
    isFiniteType_unit_module X
  haveI : ((Scheme.Modules.pullback ι).obj O).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent ι O
  haveI hGqc : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
      ((pushforward ι).obj ((Scheme.Modules.pullback ι).obj O)) :=
    pushforward_isQuasicoherent_of_qcqs ι _
  haveI : Epi φ := PushforwardProjectionProofs.closedImmersion_unit_epi ι
  obtain ⟨c, hc⟩ := projSpace_twist_sections_surjective_eventually R n φ
  refine ⟨c, fun d hd => ?_⟩
  let L := (ProjSpace.twistingSheaf R n).tensorPow d
  have hL : L.IsInvertible :=
    HilbertCohomologyInputsProofs.isInvertible_tensorPow (ProjSpace.isInvertible_twistingSheaf R n) d
  obtain ⟨ψ, hψ⟩ := pushforwardPullbackUnit_tensor_iso ι L hL
  have hunit : (pullbackPushforwardAdjunction ι).unit.app L = (λ_ L).inv ≫ (φ ▷ L) ≫ ψ.hom := by
    rw [hψ, Iso.inv_hom_id_assoc]
  rw [hunit]
  have e : ⇑(((λ_ L).inv ≫ (φ ▷ L) ≫ ψ.hom).app ⊤) =
      ⇑(ψ.hom.app ⊤) ∘ ⇑((φ ▷ L).app ⊤) ∘ ⇑((λ_ L).inv.app ⊤) := rfl
  rw [e]
  exact ((ConcreteCategory.bijective_of_isIso (ψ.hom.app ⊤)).2.comp (hc d hd)).comp
    (ConcreteCategory.bijective_of_isIso ((λ_ L).inv.app ⊤)).2

end HodgeLean.Foundations.Library.Hilbert.GradedTwistSurjective

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over a Noetherian ring `R`, the graded section map `R[x₀, …, xₙ]_d → Γ(Z, O_Z(d))` of a closed
subscheme `ι : Z ⟶ ℙⁿ_R` is surjective in every large degree.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Ex. 5.9(b) (`S_d → Γ(X, O_X(d))` is
surjective for `d ≫ 0`), by Thm. III.5.2(b) (Serre vanishing) applied to `0 → I_Z → O → ι_* O_Z → 0`
(citation not checked against the text). -/
theorem gradedTwistSectionMap_surjective_eventually (R : Type) [CommRing R]
    [IsNoetherianRing R] {n : ℕ} {Z : Scheme.{0}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι] :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Function.Surjective (gradedTwistSectionMap ι d) := by
  obtain ⟨c, hc⟩ := GradedTwistSurjective.unit_twist_app_top_surjective_eventually R ι
  refine ⟨c, fun d hd => ?_⟩
  have hpoly : Function.Surjective (ProjectiveTwistSections.polynomialTwistingSectionLinear R n d) :=
    (projectiveTwistSectionEquiv R n d).surjective
  have e : ⇑(gradedTwistSectionMap ι d) =
      ⇑(gradedTwistPushforwardTopEquiv ι (ProjSpace.π R n)
          (QuotientTwistComparison.restrictedTwist ι d)) ∘
        ⇑(((pullbackPushforwardAdjunction ι).unit.app
          ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤) ∘
        ⇑(ProjectiveTwistSections.polynomialTwistingSectionLinear R n d) := rfl
  rw [e]
  exact ((gradedTwistPushforwardTopEquiv ι (ProjSpace.π R n)
    (QuotientTwistComparison.restrictedTwist ι d)).surjective.comp (hc d hd)).comp hpoly

example : ∃ d₀ : ℕ, ∀ d ≥ d₀, Function.Surjective
    (gradedTwistSectionMap (𝟙 (Proj (homogeneousSubmodule (Fin (1 + 1)) ℤ))) d) :=
  gradedTwistSectionMap_surjective_eventually ℤ _

#print axioms GradedTwistSurjective.unit_twist_app_top_surjective_eventually
#print axioms gradedTwistSectionMap_surjective_eventually

end HodgeLean.Foundations.Library.Hilbert
