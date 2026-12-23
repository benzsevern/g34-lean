module

public import HodgeLean.Foundations.Library.Hilbert.GradedTwistSectionsProofs
public import HodgeLean.Foundations.Library.Hilbert.GradedTwistSurjective

/-! # The degree-`d` part of the coordinate ring is `Γ(Z, O_Z(d))` for `d ≫ 0`

For a closed immersion `ι : Z ⟶ ℙⁿ_R`, let `J ι ⊆ R[x₀, …, xₙ]` be the homogeneous ideal of the
forms whose ratios `p / x_j ^ deg p` vanish on every chart `Z ∩ D₊(x_j)` (the saturated homogeneous
ideal of `Z`, `ClosedImmCech.J` of the ported Čech tree). Two statements about the graded section
map `gradedTwistSectionMap ι d : R[x]_d → Γ(Z, O_Z(d))` (`GradedTwistSectionsDefs`):
* `gradedTwistSectionMap_eq_zero_iff`: in every degree its kernel is `(J ι)_d` (body in
  `GradedTwistSectionsProofs`);
* `gradedTwistSectionMap_surjective_eventually`: for `R` Noetherian it is surjective for `d ≫ 0`
  (body in `GradedTwistSurjective`).
Derived here: `gradedTwistSectionMap_ker`, and `gradedTwistQuotient_equiv_eventually`, the
`R`-linear isomorphism `(R[x]/J ι)_d ≅ Γ(Z, O_Z(d))` for `d ≫ 0` sending the class of a form to its
section. No open targets. Not claimed: a bound on `d`, compatibility with base change
`R → R'`, a statement for a non-saturated presenting ideal, or the reading on the charts of the
H-hilb family (`chartIdeal`).
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (J)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The kernel of the graded section map of a closed subscheme `ι : Z ⟶ ℙⁿ_R` is, in every degree,
the degree-`d` part of the saturated homogeneous ideal `J ι` of `Z`: a form maps to zero in
`Γ(Z, O_Z(d))` exactly when its ratio `p / x_j ^ d` vanishes on every chart `Z ∩ D₊(x_j)`. Source:
Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Prop. 5.15 and Ex. 5.10 (the saturated
homogeneous ideal `Γ_*(I_Z)` is the kernel of `S → Γ_*(O_Z)`) (citation not checked against the
text); Stacks Project, Tag 01M3 (§27.8, sections of `O(d)` on the standard opens `D₊(x_j)`)
(citation not checked against the text). -/
theorem gradedTwistSectionMap_eq_zero_iff {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι] (d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    gradedTwistSectionMap ι d p = 0 ↔ (p : MvPolynomial (Fin (n + 1)) R) ∈ J ι :=
  GradedTwistSectionsProofs.gradedTwistSectionMap_eq_zero_iff_aux ι d p

/-- The kernel of the graded section map as a submodule: `(J ι)_d`. -/
theorem gradedTwistSectionMap_ker {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι] (d : ℕ) :
    LinearMap.ker (gradedTwistSectionMap ι d) =
      (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype := by
  ext p
  exact gradedTwistSectionMap_eq_zero_iff ι d p

/-- Over a Noetherian ring `R`, for a closed subscheme `ι : Z ⟶ ℙⁿ_R` with saturated homogeneous
ideal `J ι`, the degree-`d` part `(R[x]/J ι)_d` of its homogeneous coordinate ring is `R`-linearly
isomorphic to `Γ(Z, O_Z(d))` for every `d ≫ 0`, by the map sending the class of a form to its
section. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ex. II.5.9(b) (`S_d ≅ Γ(X, O_X(d))`
for `d ≫ 0`, `S` the saturated homogeneous coordinate ring) and Prop. II.5.15 (citation not checked
against the text); Stacks Project, Tag 0AG7 (citation not checked against the text). -/
theorem gradedTwistQuotient_equiv_eventually (R : Type) [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {Z : Scheme.{0}} (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R))
    [IsClosedImmersion ι] :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ∃ e : (homogeneousSubmodule (Fin (n + 1)) R d ⧸
          (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype) ≃ₗ[R]
        sectionModuleOverBase (ι ≫ ProjSpace.π R n)
          (QuotientTwistComparison.restrictedTwist ι d) ⊤,
        ∀ p, e (Submodule.Quotient.mk p) = gradedTwistSectionMap ι d p := by
  obtain ⟨d₀, hd₀⟩ := gradedTwistSectionMap_surjective_eventually R ι
  refine ⟨d₀, fun d hd => ⟨(Submodule.quotEquivOfEq _ _ (gradedTwistSectionMap_ker ι d).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (hd₀ d hd)), fun p => rfl⟩⟩

example : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∃ e : (homogeneousSubmodule (Fin (1 + 1)) ℤ d ⧸
        (J (𝟙 (Proj (homogeneousSubmodule (Fin (1 + 1)) ℤ)))).comap
          (homogeneousSubmodule (Fin (1 + 1)) ℤ d).subtype) ≃ₗ[ℤ]
      sectionModuleOverBase (𝟙 _ ≫ ProjSpace.π ℤ 1)
        (QuotientTwistComparison.restrictedTwist (𝟙 (Proj (homogeneousSubmodule (Fin (1 + 1)) ℤ))) d)
        ⊤,
      ∀ p, e (Submodule.Quotient.mk p) = gradedTwistSectionMap (𝟙 _) d p :=
  gradedTwistQuotient_equiv_eventually ℤ _

#print axioms gradedTwistSectionMap_eq_zero_iff
#print axioms gradedTwistSectionMap_ker
#print axioms gradedTwistQuotient_equiv_eventually

end HodgeLean.Foundations.Library.Hilbert
