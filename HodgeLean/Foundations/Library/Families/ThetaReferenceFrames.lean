module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleCube

/-! # Reading sections in the reference hyperplane frames -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    {M : X.left.Modules} (P : M.ProjPresentation X.hom n)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V (Fin u.rank → ℤ) u.filtration)
local notation "theta" => (b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ)

/-- Evaluation in reference frames, including the restrictions to smaller opens used in basis changes.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.1 and 4.1
(checked against source). -/
def SectionEquivInReferenceSubframes
    (t : Scheme.Modules.sectionModuleOverBase X.hom M ⊤ ≃ₗ[ℂ]
      b5_sections Λ u.filtration u.weightOne Q 3) : Prop :=
  ∀ (s : Γ(M, ⊤)) (i : Fin (n + 1)) (W : X.left.Opens),
    W ≤ basisChart hQ e b i → ∀ (r : Γ(X.left, W)),
    r • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (P.σ i) =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s →
    ∀ z : V, referenceCover hQ e z ∈ Point.overOpen W →
      (t s).val z = (b i).val z * Point.evaluate W r (referenceCover hQ e z)

/-- The normalized reference coordinates turn coefficient evaluation into the desired global
linear equivalence. The local formula uses the actual restricted sections of the presentation.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.1 and 4.1,
and Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 1
(checked against source). -/
theorem sectionEquiv_of_referenceSubframes
    (hGAGA : GAGALineGlobalSectionSurjectivity) (C : ReferenceFactorCoordinates X u Q a b P)
    (hM : M.IsInvertible)
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) = theta z) :
    ∃ t : Scheme.Modules.sectionModuleOverBase X.hom M ⊤ ≃ₗ[ℂ]
      b5_sections Λ u.filtration u.weightOne Q 3,
        SectionEquivInReferenceSubframes u Q hQ e b P t := by
  obtain ⟨t, ht⟩ := sections_of_translatedFactor u Q 3 a hGAGA hM C.coordinates
  refine ⟨t, ?_⟩
  intro s i W _ r hs z hz
  have hcover : referenceCover hQ e z = u.cover (z + a) := by
    change Point.map e.inv (theta z) = _
    rw [← he]
    change (u.cover (z + a) ≫ e.hom) ≫ e.inv = _
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  let U := complexPointOpen X W
  have hzU : u.cover (z + a) ∈ U := hcover ▸ hz
  let zU : u.domain a U := ⟨z, hzU⟩
  obtain ⟨g, hg, hm⟩ := analytifyGlobalSection_restrict_smul X M W r (P.σ i) s hs
  let res := ((analytifyModules X).obj M).val.map (homOfLE (le_top : U ≤ ⊤)).op
  let sA := analytifyGlobalSection X M s
  let pA := analytifyGlobalSection X M (P.σ i)
  have hresS : (C.coordinates.sections U (res sA)).val zU =
      (C.coordinates.sections ⊤ sA).val ⟨z, trivial⟩ :=
    C.coordinates.restrict (le_top : U ≤ ⊤) sA zU
  have hresP : (C.coordinates.sections U (res pA)).val zU = (b i).val z :=
    (C.coordinates.restrict (le_top : U ≤ ⊤) pA zU).trans (C.basis_value i z)
  calc
    _ = (C.coordinates.sections ⊤ sA).val ⟨z, trivial⟩ := ht s z
    _ = (C.coordinates.sections U (res sA)).val zU := hresS.symm
    _ = (C.coordinates.sections U (g • res pA)).val zU :=
      congrArg (fun w ↦ (C.coordinates.sections U w).val zU) hm.symm
    _ = Point.evaluate W r (u.cover (z + a)) * (C.coordinates.sections U (res pA)).val zU :=
      (C.coordinates.smul U g (res pA) zU).trans
        (congrArg (fun x ↦ x * (C.coordinates.sections U (res pA)).val zU)
          (hg ⟨u.cover (z + a), hzU⟩))
    _ = _ := by rw [hresP, hcover, mul_comm]

/-- The specified reference chart formula is the full-chart case of the comparison.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1,
and Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 1
(checked against source). -/
theorem sectionEquiv_of_referenceCharts
    (hGAGA : GAGALineGlobalSectionSurjectivity) (C : ReferenceFactorCoordinates X u Q a b P)
    (hM : M.IsInvertible)
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) = theta z) :
    ∃ t : Scheme.Modules.sectionModuleOverBase X.hom M ⊤ ≃ₗ[ℂ]
      b5_sections Λ u.filtration u.weightOne Q 3, SectionEquivInFrames hQ e b P t := by
  obtain ⟨t, ht⟩ := sectionEquiv_of_referenceSubframes u Q hQ a e b P hGAGA C hM he
  exact ⟨t, fun s i r hr z hz ↦ ht s i _ le_rfl r hr z
    (((referenceThetaCharts hQ e).chart_mem b i z).mpr hz)⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.sectionEquiv_of_referenceSubframes
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.sectionEquiv_of_referenceCharts
