module
-- shake: keep-all

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechShiftedFractions
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.FrameSectionEquivalence
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames

/-! # Degree-shifted quotient sections on the standard affine cover -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι finsetInf_basicOpen quotSecEquiv)

namespace HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}

local notation "P" => Proj (homogeneousSubmodule (Fin (n + 1)) R)
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R

/-- The pullback of the degree-d twist to the closed subscheme.
Source: Stacks Project, Lemma 27.13.7 (checked against source). -/
abbrev restrictedTwist (ι : Z ⟶ P) (d : ℕ) : Z.Modules :=
  (Scheme.Modules.pullback ι).obj ((ProjSpace.twistingSheaf R n).tensorPow d)

example (ι : Z ⟶ P) : Z.Modules :=
  restrictedTwist ι 1

/-- The inverse image of the standard intersection indexed by a finite set.
Source: Stacks Project, Lemma 27.13.7 and Lemma 31.32.1 (checked against source). -/
abbrev chart (ι : Z ⟶ P) (s : Finset (Fin (n + 1))) : Z.Opens :=
  ι ⁻¹ᵁ Proj.basicOpen 𝒜 (∏ j ∈ s, (X j : MvPolynomial (Fin (n + 1)) R))

example (s : Finset (Fin (n + 1))) : (Proj 𝒜).Opens :=
  chart (𝟙 P) s

/-- Inclusion of index sets gives reverse inclusion of intersections.
Source: Stacks Project, Lemma 31.32.1 (checked against source). -/
theorem chart_le (ι : Z ⟶ P) [IsClosedImmersion ι]
    {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) : chart ι t ≤ chart ι s := by
  unfold chart
  rw [← finsetInf_basicOpen ι, ← finsetInf_basicOpen ι]
  exact biInf_mono hst

example (ι : Z ⟶ P) [IsClosedImmersion ι] (s : Finset (Fin (n + 1))) :
    chart ι s ≤ chart ι s :=
  chart_le ι (fun _ h => h)

/-- Each inverted coordinate contains the chart intersection in its standard open.
Source: Stacks Project, Lemma 31.32.1 (checked against source). -/
theorem chart_le_coordinate (ι : Z ⟶ P) {s : Finset (Fin (n + 1))}
    {j : Fin (n + 1)} (hj : j ∈ s) :
    chart ι s ≤ ι ⁻¹ᵁ ProjSpace.standardOpen R n j := by
  unfold chart
  rw [← finsetInf_basicOpen ι]
  exact iInf_le_of_le j (iInf_le _ hj)

/-- The adjunction unit pulls the coordinate-power section back to the subscheme.
Source: Stacks Project, Lemma 27.13.7 and Lemma 31.32.1 (checked against source). -/
abbrev coordinateFrame (ι : Z ⟶ P) (d : ℕ) (j : Fin (n + 1)) :
    Γ(restrictedTwist ι d, ⊤) :=
  ((pullbackPushforwardAdjunction ι).unit.app
      ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤
    (tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)

/-- The pulled-back coordinate-power section is a frame wherever its coordinate is inverted.
Source: Stacks Project, Lemma 31.32.1 (checked against source). -/
theorem coordinateFrame_isFrameOn (ι : Z ⟶ P) (d : ℕ) (j : Fin (n + 1)) :
    IsFrameOn (coordinateFrame ι d j) (ι ⁻¹ᵁ ProjSpace.standardOpen R n j) := by
  intro U hU hV
  exact bijective_smul_unit_app_of_bijective_smul ι _
    (tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)
    (fun W hW => (IsFrameOn.tensorPowSection_monoidalV2
      (ProjSpace.isFrameOn_twistingCoordinateSection R n j) d) (le_top : W ≤ ⊤) hW) U hV

example (ι : Z ⟶ P) (j : Fin (n + 1)) :
    Γ(restrictedTwist ι 1, ⊤) :=
  coordinateFrame ι 1 j

/-- The quotient chart comparison in a specified inverted coordinate frame.
Source: Stacks Project, Lemma 31.32.1, local trivialization by a homogeneous
coordinate (checked against source). -/
def chartEquivAt (ι : Z ⟶ P) [IsClosedImmersion ι] (d : ℕ)
    {s : Finset (Fin (n + 1))} {j : Fin (n + 1)} (hj : j ∈ s) :
    ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s ≃ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d) (chart ι s) :=
  ((ProjSpaceCech.GradedModule.coordinateShiftEquiv (Dι ι) d j hj).trans
    (quotSecEquiv ι s ⟨j, hj⟩)).trans
      (IsFrameOn.sectionEquivOverBase (ι ≫ ProjSpace.π R n)
        (coordinateFrame_isFrameOn ι d j) le_top (chart_le_coordinate ι hj))

example (ι : Z ⟶ P) [IsClosedImmersion ι] (j : Fin (n + 1)) :
    ProjSpaceCech.GradedModule.sec ((Dι ι).shift (1 : ℤ)) {j} ≃ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι 1) (chart ι {j}) :=
  chartEquivAt ι 1 (Finset.mem_singleton_self j)

#print axioms chartEquivAt

/-- A comparison of the degree-d localized quotient and the actual restricted
twist on each nonempty standard intersection, commuting with every localization
and restriction between those intersections.
Source: Stacks Project, Lemma 27.13.7, Lemma 31.32.1 and Section 30.2
(checked against source). -/
structure ChartComparison (ι : Z ⟶ P) [IsClosedImmersion ι] (d : ℕ) where
  equiv (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    ProjSpaceCech.GradedModule.sec ((Dι ι).shift (d : ℤ)) s ≃ₗ[R]
      sectionModuleOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d) (chart ι s)
  face {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) (hs : s.Nonempty) :
    (equiv t (hs.mono hst)).toLinearMap ∘ₗ
        ProjSpaceCech.GradedModule.secIncl ((Dι ι).shift (d : ℤ)) hst =
      sectionRestrictionOverBase (ι ≫ ProjSpace.π R n) (restrictedTwist ι d) (chart_le ι hst) ∘ₗ
        (equiv s hs).toLinearMap

example (ι : Z ⟶ P) [IsClosedImmersion ι] : Type u :=
  ChartComparison ι 1

end HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
