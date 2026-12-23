module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedRationalComparison

@[expose] public section

/-! Rational dual marking for Hermitian determinant transport. -/
noncomputable section
set_option maxRecDepth 8000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.AppellHumbert
namespace HodgeLean.Foundations.Program
set_option maxHeartbeats 400000 in
/-- The quadratic action on the rational dual of the integral lattice.
Source: Birkenhake–Lange, §9.6; precomposition on the dual representation. -/
def weil_lattice_dualAction (Λ : Type) [AddCommGroup Λ]
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x) :
    {T : Module.End ℚ (b2b_dual Λ) // T ∘ₗ T = (-3 : ℚ) • LinearMap.id} :=
  ⟨b60b_dualPrecomp J, by
    ext f x
    change f (J (J x)) = -3 * f x
    rw [hJ, map_zsmul]
    norm_num⟩

variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (E : LinearMap.BilinForm ℤ Λ) (hE : b2_IsRiemannForm Λ F E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : F ≤ F.comap (b2_cplxMap J))
local notation "P" => weil_marked_torus Λ F hF E hE J hJ hJF
local notation "e" => weil_marked_integralMarking Λ F hF E hE J hJ hJF
local notation "Q" => b4b_transportForm Λ (g32t_Sixfold.X (weil_marked_torus Λ F hF E hE J hJ hJF)) (weil_marked_integralMarking Λ F hF E hE J hJ hJF) E
variable (hskew : ∀ x y, E (J x) y = -E x (J y))

local notation "g" => weil_marked_cohomologyEquiv Λ F hF E hE J hJ hJF
local notation "hω" => weil_marked_torus_nondegenerate Λ F hF E hE J hJ hJF
local notation "Ω" => polarizationForm
  (torusCohomology_cupProductOf (g32t_Sixfold.X (weil_marked_torus Λ F hF E hE J hJ hJF)))
  (weil_marked_torus_nondegenerate Λ F hF E hE J hJ hJF)

include F hF hE J hJ hJF in
set_option maxHeartbeats 400000 in
/-- The rational-dual trace pairing is alternating under the retained marking.
Source: Birkenhake–Lange, §§1.3, 9.6. -/
theorem weil_marked_dual_alt : (b2b_dualForm Λ E).IsAlt := by
  intro x
  rw [← weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF]
  exact isAlt_polarizationForm _ _ _

include F hF hE J hJ hJF in
set_option maxHeartbeats 400000 in
/-- The rational-dual trace pairing is nondegenerate under the retained marking.
Source: Birkenhake–Lange, §§1.3, 9.6. -/
theorem weil_marked_dual_nondegenerate : (b2b_dualForm Λ E).Nondegenerate := by
  have hn := nondegenerate_polarizationForm
    (torusCohomology_cupProductOf (P).X) hω
  constructor
  · intro x hx
    apply (g).injective
    rw [map_zero]
    apply hn.1
    intro y
    obtain ⟨z, rfl⟩ := (g).surjective y
    exact (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF x z).trans (hx z)
  · intro y hy
    apply (g).injective
    rw [map_zero]
    apply hn.2
    intro x
    obtain ⟨z, rfl⟩ := (g).surjective x
    exact (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF z y).trans (hy z)

include F hF hE hJF hskew in
set_option maxHeartbeats 400000 in
/-- Rosati skewness transports to the rational dual of the original integral lattice.
Source: Birkenhake–Lange, §§5.2, 9.6; van Geemen, LNM 1594, §5.4. -/
theorem weil_marked_dual_skew (x y : b2b_dual Λ) :
    b2b_dualForm Λ E ((weil_lattice_dualAction Λ J hJ).1 x) y =
      -b2b_dualForm Λ E x ((weil_lattice_dualAction Λ J hJ).1 y) := by
  have hs := (isRosatiSkew_iff_dualForm hω (P).W.J).1
    (weil_marked_rosati_model Λ F hF E hE J hJ hJF hskew)
  change b2b_dualForm Λ E (b60b_dualPrecomp J x) y =
    -b2b_dualForm Λ E x (b60b_dualPrecomp J y)
  calc
    _ = Ω ((g) (b60b_dualPrecomp J x)) ((g) y) :=
      (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF _ _).symm
    _ = Ω ((P).W.J ((g) x)) ((g) y) := by
      rw [weil_marked_cohomologyEquiv_action]
    _ = -Ω ((g) x) ((P).W.J ((g) y)) := hs _ _
    _ = -b2b_dualForm Λ E x (b60b_dualPrecomp J y) := by
      rw [← weil_marked_cohomologyEquiv_action Λ F hF E hE J hJ hJF y]
      exact congrArg Neg.neg (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF _ _)

set_option maxHeartbeats 400000 in
/-- The geometric Hermitian discriminant equals that of the original rational dual model.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §§9.4–9.6. -/
theorem weil_marked_discriminant :
    weilDatumClass (finiteBetti_abelian (P).X)
      (spec_bettiDeRhamIso_abelian (P).X) (hodgeDecomposition_of_abelian (P).X)
      (torusCohomology_cupProductOf (P).X) (P).W hω
      (weil_marked_rosati_model Λ F hF E hE J hJ hJF hskew) =
    WeilHermitian.weilDetClass (b2b_dualForm Λ E) (weil_lattice_dualAction Λ J hJ)
      (weil_marked_dual_skew Λ F hF E hE J hJ hJF hskew)
      (weil_marked_dual_alt Λ F hF E hE J hJ hJF)
      (weil_marked_dual_nondegenerate Λ F hF E hE J hJ hJF) := by
  letI := (torusCohomology_cupProductOf (P).X).finite
  letI : Module.Finite ℚ (b2b_dual Λ) := Module.Finite.of_injective (g).toLinearMap (g).injective
  exact weilDetClass_equiv (weil_lattice_dualAction Λ J hJ)
    ⟨(P).W.J, (P).W.J_sq⟩ (b2b_dualForm Λ E) Ω g
    (weil_marked_cohomologyEquiv_action Λ F hF E hE J hJ hJF)
    (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF)
    (weil_marked_dual_skew Λ F hF E hE J hJ hJF hskew)
    ((isRosatiSkew_iff_dualForm hω (P).W.J).1
      (weil_marked_rosati_model Λ F hF E hE J hJ hJF hskew))
    (weil_marked_dual_alt Λ F hF E hE J hJ hJF) (isAlt_polarizationForm _ _)
    (weil_marked_dual_nondegenerate Λ F hF E hE J hJ hJF)
    (nondegenerate_polarizationForm _ _)

#print axioms weil_marked_discriminant
#print axioms weil_marked_dual_skew
#print axioms weil_marked_dual_alt
#print axioms weil_marked_dual_nondegenerate
end HodgeLean.Foundations.Program
