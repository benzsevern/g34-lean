module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedHodgeTransport

@[expose] public section

/-! Positivity of the retained marked polarization in every rank. -/
noncomputable section
set_option maxRecDepth 8000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.AppellHumbert
namespace HodgeLean.Foundations.Program
variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (E : LinearMap.BilinForm ℤ Λ) (hE : b2_IsRiemannForm Λ F E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : F ≤ F.comap (b2_cplxMap J))
local notation "P" => weil_marked_torus Λ F hF E hE J hJ hJF
local notation "e" => weil_marked_integralMarking Λ F hF E hE J hJ hJF
local notation "Q" => b4b_transportForm Λ (g32t_Sixfold.X (weil_marked_torus Λ F hF E hE J hJ hJF)) (weil_marked_integralMarking Λ F hF E hE J hJ hJF) E
variable (hskew : ∀ x y, E (J x) y = -E x (J y))

set_option maxHeartbeats 400000 in
/-- The original integral Riemann form induces a positive cohomological polarization.
Source: Birkenhake–Lange, §§1.3, 2.2 and Theorem 4.5.1. -/
theorem weil_marked_positive :
    PolarizationPositive (finiteBetti_abelian (P).X)
      (spec_bettiDeRhamIso_abelian (P).X)
      (hodgeDecomposition_of_abelian (P).X)
      (torusCohomology_cupProductOf (P).X)
      (weil_marked_torus_nondegenerate Λ F hF E hE J hJ hJF) := by
  exact weil_riemann_polarization_positive (P).X Q
    (weil_marked_form_riemann Λ F hF E hE J hJ hJF)

#print axioms weil_marked_positive
end HodgeLean.Foundations.Program
