module

public import HodgeLean.Adapters.AbelianEndomorphismsDefs
public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.ComplexSheafSingular
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Program.HurwitzTransportDefs
public import HodgeLean.Foundations.Program.PathCoverFamilyDefs
public import HodgeLean.Foundations.Program.PrymFamilyB4Defs
public import HodgeLean.Foundations.Program.PrymSelectedRealizationDefsInterfaces
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProofsInterfaces
public import HodgeLean.Foundations.Symplectic
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.RealDefs.F1569

@[expose] public section


/-! # Retained G32 fibre realization: first stage

Implication from retained cover data, and where needed its Nielsen membership,
to algebraic deck maps, multiplicities, theta polarization and the Prym image comparison.
The image comparison identifies rational cohomology of the algebraic image with
that of the already retained analytic fibre. The rho statement locates that image.
This first stage does not construct `g32p_Cover`: central Weil compatibility and
primitive cyclotomic factors require further statements, as listed in the scope note.
It uses neither Schoen classes nor Milne invariants.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program
attribute [local instance] b65z_SharedFamily.topC b65z_SharedFamily.chartC
  b65z_SharedFamily.manC b65z_SharedFamily.t2C b65z_SharedFamily.compactC
  b65z_SharedFamily.connectedC b65z_SharedFamily.actionC b65z_SharedFamily.fibreChart
  b65z_SharedFamily.fibreMan b65z_SharedFamily.fibreT2 b65z_SharedFamily.fibreCompact
  b65z_SharedFamily.fibreConnected

/-- Inverse deck transformations induce algebraic group endomorphisms of the specified Jacobian.
Source: Birkenhake–Lange, §11.4 and Proposition 1.2.1; Serre, GAGA, §3, Proposition 13. -/
theorem g32x_deck_realization {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group}
    (D : b65z_SharedFamily c g) (t : b6t_polydisc c) :
    ∃ f : g32p_G → AbelianEnd (g32x_J D t),
      ∀ a, homPullback (f a).hom 1 = g32x_deck D t a :=
  g32x_deck_realization_aux D t

/-- The rationally identified deck maps have the composition convention of the realization record.
Source: Birkenhake–Lange, §1.2 (faithfulness of the rational representation) and §11.4. -/
theorem g32x_deck_laws {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group}
    (D : b65z_SharedFamily c g) (t : b6t_polydisc c)
    (f : g32p_G → AbelianEnd (g32x_J D t))
    (hf : ∀ a, homPullback (f a).hom 1 = g32x_deck D t a) :
    (f 1).hom = 𝟙 (g32x_J D t) ∧
      ∀ a b, (f (a * b)).hom = (f a).hom ≫ (f b).hom :=
  g32x_deck_laws_aux D t f hf

/-- Chevalley–Weil multiplicities for the algebraized retained cover fibre.
Source: G32 v0.16, Proposition 3.1 and Definition 3.5; `b4_chevalleyWeil_top`. -/
theorem g32x_multiplicity {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group}
    (D : b65z_SharedFamily c g) (t : b6t_polydisc c)
    (hg : g32h_Nielsen (fun j ↦ b4b_toMatrix (g j)))
    (f : g32p_G → AbelianEnd (g32x_J D t))
    (hf : ∀ a, homPullback (f a).hom 1 = g32x_deck D t a) :
    ∀ τ : FDRep ℂ g32p_G, Simple τ → (∃ a, τ.ρ a ≠ 1) →
      g32p_multiplicity (fun a ↦ (f a).hom) τ = g32p_cwMult τ :=
  g32x_multiplicity_aux D t hg f hf

/-- The original theta class is positive, nondegenerate and invariant under the identified deck maps.
Source: Birkenhake–Lange, §11.2; `b4_intersectionForm_invariant`, `b63g4_abelian_positive`. -/
theorem g32x_theta_invariant {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group}
    (D : b65z_SharedFamily c g) (t : b6t_polydisc c)
    (f : g32p_G → AbelianEnd (g32x_J D t))
    (hf : ∀ a, homPullback (f a).hom 1 = g32x_deck D t a) :
    ∃ hn : IsNondegenerate
        (polarizationVec (torusCohomology_cupProductOf (g32x_J D t)) (g32x_theta D t)),
      PolarizationPositive (finiteBetti_abelian (g32x_J D t))
        (spec_bettiDeRhamIso_abelian (g32x_J D t))
        (hodgeDecomposition_of_abelian (g32x_J D t))
        (torusCohomology_cupProductOf (g32x_J D t)) hn ∧
      ∀ a, homPullback (f a).hom 2 (g32x_theta D t) = g32x_theta D t :=
  g32x_theta_invariant_aux D t f hf

/-- The primitive projector image lies in the sum of the natural and conjugate isotypic blocks.
Source: G32 v0.16, Definition 3.2; Serre, Linear Representations of Finite Groups, §2.6, Theorem 8. -/
theorem g32x_rho_image {c : Fin 10 → ℂ} {g : Fin 13 → b4b_Group}
    (D : b65z_SharedFamily c g) (t : b6t_polydisc c)
    (f : g32p_G → AbelianEnd (g32x_J D t))
    (hf : ∀ a, homPullback (f a).hom 1 = g32x_deck D t a) :
    ∀ x ∈ LinearMap.range (g32x_projector D t),
      g32p_rhoProjector (fun a ↦ (f a).hom) ((1 : ℂ) ⊗ₜ[ℚ] x) =
        (1 : ℂ) ⊗ₜ[ℚ] x :=
  g32x_rho_image_aux D t f hf

end HodgeLean.Foundations.Program
