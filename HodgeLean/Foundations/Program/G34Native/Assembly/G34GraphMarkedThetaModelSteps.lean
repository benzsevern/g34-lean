module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModelStepsProofs

/-! # The marked cubic cover and the identification of its selected projective map

Implication from the retained G34 frame. The first statement transports its
integral marking and its cubic sections. The second compares the maps once
their covers and evaluations match. -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Λ₀" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E₀" => weil_period_E (weil_period_diag 3 1)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "graphPoint" => fun m v ↦
  theta m (QuotientAddGroup.mk (Submodule.mkQ (filtration m) (graphQuotientLift v)))

/-- Transport the native marked cover and its cubic sections by the integral basis change.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and §4.1,
and G34 v1.5, §2.1 (checked against source). -/
theorem exists_graphMarkedThetaCoverBasis (m : wtr_Domain 4) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    ∃ (u : MarkedUniformization X[m])
      (ν : Λ₀ ≃ₗ[ℤ] (Fin u.rank → ℤ))
      (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
      (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
      (b : Module.Basis (Fin (c.n + 1)) ℂ
        (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
      (hrank : Module.finrank ℤ Λ₀ = Module.finrank ℤ (Fin u.rank → ℤ)),
      (∀ i, ν (Module.finBasis ℤ Λ₀ i) =
        Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i)) ∧
      (∀ l l', Q (ν l) (ν l') = E₀ l l') ∧
      (∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ u.filtration (ν l)) ∧
      (∀ v, u.cover (t v) = graphPoint m v) ∧
      ∀ i v, (b i).val (t v) = (c.basis p₀ i).val (graphThetaCoordinates m v) :=
  exists_graphMarkedThetaCoverBasis_aux m

/-- The chart and the theta basis give the same scheme map by their evaluations on the marked cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and Cor. 4.5.3
(checked against source). -/
theorem graphMarkedThetaModel_selectedMap_eq (m : wtr_Domain 4) (u : MarkedUniformization X[m])
    (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (b : Module.Basis (Fin ((graphCubeFrameAt m).n + 1)) ℂ
      (b5_sections _ u.filtration u.weightOne Q 3))
    (hcover : ∀ v, u.cover (t v) = graphPoint m v)
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover _ u.filtration u.weightOne Q hQ z)
    (hvalue : ∀ i v, (b i).val (t v) =
      ((graphCubeFrameAt m).basis ⟨m, (graphCubeFrameAt m).center_mem⟩ i).val
        (graphThetaCoordinates m v)) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    (c.chart.2.2 p₀).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom =
      e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b :=
  graphMarkedThetaModel_selectedMap_eq_aux m u t Q hQ e b hcover he hvalue

end HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel

#print axioms HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel.exists_graphMarkedThetaCoverBasis
#print axioms HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel.graphMarkedThetaModel_selectedMap_eq
