module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModelProofs

/-! # The zero-shift marking of the retained G34 cubic theta model

Implication from the native uniformization and the retained cubic frame.
The comparison concerns the marked fibre and its selected projective map. -/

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

/-- Transport the native integral basis, cover and cubic theta basis to the marked model.
Source: G34 v1.5, §2.1 and §6 proof of the transfer theorem, and Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3, §4.1 and Cor. 4.5.3
(checked against source). -/
theorem exists_graphMarkedThetaModel (m : wtr_Domain 4) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    let J := (c.chart.2.2 p₀).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
    ∃ (u : MarkedUniformization X[m])
      (ν : Λ₀ ≃ₗ[ℤ] (Fin u.rank → ℤ))
      (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
      (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
      (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
      (b : Module.Basis (Fin (c.n + 1)) ℂ
        (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
      (hrank : Module.finrank ℤ Λ₀ = Module.finrank ℤ (Fin u.rank → ℤ)),
      (∀ i, ν (Module.finBasis ℤ Λ₀ i) =
        Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i)) ∧
      (∀ l l', Q (ν l) (ν l') = E₀ l l') ∧
      (∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ u.filtration (ν l)) ∧
      (∀ v, u.cover (t v) = graphPoint m v) ∧
      (∀ z, Point.map e.hom (u.cover (z + 0)) = b5_thetaCover _ u.filtration u.weightOne Q hQ z) ∧
      (∀ i v, (b i).val (t v) = (c.basis p₀ i).val (graphThetaCoordinates m v)) ∧
      J = e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b :=
  exists_graphMarkedThetaModel_aux m

end HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel

#print axioms HodgeLean.Foundations.Program.G34Native.G34GraphMarkedThetaModel.exists_graphMarkedThetaModel
