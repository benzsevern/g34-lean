module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.Program.RelativeTorusKernel

/-! # The period lattice of a marked uniformization is a full lattice (unit D1)

`MarkedUniformization.lattice u`, the image of `b5_lattice`, is the `ℤ`-span of an `ℝ`-basis of the
cover `b5_V`: the classes `[1 ⊗ eᵢ]` of the standard basis form an `ℝ`-basis for a weight-one
filtration (`b2_latticeMap_basis`). Hence `Λu` is discrete and spans the cover over `ℝ`. Only the
weight-one condition `u.weightOne` is used, not the topology of `X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Program
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The period lattice is the `ℤ`-span of an `ℝ`-basis of the cover, namely the image of the
standard basis.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Prop. 1.1.3
(citation not checked against the text); `b2_latticeMap_basis`. -/
theorem exists_basis_lattice_eq_span (u : MarkedUniformization X) :
    ∃ c : Module.Basis (Fin u.rank) ℝ (b5_V (Fin u.rank → ℤ) u.filtration),
      u.lattice = Submodule.span ℤ (Set.range c) := by
  obtain ⟨c, hc⟩ := b2_latticeMap_basis (Pi.basisFun ℤ (Fin u.rank)) u.filtration u.weightOne
  refine ⟨c.map ((b2_coord ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration)).restrictScalars ℝ), ?_⟩
  have hrange : Set.range (c.map ((b2_coord ((ℂ ⊗[ℤ] (Fin u.rank → ℤ)) ⧸ u.filtration)).restrictScalars ℝ)) =
      Set.range (b5_lattice (Fin u.rank → ℤ) u.filtration ∘ Pi.basisFun ℤ (Fin u.rank)) := by
    congr 1
    funext i
    rw [Module.Basis.map_apply, hc]
    rfl
  show LinearMap.range (b5_lattice (Fin u.rank → ℤ) u.filtration) = _
  rw [hrange, LinearMap.range_eq_map, ← (Pi.basisFun ℤ (Fin u.rank)).span_eq,
    Submodule.map_span, ← Set.range_comp]

/-- **The period lattice is discrete.** Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §1.1 (citation not checked against the text); Mathlib `ZSpan` (the `ℤ`-span of an
`ℝ`-basis is discrete). -/
theorem discreteTopology_lattice (u : MarkedUniformization X) : DiscreteTopology u.lattice := by
  obtain ⟨c, hc⟩ := exists_basis_lattice_eq_span u
  rw [hc]
  infer_instance

/-- The period lattice of a marked uniformization is discrete.
Source: `discreteTopology_lattice`. -/
instance instDiscreteTopologyLattice (u : MarkedUniformization X) : DiscreteTopology u.lattice :=
  discreteTopology_lattice u

/-- **The period lattice spans the cover over `ℝ`.** Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text); Mathlib `ZSpan.span_top`.
-/
theorem isZLattice_lattice (u : MarkedUniformization X) : IsZLattice ℝ u.lattice := by
  obtain ⟨c, hc⟩ := exists_basis_lattice_eq_span u
  exact ⟨by rw [hc]; exact ZSpan.span_top c⟩

/-- The period lattice of a marked uniformization is a full lattice.
Source: `isZLattice_lattice`. -/
instance instIsZLatticeLattice (u : MarkedUniformization X) : IsZLattice ℝ u.lattice :=
  isZLattice_lattice u

example (u : MarkedUniformization X) :
    Submodule.span ℝ (u.lattice : Set (b5_V (Fin u.rank → ℤ) u.filtration)) = ⊤ :=
  IsZLattice.span_top

end MarkedUniformization

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.discreteTopology_lattice
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.MarkedUniformization.isZLattice_lattice
