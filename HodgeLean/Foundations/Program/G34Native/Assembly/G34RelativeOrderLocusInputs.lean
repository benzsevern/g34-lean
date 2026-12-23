module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RelativeOrderLocusInputsProofs

/-! # Chart-level C2a inputs from W2

These supply the representer and the torsion parameter over the given chart.
The generator restriction and the closed immersion are C2a's comparison.
G34 v1.5, §2.1 (TeX line 150) uses lattices stable under the maximal order
`ℤ[ω]`, with `ω` as in §9 (line 530). The G34 family's lattice `Λ` is stable
under the index-two suborder `ℤ[√−3]`. On its first basis vector, the action
of `ω = (√−3 − 1)/2` has a half-integral coordinate. The lattice is
`K`-isogenous to the maximal-order-stable lattice `ℤ[ω] · Λ`. Theorem A uses
isogeny invariance in `lem:isogeny` (TeX lines 153–160), formalized as
`HodgeLean.Papers.wtr_weilAlg_iff_of_KIsog`. -/

@[expose] public noncomputable section

open AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperModuliA2W

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "spec(" f ")" => Spec.map (CommRingCat.ofHom f)

/-- The finite affine Weil representer on a supplied G34 chart.
Source: G34 v1.5, §2.1 (TeX line 150); FLT at 6e837e75 (2026),
Thm. `QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`. -/
theorem exists_finite_affine_weil_representer {S : Type} [CommRing S] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] {n : ℕ} (hn : 3 ≤ n)
    (X : PolarisedAbelianScheme 8 (g34N + 1) n S)
    (hTheta : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X) :
    ∃ (B₀ : Type) (_ : CommRing B₀) (_ : Algebra ℂ B₀) (a : S →ₐ[ℂ] B₀)
      (pt : ∀ (C : Type) [CommRing C] (r : S →+* C) (Y : PolarisedAbelianScheme 8 (g34N + 1) n C),
        PolarisedAbelianScheme.IsPullback r X Y → WeilStructure O star 4 Y →
          SchemeHomOver (spec(r)) (spec(a.toRingHom))),
      a.toRingHom.Finite ∧ WeilStructure.Represents O star 4 X (spec(a.toRingHom)) pt :=
  G34RelativeOrderLocusInputsProofs.exists_finite_affine_weil_representer_aux hn X hTheta

#print axioms exists_finite_affine_weil_representer
end HodgeLean.Foundations.Program.G34Native
