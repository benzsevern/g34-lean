module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliWire1Proofs

/-! # HM-WIRE.1: continuity of the classifying map into ℳ from continuity into the Weil-type moduli `MK`

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ is a smooth connected quasi-projective variety, here a
connected component of the Weil-type moduli `MK`) and thm:transfer l.371 (the image of `z` in ℳ); checked against
source.

- `continuous_paperModuliClassifyingMap_of_continuous` (HM-WIRE.1): if the classifying map `weilClassifyingMap`
  of the Weil pairs of the G34 fibres into `MK` is continuous (analytic topology on complex points), then so is its
  lift `paperModuliClassifyingMap` into ℳ (M3, defined when the classifying points lie on the component, `hmem`).

Consumer: HM-WIRE, which feeds this into A2's `hcont` (`g34HModFamilyFibreIso_paperModuli`), with `hmem` from M3b
(`weilClassifyingMap_mem_component`). Body: `G34PaperModuliWire1Proofs` (Mathlib `IsOpenImmersion.lift_fac` and the
upstream open embedding `ComplexPoint.isOpenEmbedding_map_open`). Checks: `G34PaperModuliWire1Checks`.

Scope: the continuity transfer only. Continuity into `MK` itself and the existence of `MK`
(W3) are not claimed here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuli

local notation "B" => wtr_Domain 4

/-- HM-WIRE.1 (one step): continuity into `MK` gives continuity of the lifted classifying map into ℳ. Source: G34
v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and thm:transfer l.371 (checked against source).
Source: Mathlib `IsOpenImmersion.lift_fac`, `Topology.IsInducing.continuous_iff`; HodgeConjecture (Paul-Lez,
upstream `2ead713`) `AlgebraicGeometry.ComplexPoint.isOpenEmbedding_map_open`. -/
theorem continuous_paperModuliClassifyingMap_of_continuous {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)} [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (hcK : Continuous (weilClassifyingMap ptK obj hQ w)) :
    Continuous (paperModuliClassifyingMap ptK obj hQ w hmem) :=
  G34PaperModuliWire1Proofs.continuous_paperModuliClassifyingMap_of_continuous_aux ptK obj hQ w hmem hcK

/-- Example: with `hmem` supplied by M3b (`weilClassifyingMap_mem_component`), continuity into `MK` alone gives
continuity of the classifying map into ℳ. -/
example {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)} [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hcK : Continuous (weilClassifyingMap ptK obj hQ w)) :
    Continuous (paperModuliClassifyingMap ptK obj hQ w
      (weilClassifyingMap_mem_component ptK obj hQ w hcK)) := by
  exact continuous_paperModuliClassifyingMap_of_continuous ptK obj hQ w _ hcK

end HodgeLean.Foundations.Program.G34Native.G34PaperModuli

end
