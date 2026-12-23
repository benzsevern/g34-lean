module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuli
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

/-! # HM-WIRE.1 body: continuity of the classifying map into ℳ from continuity into `MK`

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ is a connected component of the Weil-type moduli) and
thm:transfer l.371 (the image of `z` in ℳ); checked against source.
Mathlib open-immersion lift (`IsOpenImmersion.lift`).

Proof of `G34PaperModuli.continuous_paperModuliClassifyingMap_of_continuous` (`G34PaperModuliWire1`). ℳ is
the open subscheme `paperModuliOpens` of `MK` with structure map `ι ≫ πK`, which is the upstream
`ComplexPoint.openScheme (Over.mk πK) (paperModuliOpens …)` on the nose. The classifying map into ℳ is the
`IsOpenImmersion.lift` of `weilClassifyingMap`, so composing it with the inclusion gives back `weilClassifyingMap`
(`map_openInclusion_paperModuliClassifyingMap`, from `IsOpenImmersion.lift_fac`). The inclusion induces an open
embedding on complex points (`ComplexPoint.isOpenEmbedding_map_open`, HodgeConjecture upstream), hence an inducing
map, and a map into an inducing target is continuous when its composite is.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Program.G34Native.G34PaperModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliWire1Proofs

local notation "B" => wtr_Domain 4

/-- The classifying map into ℳ followed by the open inclusion of ℳ into `MK` is the classifying map into `MK`
(Mathlib `IsOpenImmersion.lift_fac`). -/
theorem map_openInclusion_paperModuliClassifyingMap {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)} [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base) (m : B) :
    AlgebraicGeometry.Point.map
        (AlgebraicGeometry.ComplexPoint.openInclusion (Over.mk πK)
          (paperModuliOpens (MK := MK) ptK obj hQ w))
        (paperModuliClassifyingMap ptK obj hQ w hmem m) =
      weilClassifyingMap ptK obj hQ w m := by
  refine Over.OverMorphism.ext ?_
  exact IsOpenImmersion.lift_fac (paperModuliOpens ptK obj hQ w).ι (weilClassifyingMap ptK obj hQ w m).left
    (hmem m)

/-- Body of `G34PaperModuli.continuous_paperModuliClassifyingMap_of_continuous` (HM-WIRE.1). -/
theorem continuous_paperModuliClassifyingMap_of_continuous_aux {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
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
    Continuous (paperModuliClassifyingMap ptK obj hQ w hmem) := by
  have hemb : Topology.IsOpenEmbedding
      (AlgebraicGeometry.Point.map
          (AlgebraicGeometry.ComplexPoint.openInclusion (Over.mk πK)
            (paperModuliOpens (MK := MK) ptK obj hQ w)) :
        ComplexPoint (paperModuli ptK obj hQ w) → ComplexPoint (Over.mk πK)) :=
    AlgebraicGeometry.ComplexPoint.isOpenEmbedding_map_open (Over.mk πK)
      (paperModuliOpens (MK := MK) ptK obj hQ w)
  refine hemb.isInducing.continuous_iff.2 (hcK.congr fun m ↦ ?_)
  exact (map_openInclusion_paperModuliClassifyingMap ptK obj hQ w hmem m).symm

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliWire1Proofs

end
