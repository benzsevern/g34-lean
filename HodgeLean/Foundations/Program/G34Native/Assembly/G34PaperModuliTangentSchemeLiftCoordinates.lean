module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLiftCoordinatesProofs

/-! # Marked Weil twist coordinates

The logarithmic translation class and the quadratic generator on the complex
fibre give coordinates for the simultaneous generator and line equations on
marked lifts.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

open HodgeLean.Foundations.Library.Families
open WeilModuli
open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel (WeilTwistCommonKernel)

universe u

variable {a b : ℤ} {sig d n : ℕ}

/-- The logarithmic derivatives of the transition units under infinitesimal
translation give a linear map into degree-one Čech cocycles.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R). -/
public theorem exists_translationCocycle
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hOpens : ∀ (v : Lie X G) (U : X.left.Opens),
      let t := SquareZero.toBase k k
      let p := tangentPoint X G v
      (pullback.fst X.hom t) ⁻¹ᵁ U = G.mulRight t ⟨p.val, p.property.1⟩ ⁻¹ᵁ U) :
    Nonempty (TranslationCocycle X G g) :=
  exists_translationCocycle_aux X G g hOpens

/-- Conjugation of the quadratic generator acts on identity tangents by its
trace scalar minus the differential of the generator.
Source: G34 v1.5 §2.1 and the definition of Weil type immediately preceding it
(checked against source) and Mathlib's quadratic conjugation formula. -/
public theorem weilGenerator_conjugate_on_tangent
    (A : PolarisedAbelianScheme (2 * sig) d n ℂ)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig A)
    (D : Lie (Over.mk A.f) A.L →ₗ[ℂ] Lie (Over.mk A.f) A.L)
    (hD : ∀ v, (tangentPoint (Over.mk A.f) A.L (D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act ⟨0, 1⟩) :
    ∀ v, (tangentPoint (Over.mk A.f) A.L ((b : ℂ) • v - D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act (star ⟨0, 1⟩) :=
  weilGenerator_conjugate_on_tangent_aux A w D hD

/-- The conjugate action on degree-one structure cohomology has the two
distinct quadratic characters with the multiplicities of the Weil action.
Source: G34 v1.5 §2.1 and the definition of Weil type immediately preceding it
(checked against source), and van Geemen (1994), Lemma 5.2. -/
public theorem weilGenerator_cech_eigenspaces
    (hdisc : b ^ 2 + 4 * a < 0)
    (A : PolarisedAbelianScheme (2 * sig) d n ℂ)
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig A)
    (K : A.A.OrderedAffineCover)
    (D : Lie (Over.mk A.f) A.L →ₗ[ℂ] Lie (Over.mk A.f) A.L)
    (hD : ∀ v, (tangentPoint (Over.mk A.f) A.L (D v)).val =
      (tangentPoint (Over.mk A.f) A.L v).val ≫ w.act ⟨0, 1⟩)
    (U : (structureCech (Over.mk A.f) K).homology 1 →ₗ[ℂ]
      (structureCech (Over.mk A.f) K).homology 1)
    (κ : Lie (Over.mk A.f) A.L ≃ₗ[ℂ] (structureCech (Over.mk A.f) K).homology 1)
    (hκ : ∀ v, U (κ v) = (b : ℂ) • κ v - κ (D v)) :
    let W := (structureCech (Over.mk A.f) K).homology 1
    ∃ (_ : Module.Finite ℂ W) (leftRoot rightRoot : ℂ),
      leftRoot ≠ rightRoot ∧ leftRoot + rightRoot = (b : ℂ) ∧ leftRoot * rightRoot = -(a : ℂ) ∧
      (∀ x, U (U x) = (leftRoot + rightRoot) • U x - (leftRoot * rightRoot) • x) ∧
      Module.finrank ℂ (Module.End.eigenspace U leftRoot) = sig ∧
      Module.finrank ℂ (Module.End.eigenspace U rightRoot) = sig :=
  weilGenerator_cech_eigenspaces_aux hdisc A w K D hD U κ hκ

/-- Taking the Čech difference from the split lift identifies marked lift
classes with the simultaneous generator and line kernel. Marked pullback
acts by the given map of square-zero coefficients.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8, Cor. 2.2.4.10 and Eq. 2.2.4.11. -/
public theorem markedWeilSchemeLiftClasses_equiv_commonTwistKernel
    (hdisc : b ^ 2 + 4 * a < 0)
    (u : WeilPairWithoutTheta a b sig d n ℂ)
    {K L : u.1.val.A.OrderedAffineCover}
    (F : CechPullback
      (Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩) : Over.mk u.1.val.f ⟶ Over.mk u.1.val.f) K L)
    (R : CechPullback (𝟙 (Over.mk u.1.val.f)) K L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ u.1.val.pol))
    (C : TranslationCocycle (Over.mk u.1.val.f) u.1.val.L g)
    (U : (structureCech (Over.mk u.1.val.f) K).homology 1 →ₗ[ℂ]
      (structureCech (Over.mk u.1.val.f) K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie (Over.mk u.1.val.f) u.1.val.L →ₗ[ℂ] Lie (Over.mk u.1.val.f) u.1.val.L)
    (hD : ∀ v, (tangentPoint (Over.mk u.1.val.f) u.1.val.L (D v)).val =
      (tangentPoint (Over.mk u.1.val.f) u.1.val.L v).val ≫ u.2.act ⟨0, 1⟩)
    (κ : Lie (Over.mk u.1.val.f) u.1.val.L ≃ₗ[ℂ] (structureCech (Over.mk u.1.val.f) K).homology 1)
    (hκ : κ.toLinearMap = C.onH) :
    ∃ δ : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I],
        Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := I)) ≃ WeilTwistCommonKernel U D κ I,
      ∀ (I J : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
        [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] [AddCommGroup J] [Module ℂ J]
        [Module.Finite ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J] (φ : I →ₗ[ℂ] J)
        (x : MarkedWeilSchemeLift u I) (y : MarkedWeilSchemeLift u J),
        x.IsBaseChange φ y →
          (δ J (Quotient.mk'' y)).val = TensorProduct.map LinearMap.id φ (δ I (Quotient.mk'' x)).val :=
  markedWeilSchemeLiftClasses_equiv_commonTwistKernel_aux hdisc u F R g hg C U hU D hD κ hκ

#print axioms exists_translationCocycle
#print axioms weilGenerator_conjugate_on_tangent
#print axioms weilGenerator_cech_eigenspaces
#print axioms markedWeilSchemeLiftClasses_equiv_commonTwistKernel

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift
