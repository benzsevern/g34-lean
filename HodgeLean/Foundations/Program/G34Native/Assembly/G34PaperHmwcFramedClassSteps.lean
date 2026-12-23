module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedClassStepsProofs

/-! # HMWC unit P8a: the class-level steps of the transported generator

Two G34 steps of the P8a split, for the conjugate `c = e.hom ≫ u.hom ≫ e.inv` of an endomorphism `u`
of the universal fibre `((F).univ m).X` acting on degree-one rational cohomology by `W.J`:

* `polarisationClass_of_framedCubicAt`: if `e` carries the polarisation of `X` to the cubic chart
  line (`FramedCubicAt`), the class of the polarisation of `X` is the pull-back by `e` of a nonzero
  rational multiple of the universal class `((F).univ m).pol` (G34 v1.5, §2.1: the class of the
  cubic chart line is the form `Tr(H/2ϑ)`). This is the only place `FramedCubicAt` enters P8a.
  It is split into the library naturality step
  `WeilAnalyticGeneratorClassSteps.polarisationClass_eq_homPullback_of_iso` and the value step
  `graphCubicLineClass_eq_smul_pol` (the class of the cubic chart line `graphCubicLine m` is a
  nonzero rational multiple of `((F).univ m).pol`).
* `transportedGenerator_classRosatiSkew` (feeds 3a through
  `WeilAnalyticGeneratorClassSteps.rosatiLines_iso_of_classRosatiSkew`): if the class of the
  polarisation of `X` is the pull-back by `e` of a rational multiple of `((F).univ m).pol`, the
  degree-one pull-back of `c` is skew for that class. Route: `W.J` is Rosati-skew for the universal
  class (`wtr_PolarizedWeil.rosati` of `((F).member m).polarized`), and `IsRosatiSkew` is invariant
  under scaling the 2-vector and under transport by `e^*`. The 3a reduction feeds it the class from
  `polarisationClass_of_framedCubicAt`, so `hcubic` reaches it only through the class.
* `transportedGenerator_lieTrace` (feeds 3b, fields `trace_zero` and `dim_eq`): the fibres of `X`
  have dimension `8`, and every Lie action of `c` has trace `0` when `e` is pointed. Route:
  `two_mul_dim_eq` and the isomorphism `e`; the Lie action of `c` is conjugate to that of `u`, whose
  complexification on the tangent space has the two eigenvalues `±√-3` with equal multiplicity
  because `W` is of Weil type (`wtr_PolarizedWeil.isWeilType`).

Claimed: these three implications at every `m : B`. Not claimed: any statement for an `e` that
does not carry the polarisation to the cubic chart line, the value of the multiple `q`, or
signature data beyond the trace. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

/-- Value step of `polarisationClass_of_framedCubicAt`: the rational Chern class of the cubic chart
line `graphCubicLine m` on the universal fibre is a nonzero rational multiple of the universal
class `((F).univ m).pol` (both are Riemann forms of the fibre: the chart line has the integral form
`3 E`, the universal class is `Tr(H/2ϑ)`).
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150: the polarisation is the form
`Tr(H/2ϑ)`) and Definition 2.1 (def:weiltype, TeX lines 139–141); checked against source.
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2 (Appell–Humbert) and §4.1
(the class of a line bundle is its Riemann form); citation not checked against the text. -/
theorem graphCubicLineClass_eq_smul_pol (m : B) :
    ∃ q : ℚ, q ≠ 0 ∧ LefschetzOneOne.rationalChernClass ((F).univ m).X
      (LefschetzOneOne.StageTwo.analytifiedPicardClass ((F).univ m).X
        (G34PaperHmwcContinuity.graphCubicLine m)) = q • ((F).univ m).pol :=
  G34PaperHmwcFramedClassStepsProofs.graphCubicLineClass_eq_smul_pol_aux m

/-- The value step read off with its multiple. -/
example (m : B) : ∃ q : ℚ, LefschetzOneOne.rationalChernClass ((F).univ m).X
      (LefschetzOneOne.StageTwo.analytifiedPicardClass ((F).univ m).X
        (G34PaperHmwcContinuity.graphCubicLine m)) = q • ((F).univ m).pol :=
  (graphCubicLineClass_eq_smul_pol m).imp fun _ h ↦ h.2

/-- When `e` carries the polarisation of `X` to the cubic chart line, the class of the polarisation
of `X` is the pull-back by `e` of a nonzero rational multiple of the universal class
`((F).univ m).pol`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150: the polarisation is the form
`Tr(H/2ϑ)`) and Definition 2.1 (def:weiltype, TeX lines 139–141); checked against source.
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2 (Appell–Humbert) and §4.1
(the class of a line bundle is its Riemann form); citation not checked against the text. -/
theorem polarisationClass_of_framedCubicAt {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hcubic : FramedCubicAt m X e) :
    ∃ q : ℚ, q ≠ 0 ∧ polarisationClass X.toPolarisedAbelianScheme =
      homPullback e.hom 2 (q • ((F).univ m).pol) :=
  G34PaperHmwcFramedClassStepsProofs.polarisationClass_of_framedCubicAt_aux m X e hcubic

/-- The conjugate by `e` of an endomorphism of the universal fibre acting on degree-one cohomology
by `W.J` is skew for the class of the polarisation of `X`, when that class is the pull-back by `e`
of a rational multiple of the universal class `((F).univ m).pol`. Source: G34 v1.5, Definition 2.1
(def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150); checked against
source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §5.1 (Rosati involution) and
§4.1 (the class of a line bundle is its Riemann form); citation not checked against the text. -/
theorem transportedGenerator_classRosatiSkew {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hclass : ∃ q : ℚ, polarisationClass X.toPolarisedAbelianScheme =
      homPullback e.hom 2 (q • ((F).univ m).pol))
    (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    ClassRosatiSkew X.toPolarisedAbelianScheme (e.hom ≫ u.hom ≫ e.inv) :=
  G34PaperHmwcFramedClassStepsProofs.transportedGenerator_classRosatiSkew_aux m X e hclass u hu

/-- The fibres of `X` have dimension `8`, and every Lie action of the conjugate by a pointed `e` of
an endomorphism of the universal fibre acting on degree-one cohomology by `W.J` has trace `0`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141: Weil type, signature `(4,4)`)
and §2.1 (subsec:moduli, TeX lines 149–150); checked against source. Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §1.2 (analytic and rational representations) and §5.5
(Weil type); citation not checked against the text. -/
theorem transportedGenerator_lieTrace {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hzero : FramedZeroAt m X e) (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    dim (Over.mk X.f).left = 2 * 4 ∧
      ∀ A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ),
        (letI := X.L.grpObjOverMk
          ∀ v, Point.map (e.hom ≫ u.hom ≫ e.inv)
              (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
            (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul) →
        LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0 :=
  G34PaperHmwcFramedClassStepsProofs.transportedGenerator_lieTrace_aux m X e hzero u hu

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps.graphCubicLineClass_eq_smul_pol
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps.polarisationClass_of_framedCubicAt
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps.transportedGenerator_classRosatiSkew
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassSteps.transportedGenerator_lieTrace
