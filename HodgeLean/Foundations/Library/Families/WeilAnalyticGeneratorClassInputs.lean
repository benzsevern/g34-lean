module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassInputsProofs
public import HodgeLean.Foundations.Library.Families.ComplexRosatiUnitsDefs

/-! # Classical inputs of the class steps of an analytic generator

Three classical inputs of `WeilAnalyticGeneratorClassStepsProofs`, stated in
general form:

* `rationalChernClass_analytifiedPicardClass_pullback` (feeds statement 5a, and 1a): the rational
  first Chern class of an algebraic line is natural along morphisms.
* `productLineClass_mumfordPullbackLine_eq_sum` (feeds 1a): the Künneth class of the pulled-back
  Mumford bundle on `X ×_ℂ X`.
* `nonempty_iso_of_productLineClass_eq` (feeds 1b): seesaw on `X ×_ℂ X` with `NS` torsion-free.

Claimed: these three statements for every complex FLT polarised abelian scheme (the first for
every smooth projective integral complex scheme). Not claimed: any base other than `Spec ℂ`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

/-- The first projection `X ×_ℂ X ⟶ X` in `Over (Spec ℂ)`. -/
local macro "pr₁[" X:term "]" : term =>
  `((Over.homMk (pullback.fst ($X).f ($X).f) rfl :
    Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f) ⟶ Over.mk ($X).f))
/-- The second projection `X ×_ℂ X ⟶ X` in `Over (Spec ℂ)`. -/
local macro "pr₂[" X:term "]" : term =>
  `((Over.homMk (pullback.snd ($X).f ($X).f) pullback.condition.symm :
    Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f) ⟶ Over.mk ($X).f))
/-- The degree `(1, 1)` cup product on `X ×_ℂ X`. -/
local macro "cup₁₁[" X:term "]" : term =>
  `((cupProductOf (Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f))).cup (rfl : 1 + 1 = 2))
/-- The axis `X → X ×_ℂ X`, `x ↦ (x, 0)`. -/
local macro "axisFst[" X:term "]" : term =>
  `(pullback.lift (𝟙 ($X).A) (($X).L.one ($X).f).1
    (by rw [Category.id_comp, (($X).L.one ($X).f).2]))
/-- The axis `X → X ×_ℂ X`, `x ↦ (0, x)`. -/
local macro "axisSnd[" X:term "]" : term =>
  `(pullback.lift (($X).L.one ($X).f).1 (𝟙 ($X).A)
    (by rw [Category.id_comp, (($X).L.one ($X).f).2]))

/-- Naturality of the rational first Chern class of an algebraic line: for a morphism `f : Y ⟶ X`
of smooth projective integral complex schemes and a line `L` on `X`, the class of `f^*L` is the
pull-back by `f` of the class of `L`. General library form: any `f` in `Over (Spec ℂ)`, any line.
Consumers: `WeilAnalyticGeneratorClassStepsProofs.polarisationClass_eq_homPullback_of_iso_aux`
(WeilAnalyticGeneratorClassStepsProofs.lean:84, statement 5a, with `f = e.hom`) and, through
`productLineClass_mumfordPullbackLine_eq_sum`, statement 1a (:40).
Supplied by `ChernWhitney.exists_rationalChernClass_on_compact_pullback` (one class on the
compact space `X(ℂ)` restricting to the class of `g^*L` along every algebraic `g` into `X`); the
body applies it at `g = 𝟙` and `g = f`. Also searched: `ChernWhitney.chernClass_pullback_aux` and
`lineFirstChern_pullback` (topological), `CupProductOfNatural.hqComparison_sheafPullback`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3 (the first Chern
class through the exponential sequence, natural in the space); Serre, *GAGA*, Ann. Inst. Fourier 6
(1956), §2 (analytification commutes with inverse images); Hatcher, *Algebraic Topology* (2002),
§3.1 (induced maps on cohomology); citation not checked against the text. -/
theorem rationalChernClass_analytifiedPicardClass_pullback
    {X Y : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : Y ⟶ X)
    (L : Curves.Picard.LineBundles.Line X.left) :
    LefschetzOneOne.rationalChernClass Y
        (LefschetzOneOne.StageTwo.analytifiedPicardClass Y (L.pullback f.left)) =
      homPullback f 2 (LefschetzOneOne.rationalChernClass X
        (LefschetzOneOne.StageTwo.analytifiedPicardClass X L)) :=
  WeilAnalyticGeneratorClassInputsProofs.rationalChernClass_analytifiedPicardClass_pullback_aux f L

/-- The Künneth class of the Mumford bundle: write the 2-vector of the polarisation class of a
complex polarised abelian scheme `X` as `∑ₖ xₖ ∧ yₖ`; then for endomorphisms `u`, `v` the class on
`X ×_ℂ X` of `(u × v)^* M`, `M = m^*L ⊗ p₁^*L^∨ ⊗ p₂^*L^∨`, is
`∑ₖ p₁^*u^*xₖ ∪ p₂^*v^*yₖ − p₁^*u^*yₖ ∪ p₂^*v^*xₖ`. (On `H¹` the group law pulls back to
`p₁^* + p₂^*`, so `c₁(M) = m^*c₁(L) − p₁^*c₁(L) − p₂^*c₁(L)` is the mixed Künneth part.)
General library form: any endomorphisms `u`, `v` over `ℂ` and any presentation of the 2-vector.
Consumer: `WeilAnalyticGeneratorClassStepsProofs.rosatiClasses_eq_of_classRosatiSkew_aux`
(WeilAnalyticGeneratorClassStepsProofs.lean:40, statement 1a: `u = 𝟙, v = b` gives
`rosatiSecondClass X b`, `u = c, v = 𝟙` gives `rosatiFirstClass X c`; equality then follows from
`ClassRosatiSkew` in `H¹ ⊗ H¹`). Searched main: `productSingularComparison_projection_cup` gives the
Künneth comparison of cups of projection pull-backs (on `gagam_product`), not the Mumford class.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.3 and Lemma 1.3.1
(`⋀H¹ ≅ H`, the cup product in degree one) and §2.4 (the Mumford bundle and `φ_L`); Mumford,
*Abelian Varieties* (1970), §8 (the line `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹`); Hatcher, *Algebraic Topology*
(2002), §3.2 (cross product and Künneth); citation not checked against the text. -/
theorem productLineClass_mumfordPullbackLine_eq_sum {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (u v : Over.mk X.f ⟶ Over.mk X.f) {r : ℕ}
    (x y : Fin r → HQ (Over.mk X.f) 1)
    (hxy : letI := X.L.grpObjOverMk
      polarizationVec (torusCohomology_cupProductOf (Over.mk X.f)) (polarisationClass X) =
        ∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k]) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
      isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
    haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
    haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      spec_g3c_isProjective_pullback X.f X.f
    productLineClass X (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X
      (pullback.lift (pullback.fst X.f X.f ≫ u.left) (pullback.snd X.f X.f ≫ v.left) (by
        have hu : u.left ≫ X.f = X.f := Over.w u
        have hv : v.left ≫ X.f = X.f := Over.w v
        rw [Category.assoc, Category.assoc, hu, hv]
        exact pullback.condition))) =
      ∑ k, (cup₁₁[X] (homPullback pr₁[X] 1 (homPullback u 1 (x k)))
          (homPullback pr₂[X] 1 (homPullback v 1 (y k))) -
        cup₁₁[X] (homPullback pr₁[X] 1 (homPullback u 1 (y k)))
          (homPullback pr₂[X] 1 (homPullback v 1 (x k)))) :=
  WeilAnalyticGeneratorClassInputsProofs.productLineClass_mumfordPullbackLine_eq_sum_aux X u v x y hxy

/-- Seesaw on `X ×_ℂ X` for a complex polarised abelian scheme `X`: two lines with equal rational
first Chern classes whose restrictions to both axes `X × 0` and `0 × X` are isomorphic are
isomorphic. (Their quotient has rational class `0`; `H²(X × X, ℤ)` and `NS` are torsion-free, so it
lies in `Pic⁰(X × X) = Pic⁰ X × Pic⁰ X`, which is detected on the two axes; GAGA makes the analytic
statement algebraic.) General library form: any lines `N`, `N'` on `X ×_ℂ X`. Consumer:
`WeilAnalyticGeneratorClassStepsProofs.rosatiLines_iso_of_class_eq_aux`
(WeilAnalyticGeneratorClassStepsProofs.lean:50, statement 1b, with `N`, `N'` the two Rosati lines;
their restrictions to both axes are trivial because `b` and `c` fix the origin). Searched main: the
FLT ports (B22/B23) give the algebraic seesaw
`Scheme.Modules.IsInvertible.exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point`,
`Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit` and
`RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point`, which a fill can
use; none relates the rational Chern class to `Pic⁰`. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.3 (the cohomology of a complex torus is torsion-free) and §2.1
(`NS(X)`); Mumford, *Abelian Varieties* (1970), §5 (seesaw theorem) and §8 (`Pic⁰`); citation not
checked against the text. Serre, *GAGA*, Ann. Inst. Fourier 6 (1956), §3, no. 12, Théorème 2. -/
theorem nonempty_iso_of_productLineClass_eq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (N N' : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hfst : Nonempty ((Scheme.Modules.pullback axisFst[X]).obj N.module ≅
      (Scheme.Modules.pullback axisFst[X]).obj N'.module))
    (hsnd : Nonempty ((Scheme.Modules.pullback axisSnd[X]).obj N.module ≅
      (Scheme.Modules.pullback axisSnd[X]).obj N'.module))
    (h : productLineClass X N = productLineClass X N') :
    Nonempty (N.module ≅ N'.module) :=
  WeilAnalyticGeneratorClassInputsProofs.nonempty_iso_of_productLineClass_eq_aux X N N' hfst hsnd h

/-- **Translation invariance of a class-zero line on `X ×_ℂ X`.** A line `Q` on `X ×_ℂ X` whose
rational class `productLineClass X Q` is `0` is isomorphic to its pull-back along the translation
`(a, b) ↦ (a, τ + b)` by the closed point `(0, τ)` (`pullback.map` of `𝟙` and
`ComplexRosatiUnits.translate X τ`). (`X ×_ℂ X` is an abelian variety with torsion-free `H²`, so `Q`
lies in `Pic⁰`, and lines in `Pic⁰` are fixed by every translation.) Consumer: the body of
`nonempty_sliceAt_iso_of_productLineClass_eq_zero` (I3-c,
`WeilAnalyticGeneratorClassInputsProofs.nonempty_sliceAt_iso_of_productLineClass_eq_zero_aux`):
`sliceAt X.f τ = sliceAt X.f 0 ≫ (1 × t_τ)`. Searched main:
`FlatLineCoordinates.exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero` (constant
factors), `ComplexRosatiCocycleSteps.exists_pullback_ratio` (factors under an endomorphism),
`ComplexRosatiTranslateTools.pointMap_translate` (one abelian scheme), FLT `Polarisation.inPicZero_*`
(needs a group law on the product); none gives the statement. Source: Mumford, *Abelian Varieties*
(1970), §8 (`Pic⁰` as the lines fixed by every translation); Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §2.5, Prop. 2.5.3 (`Pic⁰` is the kernel of `c₁` and consists of the
translation-invariant lines); citation not checked against the text. -/
theorem nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hQ : productLineClass X Q = 0)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Nonempty ((Scheme.Modules.pullback (pullback.map X.f X.f X.f X.f (𝟙 X.A)
      (ComplexRosatiUnits.translate X τ) (𝟙 (Spec (CommRingCat.of ℂ))) (by simp)
      (by rw [Category.comp_id, ComplexRosatiUnits.translate_over]))).obj Q.module ≅ Q.module) :=
  WeilAnalyticGeneratorClassInputsProofs.nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero_aux
    X Q hQ τ

/-- **Constant slices of a class-zero line (I3-c).** A line `Q` on `X ×_ℂ X` whose rational class
`productLineClass X Q` is `0` has, for every closed point `τ` of `X`, the same restriction to the
slice `X × τ` (`Polarisation.sliceAt X.f τ`) as to the slice `X × 0` at the origin `X.L.one`.
(`τ ↦ Q|_{X × τ} ⊗ Q|_{X × 0}^∨` is a morphism `X → Pic⁰ X` and a homomorphism by the theorem of the
square; its map on `H₁` is the mixed `(1, 1)` part of `c₁(Q)`, which is `0`, so it is constant.)
General library form: any line on `X ×_ℂ X` and any closed point. Consumer: the body of
`nonempty_iso_of_productLineClass_eq` (I3,
`WeilAnalyticGeneratorClassInputsProofs.nonempty_iso_of_productLineClass_eq_aux`) at `Q = N ⊗ N'^∨`.
Searched main: `Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit`,
`Polarisation.nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual` (slices of
the Mumford bundle only); none relates the rational class to the slices. Source: Mumford, *Abelian
Varieties* (1970), §6, Corollary 4 (theorem of the square) and §8 (`Pic⁰`); Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §2.4 (the homomorphism `φ_L`); citation not checked against the
text. -/
theorem nonempty_sliceAt_iso_of_productLineClass_eq_zero {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hQ : productLineClass X Q = 0)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt X.f τ)).obj Q.module ≅
      (Scheme.Modules.pullback
        (Polarisation.sliceAt X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))))).obj Q.module) :=
  WeilAnalyticGeneratorClassInputsProofs.nonempty_sliceAt_iso_of_productLineClass_eq_zero_aux X Q hQ τ

/-- **Seesaw on `X ×_ℂ X`, global form (I3-d).** A line `Q` on `X ×_ℂ X` whose restriction to every
slice `X × τ` is trivial and whose restriction to the axis `0 × X` is trivial is trivial. (Trivial
slices give `Q ≅ p₂^*(p₂_*Q)`; the axis identifies `p₂_*Q` with `Q|_{0 × X} ≅ 𝒪`.) General library
form: any line on `X ×_ℂ X`. Consumer: the body of `nonempty_iso_of_productLineClass_eq` (I3) at
`Q = N ⊗ N'^∨`. Searched main: FLT
`RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point` (`k = ℂ`,
`c = t = X.f`, `ε = X.L.one (𝟙 _)`) is this statement for rigidified line bundles; a fill identifies
`rigSection X.f X.f ε` with the axis `x ↦ (0, x)` (naturality of `X.L.one`) and
`baseChangeSnd X.f τ` with `Polarisation.sliceAt X.f τ` (`pullback.hom_ext`). FLT
`Scheme.Modules.IsInvertible.exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point` is the
local form. Source: Mumford, *Abelian Varieties* (1970), §5, Corollary 6 (seesaw), citation not
checked against the text; FLT at 6e837e75,
`RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point` (checked against source). -/
theorem nonempty_iso_unit_of_forall_sliceAt_of_axisSnd {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hslice : ∀ τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f,
      Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt X.f τ)).obj Q.module ≅
        SheafOfModules.unit (pullback X.f (𝟙 (Spec (CommRingCat.of ℂ)))).ringCatSheaf))
    (hsnd : Nonempty ((Scheme.Modules.pullback axisSnd[X]).obj Q.module ≅
      SheafOfModules.unit X.A.ringCatSheaf)) :
    Nonempty (Q.module ≅ SheafOfModules.unit (pullback X.f X.f).ringCatSheaf) :=
  WeilAnalyticGeneratorClassInputsProofs.nonempty_iso_unit_of_forall_sliceAt_of_axisSnd_aux X Q
    hslice hsnd

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rationalChernClass_analytifiedPicardClass_pullback
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.productLineClass_mumfordPullbackLine_eq_sum
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.nonempty_iso_of_productLineClass_eq
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.nonempty_sliceAt_iso_of_productLineClass_eq_zero
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.nonempty_iso_unit_of_forall_sliceAt_of_axisSnd
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero
