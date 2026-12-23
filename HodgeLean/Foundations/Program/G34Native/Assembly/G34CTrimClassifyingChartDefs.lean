module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionDefs
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective

/-! # G34 C1.3 C3b: the C-trim classifying charts

One ordinary theta-type fine presentation is chosen once from FLT's existence theorem. A C-trim
classifying chart at a period `b` is a finite-type `ℂ`-algebra `B`, an open `U ∋ b` of the period
domain, evaluations `q w : B →ₐ[ℂ] ℂ` for `w ∈ U` that are holomorphic in `w`, and a theta-type
polarised family `u` over `B` whose classifying point in the chosen presentation pulls back along
`Spec (q w)` to the classifying point of the marked fibre `D.obj w`: the ordinary side of C3a
(`g34_cTrim_affineClassifiers`) at that presentation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperHmwc G34PaperModuliA2W G34PaperModuli

local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta

/-- An ordinary theta-type fine presentation exists at every level `n ≥ 3`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150), checked against
source; `PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`
(FLT port at 6e837e75). -/
theorem g34_ordinaryModel_nonempty {n : ℕ} (hn : 3 ≤ n) : Nonempty (OrdinaryModel n) := by
  obtain ⟨M, πM, pt, hM, hsep, hqc, hfp, -⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective
      8 g34N n g34Delta g34Delta_prod hn ℂ (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn)
      (isUnit_iff_ne_zero.mpr (by norm_num))
  exact ⟨⟨M, πM, pt, hM, hsep, hqc, hfp⟩⟩

/-- The one ordinary fine presentation on which C3b reads every chart: FLT's theta-type fine
moduli at level `n`, chosen once. Not a construction; any two presentations are compared by
the fine-moduli property (`g34HolomorphicClassifyingMap_of_presentation`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150), checked against
source. -/
-- choice-def: one presentation chosen once; the reduction transfers it to every presentation.
def g34ChosenOrdinaryModel (n : ℕ) (hn : 3 ≤ n) : OrdinaryModel n :=
  Classical.choice (g34_ordinaryModel_nonempty hn)

/-- The chosen presentation is a theta-type fine moduli of the G34 polarised abelian varieties at
level `n`: the property every chart and the C3b body read.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150), checked against
source. -/
theorem g34ChosenOrdinaryModel_isFineModuli (n : ℕ) (hn : 3 ≤ n) :
    PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n Theta
      (g34ChosenOrdinaryModel n hn).M (g34ChosenOrdinaryModel n hn).πM
      (g34ChosenOrdinaryModel n hn).pt :=
  (g34ChosenOrdinaryModel n hn).fine

/-- A C-trim classifying chart at the period `b`: a finite-type `ℂ`-algebra `B`, an open `U ∋ b`,
evaluations `q w` holomorphic in `w ∈ U`, and a theta-type polarised family `u` over `B` whose
classifying point in the chosen presentation `g34ChosenOrdinaryModel n hn` pulls back along
`Spec (q w)` to the classifying point of the polarised part of `objPair D.obj D.thetaType D.w w`
(the ordinary side of C3a, `g34_cTrim_affineClassifiers`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150) and §6 (TeX lines
350 and 369, the holomorphic local period map), checked against source. -/
structure CTrimClassifyingChart {n : ℕ} (D : MarkedFibres n) (b : wtr_Domain 4) : Type 1 where
  /-- The level is at least three, so the chosen presentation exists. -/
  hn : 3 ≤ n
  /-- The coefficient algebra. -/
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra ℂ B]
  [finiteType : Algebra.FiniteType ℂ B]
  /-- The period open of the chart. -/
  U : TopologicalSpace.Opens (wtr_Domain 4)
  mem : b ∈ U
  /-- The evaluations at the periods of `U`. -/
  q : U → B →ₐ[ℂ] ℂ
  holomorphic : ∀ x : B, (an_manifoldSpace Model (wtr_Domain 4)).IsHolFun
    (fun w : (U : Set (wtr_Domain 4)) ↦ q w x)
  /-- The theta-type polarised family over `B`. -/
  u : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n Theta B
  ordinary : ∀ w : U,
    ((g34ChosenOrdinaryModel n hn).pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w w.1).1).1 =
      (coefficientSpecMap (q w)).left ≫ ((g34ChosenOrdinaryModel n hn).pt B (coefficientSpec B).hom u).1

attribute [instance] CTrimClassifyingChart.commRing CTrimClassifyingChart.algebra
  CTrimClassifyingChart.finiteType

#print axioms g34_ordinaryModel_nonempty
#print axioms g34ChosenOrdinaryModel
#print axioms g34ChosenOrdinaryModel_isFineModuli
#print axioms CTrimClassifyingChart

end HodgeLean.Foundations.Program.G34Native
