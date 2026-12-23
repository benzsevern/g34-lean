module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitComparisonForms
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PresentationChernIsomorphism
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TrivialFrameSplitting
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.TorusTorsionProofs

/-! # The normalized action of the trivial line on the graph fibres -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SignProofs

open BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

private theorem theta_neg (m : B) (t : b2_torus Λ (filtration m)) :
    theta m (-t) = (theta m t)⁻¹ := by
  let hF : b2_IsWeightOne Λ (filtration m) :=
    weil_period_weight_one (weil_period_diag 3 1) (weil_period_normalization 3 1)
      (weil_period_normalization_ne 3 1 (by norm_num))
      (weil_period_normalization_sign 3 1 (by norm_num)) m
  let hQ : b2_IsRiemannForm Λ (filtration m) Q :=
    weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
      (weil_period_normalization_sign 3 1 (by norm_num)) m
  have htransport (P : B → wtr_Variety 4) (hP : P = weil_period_fibre 3 1 (by norm_num)) :
      let e : b2_torus Λ (filtration m) ≃ₜ ComplexPoint (P m).X := by
        rw [hP]
        exact b5_thetaEquiv Λ (filtration m) hF Q hQ
      e (-t) = (e t)⁻¹ := by
    subst P
    exact (b5_group_aux Λ (filtration m) hF Q hQ).2.2 t
  exact htransport _ boundary_g34_universalFamily_fibres

private theorem graphHalfPeriod_eq_theta (m : B) (l : Λ) :
    graphPeriodPoint m ((2 : ℝ)⁻¹) l =
      theta m (QuotientAddGroup.mk ((2 : ℂ)⁻¹ • b2_latticeMap Λ (filtration m) l)) := by
  have hscale : (↑((2 : ℝ)⁻¹) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hperiod :
      (filtration m).mkQ (graphQuotientLift
        ((↑((2 : ℝ)⁻¹) : ℂ) • graphPeriodShift m l)) =
        (2 : ℂ)⁻¹ • b2_latticeMap Λ (filtration m) l := by
    calc
      _ = (↑((2 : ℝ)⁻¹) : ℂ) • (filtration m).mkQ
          (graphQuotientLift (graphPeriodShift m l)) :=
        (congrArg (filtration m).mkQ (map_smul graphQuotientLift _ _)).trans
          (map_smul (filtration m).mkQ _ _)
      _ = _ := congrArg₂ (· • ·) hscale
        (BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ m l)
  exact congrArg (fun z ↦ theta m (QuotientAddGroup.mk z)) hperiod

private theorem halfPeriod_fixed (m : B) (l : Λ) :
    (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left ≫ ι[((F).univ m).X].left =
      (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left := by
  let v := b2_latticeMap Λ (filtration m) l
  let q := QuotientAddGroup.mk' (b2_latticeMap Λ (filtration m)).range
  let t : b2_torus Λ (filtration m) := q ((2 : ℂ)⁻¹ • v)
  have hp : graphPeriodPoint m ((2 : ℝ)⁻¹) l = theta m t := graphHalfPeriod_eq_theta m l
  have hdouble : t + t = 0 := by
    rw [← two_nsmul]
    change 2 • q ((2 : ℂ)⁻¹ • v) = 0
    have hv : (2 : ℕ) • ((2 : ℂ)⁻¹ • v) = v :=
      b5_torsion_nsmul_inv_smul Λ (filtration m) 2 (by decide) v
    exact (map_nsmul q 2 ((2 : ℂ)⁻¹ • v)).symm.trans
      ((congrArg q hv).trans ((QuotientAddGroup.eq_zero_iff v).mpr ⟨l, rfl⟩))
  have hneg : -t = t := by
    calc
      -t = -t + (t + t) := by rw [hdouble, add_zero]
      _ = t := neg_add_cancel_left t t
  have hinv : (theta m t)⁻¹ = theta m t :=
    (theta_neg m t).symm.trans (congrArg (theta m) hneg)
  rw [hp]
  exact congrArg Over.Hom.left hinv

private theorem exists_graphHalfPeriod_eq_of_fixed (m : B) (p : ComplexPoint ((F).univ m).X)
    (hp : p.left ≫ ι[((F).univ m).X].left = p.left) :
    ∃ l : Λ, graphPeriodPoint m ((2 : ℝ)⁻¹) l = p := by
  obtain ⟨t, rfl⟩ := (theta m).surjective p
  have hinv : (theta m t)⁻¹ = theta m t := Over.OverMorphism.ext hp
  have hneg : -t = t := (theta m).injective ((theta_neg m t).trans hinv)
  let lattice := (b2_latticeMap Λ (filtration m)).range
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective (s := lattice) t
  let q := QuotientAddGroup.mk' lattice
  have hdouble : 2 • q v = 0 := by
    rw [two_nsmul]
    exact (congrArg (· + q v) hneg.symm).trans (neg_add_cancel (q v))
  have hmem : (2 : ℕ) • v ∈ lattice :=
    (QuotientAddGroup.eq_zero_iff (N := lattice) ((2 : ℕ) • v)).mp
      ((map_nsmul q 2 v).trans hdouble)
  obtain ⟨l, hl⟩ := hmem
  have hscaled : (2 : ℂ)⁻¹ • b2_latticeMap Λ (filtration m) l = v :=
    (congrArg ((2 : ℂ)⁻¹ • ·) hl).trans (b5_torsion_inv_smul_nsmul Λ (filtration m) 2 (by decide) v)
  refine ⟨l, (graphHalfPeriod_eq_theta m l).trans ?_⟩
  exact congrArg (fun z ↦ theta m (q z)) hscaled

/-- The graph half-periods cover the complex points fixed by inversion, so
the constant graph signs give identity action at every fixed point.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem fixedLineAction_eq_refl_of_graphSignValues (m : B) (L : Line ((F).univ m).X.left)
    (N : NormalizedInversion L ι[((F).univ m).X].left η[((F).univ m).X].left)
    (hsign : GraphSignValues m L N (fun _ : Λ ↦ (1 : ℂ)))
    (p : ComplexPoint ((F).univ m).X) (hp : p.left ≫ ι[((F).univ m).X].left = p.left) :
    fixedLineAction L ι[((F).univ m).X].left p.left hp N.iso = Iso.refl _ := by
  obtain ⟨l, rfl⟩ := exists_graphHalfPeriod_eq_of_fixed m p hp
  obtain ⟨_, _, h⟩ := hsign l
  exact h.mpr rfl

private theorem fixedLineAction_unit {Y T : Scheme} (neg : Y ⟶ Y) (j : T ⟶ Y)
    (hj : j ≫ neg = j) :
    fixedLineAction (trivialLine Y) neg j hj (pullbackUnit neg) = Iso.refl _ := by
  apply Iso.ext
  change ((Scheme.Modules.pullbackCongr hj).app (unit Y)).inv ≫
      ((Scheme.Modules.pullbackComp j neg).app (unit Y)).inv ≫
        (Scheme.Modules.pullback j).map (pullbackUnit neg).hom = 𝟙 _
  rw [← cancel_mono (pullbackUnit j).hom, Category.id_comp, Category.assoc, Category.assoc,
    pullbackUnit_composition, ← pullbackUnit_congr hj, Iso.inv_hom_id_assoc]

/-- The unit line has its canonical normalized algebraic inversion.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3. -/
def unitInversion (m : B) : NormalizedInversion (trivialLine ((F).univ m).X.left)
    ι[((F).univ m).X].left η[((F).univ m).X].left where
  iso := pullbackUnit ι[((F).univ m).X].left
  zero_fixed := by
    let X := ((F).univ m).X
    have hzero : (1 : ComplexPoint X) = η[X] := by
      have hterminal : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec ↧ℂ))) =
          𝟙 (Over.mk (𝟙 (Spec ↧ℂ))) := SemiCartesianMonoidalCategory.toUnit_unique _ _
      rw [CategoryTheory.Hom.one_def, hterminal, Category.id_comp]
    have hinv : (1 : ComplexPoint X)⁻¹ = 1 := inv_one
    have h := congrArg (fun p : ComplexPoint X ↦ p.left) hinv
    change (1 : ComplexPoint X).left ≫ ι[X].left = (1 : ComplexPoint X).left at h
    exact (congrArg (fun p : ComplexPoint X ↦ p.left ≫ ι[X].left) hzero).symm.trans
      (h.trans (congrArg (fun p : ComplexPoint X ↦ p.left) hzero))
  normalized := fixedLineAction_unit _ _ _

/-- The canonical algebraic inversion acts as the identity at every marked half-period.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371 (checked against source);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3. -/
theorem unitInversion_graphSignValues (m : B) :
    GraphSignValues m (trivialLine ((F).univ m).X.left) (unitInversion m) (fun _ : Λ ↦ 1) := by
  intro l
  refine ⟨halfPeriod_fixed m l, Or.inl rfl, ?_⟩
  exact ⟨fun _ ↦ rfl, fun _ ↦ fixedLineAction_unit _ _ _⟩

/-- The analytic Chern class of the algebraic unit line vanishes.
Source: G34 v1.5, §2.1, TeX lines 139–150 (checked against source);
Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), Theorem 11.32. -/
theorem unitLine_rationalChernClass (m : B) :
    let X := ((F).univ m).X
    rationalChernClass X (framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (trivialLine X.left)))) = 0 := by
  dsimp only
  rw [rationalChernClass_analyticLine_iso _ _ _ (trivialAnalyticComparison ((F).univ m).X),
    SplitFrame.framePicardMap_trivial, map_zero]

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SignProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SignProofs.unitInversion_graphSignValues
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SignProofs.unitLine_rationalChernClass
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SignProofs.fixedLineAction_eq_refl_of_graphSignValues
