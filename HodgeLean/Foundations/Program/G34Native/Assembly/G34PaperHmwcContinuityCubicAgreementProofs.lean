module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedTensorPicard
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PresentationChernIsomorphism
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorCancellation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1B4
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB2B4
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4SignProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityCubicInversionSignsProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityFlatTransportedSignsProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps

/-! # Exact cubic-line agreement from the Chern pairing and the normalized signs

Implication from graph-line detection of the difference line, the uniqueness of normalized
inversion lifts and the additivity of the Chern class. -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicAgreementProofs

open BoundaryPeriodTorus G34PaperHmwc G34PaperHmwcContinuity

/-- Conjugation by an isomorphism fixes exactly the identity. -/
private theorem conj_eq_refl_iff {𝒞 : Type*} [Category 𝒞] {A B : 𝒞} (e : A ≅ B) (a : B ≅ B) :
    e ≪≫ a ≪≫ e.symm = Iso.refl A ↔ a = Iso.refl B := by
  constructor
  · intro h
    ext
    have h' := congrArg Iso.hom h
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom] at h'
    calc a.hom = e.inv ≫ (e.hom ≫ a.hom ≫ e.inv) ≫ e.hom := by simp
      _ = 𝟙 B := by rw [h']; simp
  · rintro rfl
    simp

local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

-- Unfolding `graphChernPairing` needs the deeper recursion limit, as in
-- `G34PaperHmwcB1ChartChecks.pairing_eq_chart_coefficient`.
set_option maxRecDepth 4096 in
/-- The marked Chern pairing of a line, written through its rational Chern class. -/
private theorem graphChernPairing_eq_periodPair (m : B) (L : Line X[m].left) (l v : Λ) :
    graphChernPairing m L l v =
      bh4_periodPair X[m]
        (weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
          boundary_g34_universalFamily_fibres m l)
        (weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
          boundary_g34_universalFamily_fibres m v)
        (rationalChernClass X[m]
          (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] L)))) := by
  unfold graphChernPairing
  rfl

/-- Equal marked pairings give equal rational Chern classes. -/
private theorem rationalChernClass_eq_of_graphChernPairing_eq (m : B) (L M : Line X[m].left)
    (h : graphChernPairing m L = graphChernPairing m M) :
    rationalChernClass X[m]
        (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] L))) =
      rationalChernClass X[m]
        (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] M))) := by
  apply spec_bh4_periodPair_ext X[m]
  intro a b
  obtain ⟨a', rfl⟩ := (weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres m).surjective a
  obtain ⟨b', rfl⟩ := (weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres m).surjective b
  rw [← graphChernPairing_eq_periodPair, ← graphChernPairing_eq_periodPair, h]

/-- The rational Chern class adds over tensor products of algebraic lines. -/
private theorem rationalChernClass_tensor (m : B) (L M : Line X[m].left) :
    rationalChernClass X[m]
        (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] (L.tensor M)))) =
      rationalChernClass X[m]
          (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] L))) +
        rationalChernClass X[m]
          (framePicardMap X[m] (analyticLineClass X[m] (AnalyticPullback.analytifiedLine X[m] M))) := by
  rw [framePicardMap_analytified_tensor, map_add]

/-- A line tensored with its dual has zero rational Chern class. -/
private theorem rationalChernClass_tensor_dual (m : B) (L : Line X[m].left) :
    rationalChernClass X[m]
        (framePicardMap X[m] (analyticLineClass X[m]
          (AnalyticPullback.analytifiedLine X[m] (L.tensor L.dual)))) = 0 :=
  (rationalChernClass_analyticLine_iso X[m] (AnalyticPullback.analytifiedLine X[m] (L.tensor L.dual))
    (AnalyticPullback.analytifiedLine X[m] (trivialLine X[m].left))
    ((analytifyModules X[m]).mapIso L.contraction)).trans
    (G34PaperHmwcB4SignProofs.unitLine_rationalChernClass m)

/-- An algebraic line isomorphism carries a normalized inversion with its graph signs. -/
private theorem graphSigns_of_iso (m : B) {L M : Line X[m].left} (φ : L.module ≅ M.module)
    {t : Λ → ℂ} (ht : GraphSigns m M t) : GraphSigns m L t := by
  obtain ⟨NM, hNM⟩ := ht
  let N' : NormalizedInversion L ι[X[m]].left η[X[m]].left :=
    { iso := (Scheme.Modules.pullback ι[X[m]].left).mapIso φ ≪≫ NM.iso ≪≫ φ.symm
      zero_fixed := NM.zero_fixed
      normalized := by
        rw [SupplierProofs.fixedLineAction_changeLine L M ι[X[m]].left η[X[m]].left NM.zero_fixed
          φ NM.iso, NM.normalized]
        exact (conj_eq_refl_iff _ _).mpr rfl }
  refine Exists.intro N' (fun l ↦ ?_)
  obtain ⟨h, hsign, hiff⟩ := hNM l
  refine ⟨h, hsign, Iff.trans ?_ hiff⟩
  rw [show fixedLineAction L ι[X[m]].left _ h N'.iso = _ from
    SupplierProofs.fixedLineAction_changeLine L M ι[X[m]].left _ h φ NM.iso]
  exact conj_eq_refl_iff _ _

/-- Forward direction: an algebraic isomorphism fixes the Chern pairing and the signs. -/
private theorem chernPairing_and_signs_of_framedCubicAt {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    (m : B) (s t : Λ → ℂ) (hs : GraphSigns m (C.transportedLine m) s)
    (ht : GraphSigns m (graphCubicLine m) t) (hF : FramedCubicAt m (C.obj m) (C.objIso m)) :
    graphChernPairing m (C.transportedLine m) = graphChernPairing m (graphCubicLine m) ∧ s = t := by
  obtain ⟨φ⟩ : Nonempty ((C.transportedLine m).module ≅ (graphCubicLine m).module) := hF
  have hc := rationalChernClass_analyticLine_iso X[m]
    (AnalyticPullback.analytifiedLine X[m] (C.transportedLine m))
    (AnalyticPullback.analytifiedLine X[m] (graphCubicLine m)) ((analytifyModules X[m]).mapIso φ)
  refine ⟨?_, graphSigns_unique m (C.transportedLine m) hs (graphSigns_of_iso m φ ht)⟩
  funext l v
  rw [graphChernPairing_eq_periodPair, graphChernPairing_eq_periodPair, hc]

/-- Reverse direction: equal pairings and equal signs make the difference line trivial. -/
private theorem framedCubicAt_of_chernPairing_and_signs {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    (m : B) (s : Λ → ℂ) (hs : GraphSigns m (C.transportedLine m) s)
    (ht : GraphSigns m (graphCubicLine m) s)
    (hpair : graphChernPairing m (C.transportedLine m) = graphChernPairing m (graphCubicLine m)) :
    FramedCubicAt m (C.obj m) (C.objIso m) := by
  let T := C.transportedLine m
  let G := graphCubicLine m
  obtain ⟨NT, hNT⟩ := hs
  obtain ⟨NG, hNG⟩ := ht
  have := G34PaperHmwcContinuityCubicInversionSignsProofs.graph_pushforwardUnit_isIso m
  have hneg : ι[X[m]].left ≫ ι[X[m]].left = 𝟙 X[m].left :=
    congrArg CommaMorphism.left (GrpObj.inv_comp_inv X[m])
  have hz : η[X[m]].left ≫ X[m].hom = 𝟙 _ := Over.w η[X[m]]
  obtain ⟨ND, _, hND⟩ := B1B4.graph_tensorDifference_signValues m T G NT NG s hNT hNG (by
    intro l x hx a b
    exact ⟨fixedLineAction_trans_self_of_normalizedInversion X[m].hom T ι[X[m]].left hneg
        η[X[m]].left hz NT x hx,
      fixedLineAction_trans_self_of_normalizedInversion X[m].hom G ι[X[m]].left hneg
        η[X[m]].left hz NG x hx⟩)
  have hchern : rationalChernClass X[m] (framePicardMap X[m] (analyticLineClass X[m]
      (AnalyticPullback.analytifiedLine X[m] (T.tensor G.dual)))) = 0 := by
    rw [rationalChernClass_tensor, rationalChernClass_eq_of_graphChernPairing_eq m T G hpair,
      ← rationalChernClass_tensor]
    exact rationalChernClass_tensor_dual m G
  obtain ⟨e⟩ := graphLine_trivial_of_chern_zero_and_signs m (T.tensor G.dual) ND hchern hND
  change Nonempty (T.module ≅ G.module)
  exact ⟨cancelTensorRight T G G.dual (e ≪≫ G.contraction.symm)⟩

/-- B4. The marked Chern pairing and the normalized signs detect exact cubic-line agreement.
Source: G34 v1.5, §2 `def:weiltype`, TeX 139–141 and §2.1 `subsec:moduli`, TeX 149–150, for the
polarization, and §6, proof of `thm:transfer`, TeX lines 369–371, for the marked fibres;
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3, for normalized lifts. -/
theorem framedCubicAt_iff_chernPairing_and_signs : CubicAgreementCriterion := by
  intro n hn C m s t hs ht
  refine ⟨chernPairing_and_signs_of_framedCubicAt C m s t hs ht, ?_⟩
  rintro ⟨hpair, hst⟩
  subst hst
  exact framedCubicAt_of_chernPairing_and_signs C m s hs ht hpair

#print axioms framedCubicAt_iff_chernPairing_and_signs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityCubicAgreementProofs
