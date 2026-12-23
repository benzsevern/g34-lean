module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierTowerQuotientSteps
public import HodgeLean.Foundations.Program.G34Native.SupplierChartPrefixOfModelsProofs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartPairingOfSimple
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.G34Native.SupplierTowerN2b
public import HodgeLean.Foundations.Program.G34Native.SupplierNormalizationTower
public import HodgeLean.Foundations.Program.G32Native.JointSelectedBaseProducer
public import HodgeLean.Foundations.Program.G32Native.PairedBlowupRegularityStep
public import HodgeLean.Foundations.Program.SchoenTowerN1bcHelpers

/-!
# proof bodies

Body of the unit U2 statement (`SupplierChartNormalizationOfPrefix`): the paired normalization
tower over every prefix. The body replays G32's
step 9 (`jointSelectedBase_exists`) on an arbitrary prefix over an arbitrary supplier chart, as
`g32SchoenRoute_normalizationOfPrefix` does over `S.toChart`, with the G32-typed steps replaced by
their group-generic forms: unit U3's `SupplierTower.selectedCurveQuotientRows` and
`SupplierTower.s2v_n2b_finite`, unit U1's `SupplierChartPrefixOfModelsProofs.chart_translation_order`,
unit G4's `supplierChartExponentBounds_holds`, and this unit's `SupplierTowerQuotientSteps` and
`SupplierTowerN2b`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program.SupplierChartNormalizationOfPrefixProofs

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

set_option maxHeartbeats 400000 in
/-- **U2 body.** Over every prefix of curve models of a supplier chart, with branch data and a
pairing, Schoen's `r` paired blow-ups and their normalizations give a paired normalization tower.
G32's step 9 (`jointSelectedBase_exists`) read on the given prefix over any finite group.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 (lines 249-256); G32 v1.0.1 step 9 (`jointSelectedBase_exists`); retyped from
`g32SchoenRoute_normalizationOfPrefix`. -/
theorem supplierChartNormalizationOfPrefix_holds_aux : SupplierChartNormalizationOfPrefix := by
  intro G _ _ n cover S M E P h Pre
  classical
  letI := M.chartY
  letI := M.manifoldY
  letI : ChartedSpace ℂ (rsq_Quot S.χ.ker cover.C) := M.chartY
  letI : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker cover.C) := M.manifoldY
  letI := M.integralY
  letI := M.smoothY
  letI := M.projectiveY
  letI := M.integralZ
  letI := M.smoothZ
  letI := M.projectiveZ
  letI := M.finiteP
  letI := Pre.integralW
  letI := Pre.projectiveW
  letI := Pre.integralB
  letI := Pre.smoothB
  letI := Pre.projectiveB
  letI := Pre.finiteQ
  letI := Pre.finiteGamma
  letI := Pre.finiteBeta
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S M.Y M.Z cover.C
    M.a M.p₀ M.a_over M.eY M.eZ M.p_square M.point_action
  obtain ⟨B, hBi, hBs, hBp, e₀, b, D, hD₀, htransform, hcartier, hblowup, _⟩ :=
    g32t6_paired_base_native M.Z Pre.B₀ h P.r Pre.«γ»
      (fun t => Point.map M.p₀ (M.eY (E.y (P.σ t))))
      (joint_selected_paired_family g32l4_paired_blowup_regularity_aux M.Y M.Z Pre.B₀ M.dimZ h
        P.r Pre.«γ» Pre.gamma_invariant Pre.gamma_universal M.p₀ (rsq_Quot S.χ.ker cover.C)
        M.eY E.y P.σ E.branch_injective)
  letI := hBi
  letI := hBs
  letI := hBp
  have hcentre (i : Fin P.r) :
      (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩).support ≠ ⊤ :=
    s2v_i2a_center_support_ne_top (b i).left _ (hcartier i)
  haveI : IsDominant Pre.β₀.left := n1bc_dominant_of_points_surjective Pre.β₀
    (n1bc_originalCover_points_surjective M.p₀ hpsurj (h + 1)
      Pre.q₀ Pre.«γ» Pre.gamma_surjective Pre.β₀ Pre.beta_square)
  obtain ⟨η, hηqc, hηqs, hη₀, hη⟩ :=
    G32Native.selectedGenericLifts Pre.W₀ Pre.B₀ P.r B Pre.β₀ e₀ b D hcentre hblowup
  letI := hηqc
  letI := hηqs
  obtain ⟨eW, heW, hgeneric⟩ :=
    SupplierTowerQuotientSteps.initial_normalization S M.Y Pre.W₀ Pre.B₀ M.a e M.a_one M.a_mul
      h Pre.q₀ Pre.q_invariant Pre.q_universal Pre.β₀ P.r B e₀ η hη₀
  haveI : IsDominant (Pre.W₀.left.fromSpecStalk (genericPoint Pre.W₀.left)) :=
    s2_genericPointMorphism_dominant Pre.W₀.left
  haveI : IsDominant (η 0 ≫ e₀.hom.left) := by rw [hη₀]; infer_instance
  have hdom₀ : IsDominant (η 0) :=
    IsDominant.of_comp_of_isOpenImmersion (η 0) e₀.hom.left
  let K := fun i : Fin P.r => D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    D i.castSucc ⟨2 * i.val + 1, by omega⟩
  haveI : ∀ i, IsDominant (η i) :=
    s2v_i2b_tower_genericSource_dominant B b K hcartier hblowup η hη hdom₀
  have horder₀ : End.of Pre.d₀.hom ^ S.m = 1 :=
    End.ext (SupplierChartPrefixOfModelsProofs.chart_translation_order S M.Y M.a e M.a_one M.a_mul (h + 1)
      Pre.q₀ Pre.q_invariant Pre.q_universal _ Pre.d₀.hom Pre.generator)
  obtain ⟨w, hw, d, hd, hdinit, hdw, horder⟩ :=
    supplier_normalization_tower S.m Pre.W₀ Pre.B₀ Pre.β₀ Pre.d₀.hom
      Pre.deck_over horder₀ P.r B e₀ b K hcentre hblowup η hη₀ hη eW hgeneric
  have hexp : SupplierChartExponentBounds S := supplierChartExponentBounds_holds S
  haveI hfin : ∀ i, IsFinite (s2b_normalizationMap (B i) (η i)).left := fun i =>
    SupplierTower.s2v_n2b_finite S M.Y M.Z Pre.W₀ Pre.B₀ M.dimY M.dimZ M.a e M.a_one M.a_mul
      M.a_injective M.p₀ M.a_over hpsurj hporbit cover.C M.eY M.point_action P.r P.σ E.y E.rot
      E.rotation E.branch_injective E.branch hexp P.pair_sum h (Nat.succ_pos h) Pre.q₀
      Pre.q_surjective Pre.q_invariant Pre.q_universal Pre.«γ» Pre.gamma_surjective
      Pre.gamma_invariant Pre.gamma_universal Pre.β₀ Pre.beta_square Pre.d₀.hom Pre.deck_over
      Pre.generator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd
      hdinit hdw horder i
  haveI hproj : ∀ i, IsProjective (s2b_normalizationOver (B i) (η i)).hom := fun i =>
    SupplierTowerN2b.n2b_projective S M.Y M.Z Pre.W₀ Pre.B₀ M.dimY M.dimZ M.a e M.a_one M.a_mul
      M.a_injective M.p₀ M.a_over hpsurj hporbit cover.C M.eY M.point_action P.r P.σ E.y E.rot
      E.rotation E.branch_injective E.branch hexp P.pair_sum h (Nat.succ_pos h) Pre.q₀
      Pre.q_surjective Pre.q_invariant Pre.q_universal Pre.«γ» Pre.gamma_surjective
      Pre.gamma_invariant Pre.gamma_universal Pre.β₀ Pre.beta_square Pre.d₀.hom Pre.deck_over
      Pre.generator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd
      hdinit hdw horder i
  exact ⟨{
    B := B, e₀ := e₀, b := b, D := D, hD₀ := hD₀
    htransform := htransform, hcartier := hcartier, hblowup := hblowup
    η := η, hη₀ := hη₀, hη := hη, eW := eW, heW := heW, hgeneric := hgeneric
    w := w, hw := hw, d := d, hd := hd, hdinit := hdinit, hdw := hdw, horder := horder }⟩

end HodgeLean.Foundations.Program.SupplierChartNormalizationOfPrefixProofs
