module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46
public import HodgeLean.Foundations.AbelianQuotient.SubvarietyRetraction
import HodgeLean.Foundations.AbelianQuotient.SurjectiveSection
import HodgeLean.Foundations.Library.Abelian.OrderedProductHeadTail
import HodgeLean.Foundations.Library.Abelian.OrderedProductMaps
public import HodgeLean.Foundations.Program.G34Native.CurveFactorJacobianInclusion
import HodgeLean.Foundations.Program.MilneFactorsHodgeSemisimple
import HodgeLean.Foundations.PolarizationComparison
import HodgeLean.Foundations.Library.Curves.JacobianModel
import HodgeLean.Foundations.Program.PrymFamilyAssembly
import HodgeLean.Foundations.Program.PrymFamilyPositivity
import HodgeLean.Foundations.Program.RelativeTorusAbelian
import HodgeLean.Papers.G32.G32ContractionMaps

/-! # The Milne package of Proposition 4.6 on the actual coupled product

`g34_actual_Cor47_of_premises` takes `milne : ∀ s, Prop46.MilneData s`. This file supplies an
explicit value `markedMilneData s` for every printed index `s`, built by `MilneData.ofPaper`:

* the polarization is `markedThetaClass s`, the Betti class of the curve's own intersection
  pairing `curveIntersection` on the period model `curveJacobian`, i.e. the canonical
  polarization of the Jacobian named in the paper's Step 2;
* the retraction is `markedImageRetraction s`: the head inclusion tensored with `g32c_lift` of
  sections of the ordered complementary quotients, into the `(r + 1)`-st power of that Jacobian,
  and the head projection tensored with `g32c_lower` of the quotient maps
  `(markedComplementQuotient s j).map`, rescaled to the common denominator `N = n₀ · ∏ mⱼ`, with
  `inc ≫ proj = 𝟙 ^ N` and diagonal coordinate numerators.

Scope: the head inclusion is the saturated period inclusion selected from
`curveFactor_jacobian_closedImmersion` (HF-4.7a); the head projection and degree are selected from
`AbelianQuotient.subvariety_retraction` of that subvariety, and the tail sections and degrees from
`milne_tail_retractions`; they are not the paper's maps
`N₀ e'` for rational idempotents `e'`, and no `U`-equivariance of `milneProj` is stated.
Implication from the suppliers named above.
DEPARTS: paper Step 2, l.300-302: `ι_{Y'}` is the inclusion and `π_{Y'}` the map `N₀e'` for a
rational idempotent `e' ∈ ℚ[G]`, with `π ∘ ι = [N₀]`; here `milneHeadInc` is the saturated period
inclusion from `curveFactor_jacobian_closedImmersion` and `milneHeadProj`, `milneHeadDegree` come
from Poincaré reducibility (`AbelianQuotient.subvariety_retraction`, HF-4.7a), with no idempotent,
and stability of `W.Vs` uses that `W.J` is the pullback of an algebraic endomorphism. -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46

set_option quotPrecheck false in
local notation "headVariety(" s ")" => (⟨((P₀).fiber s).X, ((P₀).fiber s).grp,
  ((P₀).fiber s).comm, ((P₀).fiber s).integral, ((P₀).fiber s).smooth,
  ((P₀).fiber s).projective⟩ : AbelianQuotient.Variety)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A positive power retraction of the Prym head through the Jacobian of the actual marked cover.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (citation not checked against the
text); `curveFactor_jacobian_closedImmersion`, `AbelianQuotient.subvariety_retraction`. -/
public theorem milne_head_retraction (s : PrintedCoverIndex) :
    ∃ (inc : AbelianQuotient.Hom headVariety(s) (MarkedOccurrenceData.jac s))
      (proj : AbelianQuotient.Hom (MarkedOccurrenceData.jac s) headVariety(s)) (n : ℕ),
      0 < n ∧ inc.hom ≫ proj.hom = 𝟙 ((P₀).fiber s).X ^ n := by
  obtain ⟨i, hi, _⟩ := curveFactor_jacobian_closedImmersion
    (markedPrintedGeometricPrymFamily.cover s) (markedPrintedGeometricPrymFamily.factor s)
  let S : AbelianQuotient.Subvariety (MarkedOccurrenceData.jac s) := ⟨headVariety(s), i, hi⟩
  obtain ⟨n, p, hn, hp⟩ := AbelianQuotient.subvariety_retraction S
  exact ⟨i, p, n, hn, hp.trans ((AbelianQuotient.multiplication_nat_hom S.B n).trans
    (zpow_natCast (𝟙 S.B.X) n))⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Positive power retractions of the ordered complementary quotients through the Jacobian of the
actual marked cover, with the chosen quotient maps as projections. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (citation not checked against the text);
`AbelianQuotient.exists_multiplication_section`. -/
public theorem milne_tail_retractions (s : PrintedCoverIndex) :
    ∃ (inc : ∀ j, AbelianQuotient.Hom (markedComplementQuotient s j).Q
        (MarkedOccurrenceData.jac s)) (m : Fin markedOrderedComplementCount → ℕ),
      ∀ j, 0 < m j ∧ (inc j).hom ≫ (markedComplementQuotient s j).map.hom =
        𝟙 (markedComplementQuotient s j).Q.X ^ m j := by
  have sections (j : Fin markedOrderedComplementCount) :=
    AbelianQuotient.exists_multiplication_section (markedComplementQuotient s j).map
      (marked_p2a2_complement_quotient_surjective_actual s j)
  choose m incl hm hcomp using sections
  exact ⟨incl, m, fun j => ⟨hm j, (hcomp j).trans
    ((AbelianQuotient.multiplication_nat_hom (markedComplementQuotient s j).Q (m j)).trans
      (zpow_natCast (𝟙 (markedComplementQuotient s j).Q.X) (m j)))⟩⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The canonical polarization of the actual marked Jacobian: the Betti class of the curve's own
integral intersection pairing `curveIntersection` on the period model `curveJacobian`, the Riemann
form from which that Jacobian is built. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6
(`prop:supply`), Step 2, "for `A = J(C)` with the canonical polarization" (checked against source);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §11.1 (citation not checked against the
text); `b63g_modelClass`. -/
@[expose] public def markedThetaClass (s : PrintedCoverIndex) :
    HQ (MarkedOccurrenceData.jac s).X 2 :=
  letI : Module.Finite ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_free
  b63g_modelClass _ _ (b3_isWeightOne (Module.finrank_self ℂ))
    (curveIntersection (markedPrintedGeometricPrymFamily.cover s).C)
    (curveIntersection_riemann (markedPrintedGeometricPrymFamily.cover s).C)

set_option maxHeartbeats 400000 in
/-- The class of a carried Riemann form on the B5 model is nondegenerate. Source: Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), Lemma 1.3.1 and §4.1 (citation not checked against the
text); `b2_abelian_nondegenerate`, `b63g_modelForm_riemann`. -/
public theorem b5ModelClass_nondegenerate (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    letI := b5_groupObj Λ F hF Q hQ
    letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral_aux Λ F hF Q hQ
    letI := b5_smooth_aux Λ F hF Q hQ
    letI := b5_projective_aux Λ F hF Q hQ
    IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (b5_model Λ F hF Q))
      (b63g_modelClass Λ F hF Q hQ)) :=
  letI := b5_groupObj Λ F hF Q hQ
  letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral_aux Λ F hF Q hQ
  letI := b5_smooth_aux Λ F hF Q hQ
  letI := b5_projective_aux Λ F hF Q hQ
  b2_abelian_nondegenerate _ _ (b63g_modelForm_riemann Λ F hF Q hQ)

set_option maxHeartbeats 400000 in
/-- The class of a carried Riemann form on the B5 model is positive, for every nondegeneracy
witness. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §§4.1–4.2 (citation
not checked against the text); `b63g4_abelian_positive`, `b63g_modelForm_riemann`. -/
public theorem b5ModelClass_positive (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    letI := b5_groupObj Λ F hF Q hQ
    letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral_aux Λ F hF Q hQ
    letI := b5_smooth_aux Λ F hF Q hQ
    letI := b5_projective_aux Λ F hF Q hQ
    ∀ hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (b5_model Λ F hF Q))
        (b63g_modelClass Λ F hF Q hQ)),
      PolarizationPositive (finiteBetti_abelian (b5_model Λ F hF Q))
        (spec_bettiDeRhamIso_abelian (b5_model Λ F hF Q))
        (hodgeDecomposition_of_abelian (b5_model Λ F hF Q))
        (torusCohomology_cupProductOf (b5_model Λ F hF Q)) hnd := by
  intro hnd
  let := b5_groupObj Λ F hF Q hQ
  let : IsIntegral (b5_model Λ F hF Q).left := b5_integral_aux Λ F hF Q hQ
  let := b5_smooth_aux Λ F hF Q hQ
  let := b5_projective_aux Λ F hF Q hQ
  exact b63g4_abelian_positive _ _ (b63g_modelForm_riemann Λ F hF Q hQ)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The canonical polarization of the actual marked Jacobian with its nondegeneracy and
positivity, from the Riemann form `curveIntersection_riemann` carried to the model.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6 (`prop:supply`), Step 2 (checked
against source); `b5ModelClass_nondegenerate`, `b5ModelClass_positive`. -/
@[expose] public def markedThetaPolarization (s : PrintedCoverIndex) : ThetaPolarization s :=
  letI : Module.Finite ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
    b3_periodLattice_free
  { thetaClass := markedThetaClass s
    nondegenerate := b5ModelClass_nondegenerate
      (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C)
      (b3_periodF ℂ (markedPrintedGeometricPrymFamily.cover s).C)
      (b3_isWeightOne (Module.finrank_self ℂ))
      (curveIntersection (markedPrintedGeometricPrymFamily.cover s).C)
      (curveIntersection_riemann (markedPrintedGeometricPrymFamily.cover s).C)
    positive := b5ModelClass_positive
      (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C)
      (b3_periodF ℂ (markedPrintedGeometricPrymFamily.cover s).C)
      (b3_isWeightOne (Module.finrank_self ℂ))
      (curveIntersection (markedPrintedGeometricPrymFamily.cover s).C)
      (curveIntersection_riemann (markedPrintedGeometricPrymFamily.cover s).C) _ }

set_option quotPrecheck false in
local notation "headSubvariety(" s ")" =>
  (⟨headVariety(s), (curveFactor_jacobian_closedImmersion (markedPrintedGeometricPrymFamily.cover s)
    (markedPrintedGeometricPrymFamily.factor s)).choose,
    (curveFactor_jacobian_closedImmersion (markedPrintedGeometricPrymFamily.cover s)
      (markedPrintedGeometricPrymFamily.factor s)).choose_spec.1⟩ :
    AbelianQuotient.Subvariety (MarkedOccurrenceData.jac s))

/-- The head inclusion: the saturated period inclusion of the Prym head in the Jacobian of the
actual marked cover, selected from `curveFactor_jacobian_closedImmersion` (a closed immersion
whose points map by `b5_thetaEquiv ∘ toJacobian`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`curveFactor_jacobian_closedImmersion`. -/
@[expose] public def milneHeadInc (s : PrintedCoverIndex) :
    AbelianQuotient.Hom headVariety(s) (MarkedOccurrenceData.jac s) :=
  (curveFactor_jacobian_closedImmersion (markedPrintedGeometricPrymFamily.cover s)
    (markedPrintedGeometricPrymFamily.factor s)).choose

/-- The head projection: a retraction of the head inclusion `milneHeadInc` up to isogeny,
selected from `AbelianQuotient.subvariety_retraction` of that subvariety.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`AbelianQuotient.subvariety_retraction`. -/
@[expose] public def milneHeadProj (s : PrintedCoverIndex) :
    AbelianQuotient.Hom (MarkedOccurrenceData.jac s) headVariety(s) :=
  (AbelianQuotient.subvariety_retraction headSubvariety(s)).choose_spec.choose

/-- The head retraction degree, selected from `AbelianQuotient.subvariety_retraction` of the
subvariety `milneHeadInc`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`AbelianQuotient.subvariety_retraction`. -/
@[expose] public def milneHeadDegree (s : PrintedCoverIndex) : ℕ :=
  (AbelianQuotient.subvariety_retraction headSubvariety(s)).choose

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The selected head maps retract with the selected positive degree.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneHead_spec (s : PrintedCoverIndex) :
    0 < milneHeadDegree s ∧
      (milneHeadInc s).hom ≫ (milneHeadProj s).hom = 𝟙 ((P₀).fiber s).X ^ milneHeadDegree s :=
  let h := (AbelianQuotient.subvariety_retraction headSubvariety(s)).choose_spec.choose_spec
  ⟨h.1, h.2.trans ((AbelianQuotient.multiplication_nat_hom headSubvariety(s).B _).trans
    (zpow_natCast (𝟙 headSubvariety(s).B.X) _))⟩

section HeadPoint

public local instance milneHeadPeriodsFinite (s : PrintedCoverIndex) :
    Module.Finite ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
  b3_periodLattice_finite (by simp)

public local instance milneHeadPeriodsFree (s : PrintedCoverIndex) :
    Module.Free ℤ (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C) :=
  b3_periodLattice_free

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The head inclusion `milneHeadInc` on complex points: a point of the Prym head goes to the
theta image of its period class, `b5_thetaEquiv ∘ toJacobian`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (`ι_{Y'}` the inclusion of the
abelian subvariety, TeX line 300, checked against source);
`curveFactor_jacobian_closedImmersion`. -/
public theorem milneHeadInc_point (s : PrintedCoverIndex) (x : ComplexPoint ((P₀).fiber s).X) :
    Point.map (milneHeadInc s).hom x =
      b5_thetaEquiv (b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover s).C)
        (b3_periodF ℂ (markedPrintedGeometricPrymFamily.cover s).C)
        (b3_isWeightOne (Module.finrank_self ℂ))
        (curveIntersection (markedPrintedGeometricPrymFamily.cover s).C)
        (curveIntersection_riemann (markedPrintedGeometricPrymFamily.cover s).C)
        ((markedPrintedGeometricPrymFamily.factor s).toJacobian
          (markedPrintedGeometricPrymFamily.cover s) x) :=
  (curveFactor_jacobian_closedImmersion (markedPrintedGeometricPrymFamily.cover s)
    (markedPrintedGeometricPrymFamily.factor s)).choose_spec.2 x

end HeadPoint

/-- The tail sections selected from `milne_tail_retractions`; the tail projections are the
quotient maps `(markedComplementQuotient s j).map` themselves.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public def milneTailInc (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    AbelianQuotient.Hom (markedComplementQuotient s j).Q (MarkedOccurrenceData.jac s) :=
  (milne_tail_retractions s).choose j

/-- The tail retraction degrees selected from `milne_tail_retractions`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public def milneTailDegree (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) : ℕ :=
  (milne_tail_retractions s).choose_spec.choose j

/-- The selected tail sections retract the quotient maps with the selected positive degrees.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneTail_spec (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    0 < milneTailDegree s j ∧ (milneTailInc s j).hom ≫ (markedComplementQuotient s j).map.hom =
      𝟙 (markedComplementQuotient s j).Q.X ^ milneTailDegree s j :=
  (milne_tail_retractions s).choose_spec.choose_spec j

/-- The common denominator `N = n₀ · ∏ⱼ mⱼ` of the selected retraction degrees.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, "one integer `N₀` for all
factors" (checked against source). -/
@[expose] public def milneScale (s : PrintedCoverIndex) : ℕ :=
  milneHeadDegree s * ∏ j, milneTailDegree s j

/-- The head projection rescaled to the common denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def milneHeadProjScaled (s : PrintedCoverIndex) :
    (MarkedOccurrenceData.jac s).X ⟶ ((P₀).fiber s).X :=
  (milneHeadProj s).hom ≫ 𝟙 ((P₀).fiber s).X ^ (milneScale s / milneHeadDegree s)

/-- The tail quotient maps rescaled to the common denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def milneTailProjScaled (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    (MarkedOccurrenceData.jac s).X ⟶ (markedComplementQuotient s j).Q.X :=
  (markedComplementQuotient s j).map.hom ≫
    𝟙 (markedComplementQuotient s j).Q.X ^ (milneScale s / milneTailDegree s j)

/-- The factorwise inclusion of the coupled product into the `(r + 1)`-st power of the actual
marked Jacobian.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `ι = ∏ ι_{Y'}` (checked
against source). -/
@[expose] public def milneInc (s : PrintedCoverIndex) :
    (coupledProduct s).X ⟶ g3_power (MarkedOccurrenceData.jac s).X
      (markedOrderedComplementCount + 1) :=
  (milneHeadInc s).hom ⊗ₘ g32c_lift (MarkedOccurrenceData.jac s).X markedOrderedComplementCount
    (fun j => (markedComplementQuotient s j).Q.X) (fun j => (milneTailInc s j).hom)

/-- The factorwise projection from the `(r + 1)`-st power of the actual marked Jacobian onto the
coupled product, at the common denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π = ∏ π_{Y'}` (checked
against source). -/
@[expose] public def milneProj (s : PrintedCoverIndex) :
    g3_power (MarkedOccurrenceData.jac s).X (markedOrderedComplementCount + 1) ⟶
      (coupledProduct s).X :=
  milneHeadProjScaled s ⊗ₘ g32c_lower (MarkedOccurrenceData.jac s).X markedOrderedComplementCount
    (fun j => (markedComplementQuotient s j).Q.X) (milneTailProjScaled s)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The coordinate endomorphisms of `milneProj ≫ milneInc`: the head projection followed by
the head inclusion at coordinate `0`, and the tail quotient followed by its section at the
others.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def milneNumerator (s : PrintedCoverIndex) :
    Fin (markedOrderedComplementCount + 1) → AbelianEnd (MarkedOccurrenceData.jac s).X :=
  Fin.cases
    ⟨milneHeadProjScaled s ≫ (milneHeadInc s).hom, by
      have := g32c_isMonHom_pow (𝟙 ((P₀).fiber s).X) (milneScale s / milneHeadDegree s)
      unfold milneHeadProjScaled
      infer_instance⟩
    (fun j => ⟨milneTailProjScaled s j ≫ (milneTailInc s j).hom, by
      have := g32c_isMonHom_pow (𝟙 (markedComplementQuotient s j).Q.X)
        (milneScale s / milneTailDegree s j)
      unfold milneTailProjScaled
      infer_instance⟩)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The common denominator is positive.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneScale_pos (s : PrintedCoverIndex) : 0 < milneScale s :=
  Nat.mul_pos (milneHead_spec s).1 (Finset.prod_pos fun j _ => (milneTail_spec s j).1)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The factorwise inclusion is a homomorphism.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneInc_isMonHom (s : PrintedCoverIndex) : IsMonHom (milneInc s) := by
  have := g32c_lift_isMonHom (MarkedOccurrenceData.jac s).X markedOrderedComplementCount
    (fun j => (markedComplementQuotient s j).Q.X) (fun j => (milneTailInc s j).hom)
    (fun j => (milneTailInc s j).mon)
  exact inferInstanceAs (IsMonHom ((milneHeadInc s).hom ⊗ₘ
    g32c_lift (MarkedOccurrenceData.jac s).X markedOrderedComplementCount
      (fun j => (markedComplementQuotient s j).Q.X) (fun j => (milneTailInc s j).hom)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The retraction `milneInc ≫ milneProj = 𝟙 ^ N` at the common denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π ∘ ι = [N₀]` (checked
against source). -/
public theorem milneInc_proj (s : PrintedCoverIndex) :
    milneInc s ≫ milneProj s = 𝟙 (coupledProduct s).X ^ milneScale s := by
  let J := (MarkedOccurrenceData.jac s).X
  let r := markedOrderedComplementCount
  let F : Fin r → Over (Spec ↧ℂ) := fun j => (markedComplementQuotient s j).Q.X
  have hdvd0 : milneHeadDegree s ∣ milneScale s := Dvd.intro _ rfl
  have hdvd : ∀ j, milneTailDegree s j ∣ milneScale s := fun j =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hF0 : (milneHeadInc s).hom ≫ milneHeadProjScaled s = 𝟙 ((P₀).fiber s).X ^ milneScale s :=
    g32c_comp_pow_retract _ _ (milneHead_spec s).2 hdvd0
  have hF : ∀ j, (milneTailInc s j).hom ≫ milneTailProjScaled s j = 𝟙 (F j) ^ milneScale s :=
    fun j => g32c_comp_pow_retract _ _ (milneTail_spec s j).2 (hdvd j)
  change ((milneHeadInc s).hom ⊗ₘ g32c_lift J r F (fun j => (milneTailInc s j).hom)) ≫
      (milneHeadProjScaled s ⊗ₘ g32c_lower J r F (milneTailProjScaled s)) =
    𝟙 (((P₀).fiber s).X ⊗ cfd_product r F) ^ milneScale s
  rw [tensorHom_comp_tensorHom, hF0, g32c_lift_lower J r F _ _ _ hF]
  exact g32c_tensor_one_pow _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Each coordinate of `milneProj ≫ milneInc` is the matching numerator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milne_coordinate (s : PrintedCoverIndex)
    (j : Fin (markedOrderedComplementCount + 1)) :
    milneProj s ≫ milneInc s ≫ g3_proj (MarkedOccurrenceData.jac s).X _ j =
      g3_proj (MarkedOccurrenceData.jac s).X _ j ≫ (milneNumerator s j).hom := by
  let J := (MarkedOccurrenceData.jac s).X
  let r := markedOrderedComplementCount
  let F : Fin r → Over (Spec ↧ℂ) := fun j => (markedComplementQuotient s j).Q.X
  let L := g32c_lift J r F (fun j => (milneTailInc s j).hom)
  let Lw := g32c_lower J r F (milneTailProjScaled s)
  refine Fin.cases ?_ (fun k => ?_) j
  · change (milneHeadProjScaled s ⊗ₘ Lw) ≫ ((milneHeadInc s).hom ⊗ₘ L) ≫
        CartesianMonoidalCategory.fst J (g3_power J r) =
      CartesianMonoidalCategory.fst J (g3_power J r) ≫
        (milneHeadProjScaled s ≫ (milneHeadInc s).hom)
    rw [CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
      CartesianMonoidalCategory.tensorHom_fst, Category.assoc]
  · change (milneHeadProjScaled s ⊗ₘ Lw) ≫ ((milneHeadInc s).hom ⊗ₘ L) ≫
        CartesianMonoidalCategory.snd J (g3_power J r) ≫ g3_proj J r k =
      (CartesianMonoidalCategory.snd J (g3_power J r) ≫ g3_proj J r k) ≫
        (milneTailProjScaled s k ≫ (milneTailInc s k).hom)
    rw [CartesianMonoidalCategory.tensorHom_snd_assoc, g32c_lift_proj,
      CartesianMonoidalCategory.tensorHom_snd_assoc, ← Category.assoc Lw,
      g32c_lower_proj]
    simp only [Category.assoc]
    rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The factorwise retraction of the coupled product through the actual marked Jacobian power,
with its coordinate numerators.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def markedImageRetraction (s : PrintedCoverIndex) :
    IdempotentImageRetraction s where
  inc := milneInc s
  proj := milneProj s
  incMon := milneInc_isMonHom s
  denominator := milneScale s
  denominatorPositive := milneScale_pos s
  retract := milneInc_proj s
  numerator := milneNumerator s
  coordinate := milne_coordinate s

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The explicit Milne package of Proposition 4.6 on every printed fibre: the canonical polarization
`markedThetaClass` of the actual marked Jacobian and the factorwise retraction
`markedImageRetraction`, assembled by `MilneData.ofPaper`. Source: G34 v1.5 (weil-qsqrt3-v1.5),
§4.2, Proposition 4.6 (`prop:supply`), Step 2 (checked against source); Milne, Duke Math. J. 96
(1999), Theorem 3.2 (citation not checked against the text). -/
@[expose] public def markedMilneData (s : PrintedCoverIndex) : MilneData s :=
  MilneData.ofPaper (markedThetaPolarization s) (markedImageRetraction s)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Milne's group for the explicit value lies in the paper's centralizer `paperU` of the
canonical polarization: the polarization of `markedMilneData s` is `markedThetaClass s` by
definition.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6 (`prop:supply`), Steps 1–2 (checked
against source); `milne_mem_paperU`. -/
public theorem markedMilneData_lefschetz_mem_paperU (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    u ∈ paperU s (markedThetaClass s) := by
  refine ⟨hu.1, fun g => ?_, hu.2.2⟩
  let cover := markedPrintedGeometricPrymFamily.cover s
  let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action g
  exact hu.2.1 deck.hom deck.isMonHom

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The Milne package of Proposition 4.6 exists on every printed fibre; `markedMilneData` is a
value.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneData_nonempty (s : PrintedCoverIndex) : Nonempty (MilneData s) :=
  ⟨markedMilneData s⟩

end Prop46

#print axioms Prop46.milne_head_retraction
#print axioms Prop46.milne_tail_retractions
#print axioms Prop46.milneHead_spec
#print axioms Prop46.milneHeadInc_point
#print axioms Prop46.b5ModelClass_nondegenerate
#print axioms Prop46.b5ModelClass_positive
#print axioms Prop46.markedThetaPolarization
#print axioms Prop46.milne_coordinate
#print axioms Prop46.markedImageRetraction
#print axioms Prop46.markedMilneData
#print axioms Prop46.markedMilneData_lefschetz_mem_paperU
#print axioms Prop46.milneData_nonempty

end HodgeLean.Foundations.Program.G34Native
