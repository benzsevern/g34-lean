module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.TopBettiProofs

/-! # The Betti package of the G34 top assembly

Supplies the Betti binders `hDegreeOnePeriods`, `hMark`, `hTransport` and `hflat` of
`g34_actual_theoremA_of_premises` (Assembly.Top), and `hflat` of
`g34_same_family_spread_of_premises` (Assembly.SameFamilySpread), at one choice of
`L`, `mark`, `degreeOneMark` and `cohomologyMark`, which are the named objects `topBettiL`,
`topBettiMark`, `topBettiDegreeOneMark` and `topBettiCohomologyMark` of `Assembly.TopBettiDefs`:
- `degreeOneMark m` is the inverse of the degree-one comparison of
  `torus_integralCharacters_flat` for the fixed periods and the fixed integral period marking
  `weilPeriodIntegralMarking`;
- `L` is the eighth exterior power of the fixed dual local system
  (`exteriorPower_localSystem`), and `cohomologyMark m` is the inverse of its identification;
- `mark` is the cup–wedge marking `weilCupWedgeMarking` built from these.

Implication from the integral period comparison, the exterior-power local system and
`wtr_weilClass_map_transport_of_commutes`; the transport statements hold for every path, and the
Top and spread forms (paths into the origin) are specialisations.
The five binders are also stated at the named objects (`g34_topBetti_hDegreeOnePeriods`,
`g34_topBetti_hMark`, `g34_topBetti_hTransport`, `g34_topBetti_hflat`,
`g34_topBetti_spread_hflat`), and jointly in `g34_top_betti_named`.
Not claimed: the remaining premises of either assembly. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Singular
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "FixedPeriods" =>
  b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)
local notation "FixedDual" => b2b_dualLocalSystem FixedPeriods

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The Betti package: one local system `L` with markings `mark`, `degreeOneMark` and
`cohomologyMark` satisfying the period, cup–wedge, transport and Weil-flatness binders of the top
assembly, the last two along every path. Source: G34 v1.5 (weil-qsqrt3-v1.5), §6, Lemma 6.1 (the
Weil subspace, the top `K`-exterior power of `R¹f_*ℚ` inside `R^{2n}f_*ℚ`, is carried onto itself by
parallel transport; checked against source); van Geemen, LNM 1594 (1994), §§5.2–5.11 (Weil classes
of the period family, citation not checked against the text); Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §§1.1, 1.3 (periods and first cohomology, citation not checked against
the text); in the repository `torus_integralCharacters_flat`, `exteriorPower_localSystem`,
`weilCupWedgeMarking`, `wtr_weilClass_map_transport_of_commutes`. -/
theorem g34_top_betti_package :
    ∃ (L : d1_LocalSystem B)
      (mark : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m)
      (degreeOneMark : ∀ m, HQ ((F).univ m).X 1 ≃ₗ[ℚ] (FixedDual).fiber m)
      (cohomologyMark : ∀ m, L.fiber m ≃ₗ[ℚ] (⋀[ℚ]^8 ((FixedDual).fiber m))),
      (∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
        (show b2b_dual ((FixedPeriods).fiber m) from degreeOneMark m x) l =
          b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x) ∧
      (∀ m, (mark m).trans (cohomologyMark m) =
        (markedSpreadCupWedge m).trans (exteriorPowerEquiv (degreeOneMark m) 8)) ∧
      (∀ {m m'} (path : Path.Homotopic.Quotient m m'),
        (L.transport path).trans (cohomologyMark m') =
          (cohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8)) ∧
      (∀ {m m'} (path : Path.Homotopic.Quotient m m'),
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          (((F).member m).polarized.isWeilType)).map
          ((mark m).trans (L.transport path)).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ m').X)
          (spec_bettiDeRhamIso_abelian ((F).univ m').X)
          (hodgeDecomposition_of_abelian ((F).univ m').X)
          (torusCohomology_cupProductOf ((F).univ m').X) ((F).univ m').W
          (((F).member m').polarized.isWeilType)).map (mark m').toLinearMap) :=
  g34_top_betti_package_aux

example : ∃ L : d1_LocalSystem B, Nonempty
    (∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m) := by
  obtain ⟨L, mark, -⟩ := g34_top_betti_package
  exact ⟨L, ⟨mark⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The Betti package in the binder forms of the consumers: `hDegreeOnePeriods`, `hMark`,
`hTransport` and `hflat` of `g34_actual_theoremA_of_premises` (paths into `origin`), and
`hflat` of `g34_same_family_spread_of_premises` for every choice of `originPath`.
Source: `g34_top_betti_package`, specialised to paths ending at the origin. -/
theorem g34_top_betti_at_origin :
    ∃ (L : d1_LocalSystem B)
      (mark : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m)
      (degreeOneMark : ∀ m, HQ ((F).univ m).X 1 ≃ₗ[ℚ] (FixedDual).fiber m)
      (cohomologyMark : ∀ m, L.fiber m ≃ₗ[ℚ] (⋀[ℚ]^8 ((FixedDual).fiber m))),
      (∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
        (show b2b_dual ((FixedPeriods).fiber m) from degreeOneMark m x) l =
          b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x) ∧
      (∀ m, (mark m).trans (cohomologyMark m) =
        (markedSpreadCupWedge m).trans (exteriorPowerEquiv (degreeOneMark m) 8)) ∧
      (∀ {m} (path : Path.Homotopic.Quotient m origin),
        (L.transport path).trans (cohomologyMark origin) =
          (cohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8)) ∧
      (∀ m (path : Path.Homotopic.Quotient m origin),
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          (((F).member m).polarized.isWeilType)).map
          ((mark m).trans (L.transport path)).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          (((F).member origin).polarized.isWeilType)).map (mark origin).toLinearMap) ∧
      (∀ (toOrigin : ∀ m, Path.Homotopic.Quotient m origin) m,
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          ((F).member m).polarized.isWeilType).map
          ((mark m).trans (L.transport (toOrigin m))).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          ((F).member origin).polarized.isWeilType).map (mark origin).toLinearMap) := by
  obtain ⟨L, mark, degreeOneMark, cohomologyMark, hperiods, hmark, htransport, hflat⟩ :=
    g34_top_betti_package
  exact ⟨L, mark, degreeOneMark, cohomologyMark, hperiods, hmark, fun path ↦ htransport path,
    fun _ path ↦ hflat path, fun toOrigin m ↦ hflat (toOrigin m)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The binder `hDegreeOnePeriods` of `g34_actual_theoremA_of_premises` at the named degree-one
marking `topBettiDegreeOneMark`. Source:
`TopBetti.ingredients_periods` (the period identity of `torus_integralCharacters_flat`;
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §§1.1, 1.3, citation not checked
against the text). -/
theorem g34_topBetti_hDegreeOnePeriods :
    ∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
        (show b2b_dual ((FixedPeriods).fiber m) from topBettiDegreeOneMark m x) l =
          b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x :=
  g34_topBetti_hDegreeOnePeriods_aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The binder `hMark` of `g34_actual_theoremA_of_premises` at the named objects `topBettiMark`,
`topBettiCohomologyMark` and `topBettiDegreeOneMark`.
Source: `TopBetti.weilCupWedgeMarking_trans_symm` (the definitions `weilCupWedgeMarking` and
`markedSpreadCupWedge`). -/
theorem g34_topBetti_hMark :
    ∀ m, (topBettiMark m).trans (topBettiCohomologyMark m) =
        (markedSpreadCupWedge m).trans (exteriorPowerEquiv (topBettiDegreeOneMark m) 8) :=
  g34_topBetti_hMark_aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The binder `hTransport` of `g34_actual_theoremA_of_premises` at the named objects `topBettiL`
and `topBettiCohomologyMark`.
Source: `TopBetti.ingredients_transport` (`exteriorPower_localSystem`), via
`TopBetti.topBetti_transport_all`. -/
theorem g34_topBetti_hTransport :
    ∀ {m} (path : Path.Homotopic.Quotient m origin),
        (topBettiL.transport path).trans (topBettiCohomologyMark origin) =
          (topBettiCohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8) :=
  g34_topBetti_hTransport_aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The binder `hflat` of `g34_actual_theoremA_of_premises` at the named objects `topBettiL` and
`topBettiMark`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §6, Lemma 6.1 (the Weil subspace is carried onto itself by
parallel transport; checked against source); in the repository
`wtr_weilClass_map_transport_of_commutes`, via `TopBetti.topBetti_flat_all`. -/
theorem g34_topBetti_hflat :
    ∀ m (path : Path.Homotopic.Quotient m origin),
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          (((F).member m).polarized.isWeilType)).map
          ((topBettiMark m).trans (topBettiL.transport path)).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          (((F).member origin).polarized.isWeilType)).map (topBettiMark origin).toLinearMap :=
  g34_topBetti_hflat_aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The binder `hflat` of `g34_same_family_spread_of_premises` at the named objects `topBettiL`
and `topBettiMark`, for every choice of `originPath`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §6, Lemma 6.1 (checked against source); in the repository
`wtr_weilClass_map_transport_of_commutes`, via `TopBetti.topBetti_flat_all`. -/
theorem g34_topBetti_spread_hflat :
    ∀ (toOrigin : ∀ m, Path.Homotopic.Quotient m origin) m,
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          ((F).member m).polarized.isWeilType).map
          ((topBettiMark m).trans (topBettiL.transport (toOrigin m))).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          ((F).member origin).polarized.isWeilType).map (topBettiMark origin).toLinearMap :=
  g34_topBetti_spread_hflat_aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The joint instance: the one pair `topBettiL`, `topBettiMark` (with `topBettiDegreeOneMark` and
`topBettiCohomologyMark`) satisfies all five Betti binders at once, `hDegreeOnePeriods`, `hMark`,
`hTransport` and `hflat` of `g34_actual_theoremA_of_premises` and `hflat` of
`g34_same_family_spread_of_premises`, so the suppliers of `hCycleClass`, `hRelative` and
`cycleClass` can target this same `L` and `mark`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §6, Lemma 6.1 (checked against source); the five named
row statements `g34_topBetti_hDegreeOnePeriods`, `g34_topBetti_hMark`, `g34_topBetti_hTransport`,
`g34_topBetti_hflat`, `g34_topBetti_spread_hflat`. -/
theorem g34_top_betti_named :
    (∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
        (show b2b_dual ((FixedPeriods).fiber m) from topBettiDegreeOneMark m x) l =
          b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x) ∧
    (∀ m, (topBettiMark m).trans (topBettiCohomologyMark m) =
        (markedSpreadCupWedge m).trans (exteriorPowerEquiv (topBettiDegreeOneMark m) 8)) ∧
    (∀ {m} (path : Path.Homotopic.Quotient m origin),
        (topBettiL.transport path).trans (topBettiCohomologyMark origin) =
          (topBettiCohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8)) ∧
    (∀ m (path : Path.Homotopic.Quotient m origin),
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          (((F).member m).polarized.isWeilType)).map
          ((topBettiMark m).trans (topBettiL.transport path)).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          (((F).member origin).polarized.isWeilType)).map (topBettiMark origin).toLinearMap) ∧
    (∀ (toOrigin : ∀ m, Path.Homotopic.Quotient m origin) m,
        (weilClassOf (finiteBetti_abelian ((F).univ m).X)
          (spec_bettiDeRhamIso_abelian ((F).univ m).X)
          (hodgeDecomposition_of_abelian ((F).univ m).X)
          (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
          ((F).member m).polarized.isWeilType).map
          ((topBettiMark m).trans (topBettiL.transport (toOrigin m))).toLinearMap =
        (weilClassOf (finiteBetti_abelian ((F).univ origin).X)
          (spec_bettiDeRhamIso_abelian ((F).univ origin).X)
          (hodgeDecomposition_of_abelian ((F).univ origin).X)
          (torusCohomology_cupProductOf ((F).univ origin).X) ((F).univ origin).W
          ((F).member origin).polarized.isWeilType).map (topBettiMark origin).toLinearMap) :=
  g34_top_betti_named_aux

example : (topBettiMark origin).trans (topBettiCohomologyMark origin) =
    (markedSpreadCupWedge origin).trans (exteriorPowerEquiv (topBettiDegreeOneMark origin) 8) :=
  g34_topBetti_hMark origin

#print axioms TopBetti.weilCupWedgeMarking_trans_symm
#print axioms g34_top_betti_package
#print axioms g34_top_betti_at_origin
#print axioms g34_topBetti_hDegreeOnePeriods
#print axioms g34_topBetti_hMark
#print axioms g34_topBetti_hTransport
#print axioms g34_topBetti_hflat
#print axioms g34_topBetti_spread_hflat
#print axioms g34_top_betti_named
#print axioms TopBetti.topBetti_transport_all
#print axioms TopBetti.topBetti_flat_all

end HodgeLean.Foundations.Program.G34Native
