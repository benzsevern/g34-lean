module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.TopBettiDefs

/-! # Proofs for the Betti package of the G34 top assembly

The degree-one comparison of the fixed integral periods, the eighth exterior power of its
dual local system, and the cup–wedge marking, read at the binders of
`g34_actual_theoremA_of_premises`. The public statements are in `Assembly.TopBetti`. -/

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

namespace TopBetti

set_option maxHeartbeats 400000 in
/-- Composing a degree cast with an inverse on the right: a cast along `k = 4` of
`C ≫ E ≫ g`, followed by `g⁻¹`, is the cast of `C` followed by `E`. The two casts may use
different proofs of `k = 4`.
Source: `Eq.mpr` on a proof of `k = 4` with `k` a variable (`subst`). -/
theorem castDegree_trans_trans_symm (X : Over (Spec ↧ℂ)) {U W Z : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]
    {k : ℕ} (h h' : k = 4) (C : HQ X (2 * 4) ≃ₗ[ℚ] U) (E : U ≃ₗ[ℚ] W) (g : W ≃ₗ[ℚ] Z) :
    (Eq.mpr (id (congrArg (fun a ↦ HQ X (2 * a) ≃ₗ[ℚ] Z) h)) (C.trans (E.trans g))).trans
        g.symm =
      (Eq.mpr (id (congrArg (fun a ↦ HQ X (2 * a) ≃ₗ[ℚ] U) h')) C).trans E := by
  subst h
  show (C.trans (E.trans g)).trans g.symm = C.trans E
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
/-- The cup–wedge marking of the boundary family, followed by the inverse exterior-power
identification, is the marked-spread cup–wedge comparison followed by the exterior power of the
inverse degree-one comparison. Both sides cast along `f1_weilDegree = 4`.
Source: the definitions `weilCupWedgeMarking` and `markedSpreadCupWedge`;
`castDegree_trans_trans_symm`. -/
theorem weilCupWedgeMarking_trans_symm (V L : d1_LocalSystem B)
    (compare : ∀ m, V.fiber m ≃ₗ[ℚ] HQ ((F).univ m).X 1)
    (e : ∀ m, (⋀[ℚ]^8 (V.fiber m)) ≃ₗ[ℚ] L.fiber m) (m : B) :
    (weilCupWedgeMarking (F).univ (fun m ↦ ((F).member m).polarized) V L compare e m).trans
        (e m).symm =
      (markedSpreadCupWedge m).trans (exteriorPowerEquiv (compare m).symm 8) := by
  unfold weilCupWedgeMarking markedSpreadCupWedge
  have hdegree : f1_weilDegree ((F).univ m) = 4 :=
    (weil_member_hodge_dimensions ((F).univ m) ((F).member m).polarized).2.1
  exact castDegree_trans_trans_symm ((F).univ m).X hdegree hdegree _ _ (e m)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- For a degree-one comparison with the period identity, the quadratic action read through the
comparison commutes with transport of the fixed dual system (which is trivial).
Source: `b2b_dualTransport_const`; `weil_period_character_compare_action` at both ends. -/
theorem compare_J_transport
    (compare : ∀ m, (FixedDual).fiber m ≃ₗ[ℚ] HQ ((F).univ m).X 1)
    (heval : ∀ m (x : b2b_dual ((FixedPeriods).fiber m)) (l : (FixedPeriods).fiber m),
      b63g4_periodEval ((F).univ m).X (FixedMarkings m l) (compare m x) = x l)
    {m m' : B} (path : Path.Homotopic.Quotient m m') (x : (FixedDual).fiber m) :
    (FixedDual).transport path ((compare m).symm (((F).univ m).W.J (compare m x))) =
      (compare m').symm (((F).univ m').W.J (compare m' ((FixedDual).transport path x))) := by
  have hq : (0 : ℚ) < 1 := zero_lt_one
  rw [show (FixedDual).transport path x = x from
    b2b_dualTransport_const (weil_period_Lattice (Fin 4 ⊕ Fin 4)) path x]
  rw [show (FixedDual).transport path ((compare m).symm (((F).univ m).W.J (compare m x))) =
    (compare m).symm (((F).univ m).W.J (compare m x)) from
      b2b_dualTransport_const (weil_period_Lattice (Fin 4 ⊕ Fin 4)) path _]
  exact (weil_period_character_compare_action 3 1 hq (F).univ
    boundary_g34_universalFamily_fibres m (compare m) (heval m) x).trans
    (weil_period_character_compare_action 3 1 hq (F).univ
      boundary_g34_universalFamily_fibres m' (compare m') (heval m') x).symm

set_option maxHeartbeats 400000 in
/-- The named transport identity along every path: transport along `topBettiL` followed by
`topBettiCohomologyMark` is `topBettiCohomologyMark` followed by the eighth exterior power of
transport of the fixed dual system.
Source: `TopBetti.ingredients_transport`, rearranged. -/
theorem topBetti_transport_all {m m' : B} (path : Path.Homotopic.Quotient m m') :
    (topBettiL.transport path).trans (topBettiCohomologyMark m') =
      (topBettiCohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8) := by
  unfold topBettiL topBettiCohomologyMark
  ext x
  have h := DFunLike.congr_fun (ingredients_transport path) ((ingredients.e m).symm x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
  simp only [LinearEquiv.trans_apply, h, LinearEquiv.symm_apply_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The named flatness identity along every path: the Weil subspace at `m`, carried by
`topBettiMark m` and transport along `topBettiL`, is the Weil subspace at `m'` carried by
`topBettiMark m'`.
Source: `wtr_weilClass_map_transport_of_commutes` with `TopBetti.ingredients_transport` and
`compare_J_transport`. -/
theorem topBetti_flat_all {m m' : B} (path : Path.Homotopic.Quotient m m') :
    (weilClassOf (finiteBetti_abelian ((F).univ m).X)
      (spec_bettiDeRhamIso_abelian ((F).univ m).X)
      (hodgeDecomposition_of_abelian ((F).univ m).X)
      (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
      (((F).member m).polarized.isWeilType)).map
      ((topBettiMark m).trans (topBettiL.transport path)).toLinearMap =
    (weilClassOf (finiteBetti_abelian ((F).univ m').X)
      (spec_bettiDeRhamIso_abelian ((F).univ m').X)
      (hodgeDecomposition_of_abelian ((F).univ m').X)
      (torusCohomology_cupProductOf ((F).univ m').X) ((F).univ m').W
      (((F).member m').polarized.isWeilType)).map (topBettiMark m').toLinearMap :=
  wtr_weilClass_map_transport_of_commutes (F).univ (fun m ↦ ((F).member m).polarized)
    (FixedDual) topBettiL ingredients.compare ingredients.e path (ingredients_transport path)
    (compare_J_transport ingredients.compare ingredients_periods path)

end TopBetti

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_topBetti_hDegreeOnePeriods_aux :
    ∀ m (x : HQ ((F).univ m).X 1) (l : (FixedPeriods).fiber m),
        (show b2b_dual ((FixedPeriods).fiber m) from topBettiDegreeOneMark m x) l =
          b63g4_periodEval ((F).univ m).X (FixedMarkings m l) x := by
  intro m x l
  have h := TopBetti.ingredients_periods m ((TopBetti.ingredients.compare m).symm x) l
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_topBetti_hMark_aux :
    ∀ m, (topBettiMark m).trans (topBettiCohomologyMark m) =
        (markedSpreadCupWedge m).trans (exteriorPowerEquiv (topBettiDegreeOneMark m) 8) :=
  fun m ↦ TopBetti.weilCupWedgeMarking_trans_symm (FixedDual) topBettiL
    TopBetti.ingredients.compare TopBetti.ingredients.e m

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_topBetti_hTransport_aux :
    ∀ {m} (path : Path.Homotopic.Quotient m origin),
        (topBettiL.transport path).trans (topBettiCohomologyMark origin) =
          (topBettiCohomologyMark m).trans (exteriorPowerEquiv ((FixedDual).transport path) 8) :=
  fun path ↦ TopBetti.topBetti_transport_all path

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_topBetti_hflat_aux :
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
  fun _ path ↦ TopBetti.topBetti_flat_all path

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_topBetti_spread_hflat_aux :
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
  fun toOrigin m ↦ TopBetti.topBetti_flat_all (toOrigin m)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_top_betti_named_aux :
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
  ⟨g34_topBetti_hDegreeOnePeriods_aux, g34_topBetti_hMark_aux, g34_topBetti_hTransport_aux,
    g34_topBetti_hflat_aux, g34_topBetti_spread_hflat_aux⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
theorem g34_top_betti_package_aux :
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
  ⟨topBettiL, topBettiMark, topBettiDegreeOneMark, topBettiCohomologyMark,
    g34_topBetti_hDegreeOnePeriods_aux, g34_topBetti_hMark_aux,
    fun path ↦ TopBetti.topBetti_transport_all path, fun path ↦ TopBetti.topBetti_flat_all path⟩

end HodgeLean.Foundations.Program.G34Native
