module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationDefs
public import HodgeLean.Foundations.Program.RelativeTorusThetaSectionsDefs
public import HodgeLean.Foundations.Program.SchoenPolynomialProjectiveSpace
public import HodgeLean.Foundations.Program.TorusAlgebraizationB54Naturality

import HodgeLean.Adapters.ThetaExistenceProofs
import HodgeLean.Foundations.Program.VariationHodgePeriod
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.SchoenCycleS3PolynomialPoints
import HodgeLean.Foundations.Program.SchoenProjMapBase
import HodgeLean.Foundations.Program.RelativeTorusTheta
import all HodgeLean.Foundations.Program.RelativeTorusThetaProofs
import HodgeLean.Foundations.Program.RelativeTorusThetaSections
import all HodgeLean.Foundations.Program.RelativeTorusThetaSectionsProofs

public section

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Foundations.Program HodgeLean.Papers Module
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators ContDiff Manifold Matrix TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Q" => weil_period_E (weil_period_diag 3 1)

local notation "GraphInput" => PeriodBase × Cover
local notation "GraphModel" => (ModelWithCorners.prod 𝓘(ℂ, PeriodModel) 𝓘(ℂ, Cover))

private theorem graphPeriodShift_contMDiff (l : Λ) :
    ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, Cover) ω
      (fun τ : PeriodBase ↦ graphPeriodShift τ l) := by
  have hperiod : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, PeriodModel) ω
      (fun τ : PeriodBase ↦ (τ : PeriodModel)) := contMDiff_subtype_val
  have hentry (i j : Fin 4) : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω
      (fun τ : PeriodBase ↦ wtr_toMat 4 τ i j) :=
    contMDiff_pi_module_iff.mp hperiod _
  apply contMDiff_pi_module_iff.mpr
  intro k
  let spectral (s : ℂ) (i : Fin 4 ⊕ Fin 4) : ℂ :=
    (2 * (weil_period_normalization 3 1 i : ℂ))⁻¹ *
      weil_period_spectral s i (b2_incl Λ l)
  rcases k with j | j
  · change ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω (fun τ : PeriodBase ↦
      graphPeriodShift τ l (Sum.inl j))
    simp only [graphPeriodShift, graphQuotientCoordinates, LinearMap.pi_apply, Sum.elim_inl,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact contMDiff_const.sub
      (ContMDiff.sum fun i _ ↦ (hentry i j).mul (contMDiff_const (c := spectral 1 _)))
  · change ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω (fun τ : PeriodBase ↦
      graphPeriodShift τ l (Sum.inr j))
    simp only [graphPeriodShift, graphQuotientCoordinates, LinearMap.pi_apply, Sum.elim_inr,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact contMDiff_const.sub
      (ContMDiff.sum fun i _ ↦ (hentry j i).mul (contMDiff_const (c := spectral (-1) _)))

theorem graphPolarizationFactor_contMDiff_aux (l : Λ) :
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover)) 𝓘(ℂ) ω
      (fun p : PeriodBase × Cover ↦ graphPolarizationFactor p.1 l p.2) := by
  have hshift : ContMDiff GraphModel 𝓘(ℂ, Cover) ω
      (fun p : GraphInput ↦ graphPeriodShift p.1 l) :=
    (graphPeriodShift_contMDiff l).comp contMDiff_fst
  let pairing : Cover →L[ℂ] ℂ :=
    (((Q).baseChange ℂ (b2_incl Λ l)).comp graphQuotientLift).toContinuousLinearMap
  have hpair : ContMDiff 𝓘(ℂ, Cover) 𝓘(ℂ) ω pairing := pairing.contDiff.contMDiff
  let half : Cover →L[ℂ] Cover := (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Cover
  have hhalf : ContMDiff 𝓘(ℂ, Cover) 𝓘(ℂ, Cover) ω half := half.contDiff.contMDiff
  have harg : ContMDiff GraphModel 𝓘(ℂ, Cover) ω
      (fun p : GraphInput ↦ p.2 + (2 : ℂ)⁻¹ • graphPeriodShift p.1 l) :=
    contMDiff_snd.add (hhalf.comp hshift)
  have hexp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Complex.exp :=
    Complex.contDiff_exp.contMDiff
  exact contMDiff_const.mul (hexp.comp (contMDiff_const.mul (hpair.comp harg)))

namespace BoundaryPeriodPolarizationProofs

theorem graphPeriodShift_mkQ (τ : PeriodBase) (l : Λ) :
    (filtration τ).mkQ (graphQuotientLift (graphPeriodShift τ l)) = b2_latticeMap Λ (filtration τ) l := by
  have h := (Submodule.Quotient.mk_eq_zero (filtration τ)).mpr
    (graphQuotientCoordinates_remainder_mem τ (b2_incl Λ l))
  change (filtration τ).mkQ
    (b2_incl Λ l - graphQuotientLift (graphPeriodShift τ l)) = 0 at h
  exact (sub_eq_zero.mp ((map_sub (filtration τ).mkQ _ _).symm.trans h)).symm

theorem graphThetaCoordinates_add_shift (τ : PeriodBase) (l : Λ) (z : Cover) :
    graphThetaCoordinates τ (z + graphPeriodShift τ l) =
      graphThetaCoordinates τ z + b5_lattice Λ (filtration τ) l := by
  have hshift : graphThetaCoordinates τ (graphPeriodShift τ l) = b5_lattice Λ (filtration τ) l :=
    congrArg (b2_coord _) (graphPeriodShift_mkQ τ l)
  exact (map_add (graphThetaCoordinates τ) z (graphPeriodShift τ l)).trans
    (congrArg (graphThetaCoordinates τ z + ·) hshift)

/-- Identify evaluation in the actual degree-one polynomial chart with homogeneous coordinates. -/
theorem complexPolynomialAwayPoint {n : ℕ} (u : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (hi : u i ≠ 0) :
    let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    let hUnit : IsUnit (MvPolynomial.eval u (MvPolynomial.X i)) :=
      isUnit_iff_ne_zero.mpr (by simpa only [MvPolynomial.eval_X] using hi)
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (b54_awayEvaluation (G := G) (MvPolynomial.eval u)
      (MvPolynomial.X i) hUnit)) ≫ Proj.awayι G (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one ≫
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
      ComplexProjectiveSpace.vectorToProjectiveSpace u
        (ComplexProjectiveSpace.vector_ne_zero_of_coordinate u i hi) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  have htransport (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p.IsHomogeneous 1)
      (he : MvPolynomial.eval u p ≠ 0) (h : p = MvPolynomial.X i)
      (hpoint : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (s2e_complexPolynomialChartEvaluation u p he)) ≫
        Proj.awayι G p hp zero_lt_one ≫
        (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
        ComplexProjectiveSpace.vectorToProjectiveSpace u
          (ComplexProjectiveSpace.vector_ne_zero_of_coordinate u i hi)) :
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (b54_awayEvaluation (G := G) (MvPolynomial.eval u)
        (MvPolynomial.X i)
        (isUnit_iff_ne_zero.mpr (by simpa only [MvPolynomial.eval_X] using hi)))) ≫
        Proj.awayι G (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one ≫
        (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
        ComplexProjectiveSpace.vectorToProjectiveSpace u
          (ComplexProjectiveSpace.vector_ne_zero_of_coordinate u i hi) := by
    subst p
    exact hpoint
  exact htransport _ _ _ (s2_polynomialIntegralCoordinates_X ℂ (Fin (n + 1)) i)
    (s2e_complexPolynomialChartEvaluation_point u i hi)

end BoundaryPeriodPolarizationProofs

private theorem graphLift_pairing_zero (z w : Cover) :
    (Q).baseChange ℂ (graphQuotientLift z) (graphQuotientLift w) = 0 := by
  let eig (i : Fin 4 ⊕ Fin 4) := weil_period_eigen (weil_period_normalization 3 1)
    (Sum.elim (fun _ : Fin 4 ↦ (1 : ℂ)) (fun _ : Fin 4 ↦ -1) i) i
  have hlift (v : Cover) : graphQuotientLift v = ∑ i, v i • eig i := by
    rw [graphQuotientLift, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> rfl
  rw [hlift z, hlift w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_eq_zero]
  right
  dsimp only [eig]
  rw [weil_period_pairing_eigen]
  split
  · rename_i h
    subst j
    simp only [sub_self, zero_div, mul_zero]
  · rfl

theorem graphPolarizationFactor_gauge_aux (τ : PeriodBase) (l : Λ) (z : Cover) :
    graphPolarizationFactor τ l z * graphPolarizationGauge τ z =
      graphPolarizationGauge τ (z + graphPeriodShift τ l) *
        b5_factor Λ (filtration τ) (graphPolarization_weightOne τ) Q l
          (graphThetaCoordinates τ z) := by
  let F := filtration τ
  let W := graphPolarization_weightOne τ
  let P := (Q).baseChange ℂ
  let x := graphThetaCoordinates τ z
  let y := b5_lattice Λ F l
  let S := graphQuotientLift z
  let A := graphQuotientLift (graphPeriodShift τ l)
  let T := b5_lift Λ F W x
  let B := b5_lift Λ F W y
  let C := b2_conj Λ B
  have hL : b2_incl Λ l = C + B := b5_lift_lattice_decomposition Λ F W l
  have hlift (v : ℂ ⊗[ℤ] Λ) :
      v - b5_lift Λ F W (b2_coord _ (F.mkQ v)) ∈ F := by
    let D := b2_conjSubmodule Λ F
    let coord := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)
    have hs : F.quotientEquivOfIsCompl D W (coord.symm (coord (F.mkQ v))) =
        D.projectionOnto F W.symm v :=
      (congrArg (F.quotientEquivOfIsCompl D W) (coord.symm_apply_apply (F.mkQ v))).trans
        (Submodule.quotientEquivOfIsCompl_apply_mk W v)
    have hp : b5_lift Λ F W (b2_coord _ (F.mkQ v)) = D.projection F W.symm v :=
      congrArg (fun x : D ↦ x.val) hs
    rw [hp]
    exact Submodule.sub_projection_mem W.symm v
  have hS : S - T ∈ F := hlift S
  have hA : A - B ∈ F := by
    have h := hlift A
    change A - b5_lift Λ F W (b2_coord _ (F.mkQ A)) ∈ F at h
    rw [show F.mkQ A = b2_latticeMap Λ F l from
      BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ τ l] at h
    exact h
  have hC : C ∈ F := b5_conj_lift_mem Λ F W y
  have hR := graphPolarization_riemann τ
  have hCS : P C (S - T) = 0 := hR.isotropic C hC (S - T) hS
  have hCA : P C (A - B) = 0 := hR.isotropic C hC (A - B) hA
  have hSTAB : P (S - T) (A - B) = 0 := hR.isotropic (S - T) hS (A - B) hA
  have hTB : P T B = 0 := by
    change (Q).baseChange ℂ T B = 0
    rw [← b2v_conj_conj T, ← b2v_conj_conj B, b2a_baseChange_conj,
      hR.isotropic _ (b5_conj_lift_mem Λ F W x) _ hC, map_zero]
  have hSA : P S A = 0 := graphLift_pairing_zero z _
  have hAS : P A S = 0 := graphLift_pairing_zero _ z
  have hSS : P S S = 0 := graphLift_pairing_zero z z
  have hAA : P A A = 0 := graphLift_pairing_zero _ _
  have hBS : P B S = -P S B := b2a_baseChange_antisymm Q hR.alt B S
  have hBA : P B A = -P A B := b2a_baseChange_antisymm Q hR.alt B A
  have hBC : P B C = -P C B := b2a_baseChange_antisymm Q hR.alt B C
  have hTA : P T A = -P A T := b2a_baseChange_antisymm Q hR.alt T A
  have hexponent :
      2 * Real.pi * Complex.I * P (C + B) (S + (2 : ℂ)⁻¹ • A) +
          Real.pi * Complex.I * P S (S - T) =
        Real.pi * Complex.I * P (S + A) (S + A - (T + B)) +
          (Real.pi * (-2 * Complex.I * P T C) +
            (Real.pi / 2) * (-2 * Complex.I * P B C)) := by
    simp only [map_sub, LinearMap.sub_apply, hSA, hTB, hTA] at hCS hCA hSTAB
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      smul_eq_mul, hSA, hAS, hSS, hAA, hBS, hBA, hBC, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hCT : P T C = -P C T := b2a_baseChange_antisymm Q hR.alt T C
    rw [hCT]
    linear_combination Real.pi * Complex.I * (2 * hCS + hCA + hSTAB)
  have ht : b5_lift Λ F W (graphThetaCoordinates τ (z + graphPeriodShift τ l)) = T + B :=
    (congrArg (b5_lift Λ F W)
      (BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift τ l z)).trans
      (map_add (b5_lift Λ F W) x y)
  have hs : graphQuotientLift (z + graphPeriodShift τ l) = S + A :=
    map_add graphQuotientLift z (graphPeriodShift τ l)
  have hm : graphQuotientLift (z + (2 : ℂ)⁻¹ • graphPeriodShift τ l) = S + (2 : ℂ)⁻¹ • A := by
    rw [map_add, map_smul]
  unfold graphPolarizationFactor graphPolarizationGauge b5_factor b5_H
  rw [hL, hm, ht, hs, mul_assoc, mul_left_comm (Complex.exp _) (b5_chi Λ Q l : ℂ),
    ← Complex.exp_add, ← Complex.exp_add]
  exact congrArg (fun e : ℂ ↦ (b5_chi Λ Q l : ℂ) * Complex.exp e) hexponent

namespace BoundaryPeriodPolarizationProofs

private theorem graphNormalized_realColumn {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (υ : U) (j : Fin 8) :
    P.coord υ (b2_latticeMap Λ (filtration υ.val) (P.marking υ (Pi.single j 1, 0))) =
      (P.degree j : ℂ) • (Pi.single j 1 : Fin 8 → ℂ) := by
  funext i
  have hperiod := P.periods υ (Pi.single j 1) 0 i
  change P.coord υ (b2_latticeMap Λ (filtration υ.val)
    (P.marking υ (Pi.single j 1, 0))) i = _ at hperiod
  refine hperiod.trans ?_
  by_cases hi : i = j
  · subst i
    simp
  · simp [Pi.single_eq_of_ne hi]

private theorem graphNormalized_shift {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (υ : U) (z : Cover) (m n : Fin 8 → ℤ) :
    let x (z : Cover) := P.coord υ ((filtration υ.val).mkQ (graphQuotientLift z))
    x (z + graphPeriodShift υ.val (P.marking υ (m, n))) =
      x z + ((fun i ↦ (P.degree i : ℂ) * (m i : ℂ)) +
        (fun i ↦ ∑ j, P.omega υ i j * (n j : ℂ))) := by
  let x : Cover →ₗ[ℂ] (Fin 8 → ℂ) :=
    (P.coord υ).toLinearMap.comp ((filtration υ.val).mkQ.comp graphQuotientLift)
  let l := P.marking υ (m, n)
  have hp : x (graphPeriodShift υ.val l) =
      ((fun i ↦ (P.degree i : ℂ) * (m i : ℂ)) +
        (fun i ↦ ∑ j, P.omega υ i j * (n j : ℂ))) :=
    (congrArg (P.coord υ) (graphPeriodShift_mkQ υ.val l)).trans (funext (P.periods υ m n))
  exact (map_add x z (graphPeriodShift υ.val l)).trans (congrArg (x z + ·) hp)

/-- Express the graph quotient in the normalized period coordinates.
Source: `graphQuotientCoordinates_remainder_mem` and `b2_NormalizedThetaPeriods.periods`. -/
theorem graphNormalizedCoordinates_aux {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (hmark : ∀ υ ν : U, ∀ v, P.marking υ v = P.marking ν v) :
    (∀ υ : U, Function.Bijective (graphThetaCoordinates υ.val)) ∧
      ContMDiff GraphModel 𝓘(ℂ, Fin 8 → ℂ) ω
        (fun p : U × Cover ↦ P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2))) := by
  classical
  let W := Fin 8 → ℂ
  let reindex : Cover ≃ₗ[ℂ] W :=
    LinearEquiv.funCongrLeft ℂ ℂ ((finSumFinEquiv (m := 4) (n := 4)).symm : Fin 8 ≃ Fin 4 ⊕ Fin 4)
  let q (υ : U) := (filtration υ.val).mkQ.comp graphQuotientLift
  let x (υ : U) : W →ₗ[ℂ] W :=
    (P.coord υ).toLinearMap.comp ((q υ).comp reindex.symm.toLinearMap)
  have hq (υ : U) : Function.Surjective (q υ) := by
    intro w
    obtain ⟨v, rfl⟩ := (filtration υ.val).mkQ_surjective w
    exact ⟨graphQuotientCoordinates υ.val v,
      ((Submodule.Quotient.eq (filtration υ.val)).mpr
        (graphQuotientCoordinates_remainder_mem υ.val v)).symm⟩
  have hx (υ : U) : Function.Bijective (x υ) := by
    have hs : Function.Surjective (x υ) :=
      (P.coord υ).surjective.comp ((hq υ).comp reindex.symm.surjective)
    exact ⟨(LinearMap.injective_iff_surjective (f := x υ)).mpr hs, hs⟩
  refine ⟨fun υ ↦ ⟨?_, (b2_coord _).surjective.comp (hq υ)⟩, ?_⟩
  · intro a b hab
    apply reindex.injective
    apply (hx υ).1
    let coord := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ filtration υ.val)
    change coord (q υ a) = coord (q υ b) at hab
    change P.coord υ (q υ (reindex.symm (reindex a))) =
      P.coord υ (q υ (reindex.symm (reindex b)))
    rw [reindex.symm_apply_apply, reindex.symm_apply_apply, coord.injective hab]
  let d (i : Fin 8) : ℂ := P.degree i
  have hd (i : Fin 8) : d i ≠ 0 := by
    change (P.degree i : ℂ) ≠ 0
    exact_mod_cast (P.degree_pos i).ne'
  -- The marked real columns give the inverse coordinate map.
  let M (υ : U) : Matrix (Fin 8) (Fin 8) ℂ := fun i j ↦
    reindex (graphPeriodShift υ.val (P.marking υ (Pi.single j 1, 0))) i / d j
  have hcol (υ : U) (j : Fin 8) :
      x υ (fun i ↦ M υ i j) = Pi.single j 1 := by
    have hp : P.coord υ (b2_latticeMap Λ (filtration υ.val)
        (P.marking υ (Pi.single j 1, 0))) =
          d j • (Pi.single j 1 : W) := graphNormalized_realColumn P υ j
    have hvec : (fun i ↦ M υ i j) =
        (d j)⁻¹ • reindex (graphPeriodShift υ.val (P.marking υ (Pi.single j 1, 0))) := by
      funext i
      exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
    rw [hvec, map_smul]
    change (d j)⁻¹ •
      P.coord υ (q υ (reindex.symm (reindex
        (graphPeriodShift υ.val (P.marking υ (Pi.single j 1, 0)))))) = _
    rw [LinearEquiv.symm_apply_apply]
    change (d j)⁻¹ • P.coord υ ((filtration υ.val).mkQ
      (graphQuotientLift (graphPeriodShift υ.val (P.marking υ (Pi.single j 1, 0))))) = _
    have hshift := congrArg (P.coord υ)
      (graphPeriodShift_mkQ υ.val (P.marking υ (Pi.single j 1, 0)))
    rw [hshift.trans hp, smul_smul, inv_mul_cancel₀ (hd j), one_smul]
  have hM (υ : U) : Matrix.toLin' (M υ) =
      (LinearEquiv.ofBijective (x υ) (hx υ)).symm.toLinearMap := by
    apply (Pi.basisFun ℂ (Fin 8)).ext
    intro j
    apply (hx υ).1
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    exact (hcol υ j).trans ((LinearEquiv.ofBijective (x υ) (hx υ)).apply_symm_apply _).symm
  have hdet (υ : U) : (M υ).det ≠ 0 := by
    rw [← LinearMap.det_toLin', hM]
    exact (LinearEquiv.ofBijective (x υ) (hx υ)).symm.isUnit_det'.ne_zero
  have hMhol (i j : Fin 8) : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω
      (fun υ : U ↦ M υ i j) := by
    by_cases hU : Nonempty U
    · obtain ⟨υ₀⟩ := hU
      have hs := (graphPeriodShift_contMDiff (P.marking υ₀ (Pi.single j 1, 0))).comp
        (contMDiff_subtype_val : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, PeriodModel) ω
          (fun υ : U ↦ υ.val))
      have he := (contMDiff_pi_module_iff.mp hs ((finSumFinEquiv (m := 4) (n := 4)).symm i)).mul
        (contMDiff_const (c := (d j)⁻¹))
      refine he.congr fun υ ↦ ?_
      simp only [M, hmark υ υ₀, div_eq_mul_inv] <;> rfl
    · intro υ
      exact (hU ⟨υ⟩).elim
  have hInv (i j : Fin 8) : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω
      (fun υ : U ↦ (M υ)⁻¹ i j) :=
    contMDiffOn_univ.mp (d1per_contMDiffOn_inv
      (fun i j ↦ (hMhol i j).contMDiffOn) (fun υ _ ↦ hdet υ) i j)
  have hz : ContMDiff GraphModel 𝓘(ℂ, W) ω (fun p : U × Cover ↦ reindex p.2) :=
    reindex.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd
  have hhol : ContMDiff GraphModel 𝓘(ℂ, W) ω
      (fun p : U × Cover ↦ (M p.1)⁻¹ *ᵥ reindex p.2) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    change ContMDiff GraphModel 𝓘(ℂ) ω
      (fun p : U × Cover ↦ ∑ j, (M p.1)⁻¹ i j * reindex p.2 j)
    exact ContMDiff.sum fun j _ ↦
      ((hInv i j).comp contMDiff_fst).mul (contMDiff_pi_module_iff.mp hz j)
  refine hhol.congr fun p ↦ ?_
  have hmul (v : W) : (M p.1) *ᵥ x p.1 v = v := by
    rw [← Matrix.toLin'_apply, hM]
    exact (LinearEquiv.ofBijective (x p.1) (hx p.1)).symm_apply_apply v
  have h := congrArg (fun v ↦ (M p.1)⁻¹ *ᵥ v) (hmul (reindex p.2))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet p.1)),
    Matrix.one_mulVec] at h
  change P.coord p.1 (q p.1 (reindex.symm (reindex p.2))) = _ at h
  rw [reindex.symm_apply_apply] at h
  exact h

/-- Match the graph cube factor on both families of normalized periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§2.2, 3.1. -/
theorem graphNormalizedCubeFactor_aux {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (hmark : ∀ υ ν : U, ∀ v, P.marking υ v = P.marking ν v)
    (hx : ContMDiff GraphModel 𝓘(ℂ, Fin 8 → ℂ) ω
      (fun p : U × Cover ↦ P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2)))) :
    ∃ (t : U → (Fin 8 → ℂ)) (μ : U × Cover → ℂ),
      ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, Fin 8 → ℂ) ω t ∧
      ContMDiff GraphModel 𝓘(ℂ) ω μ ∧
      (∀ p, μ p ≠ 0) ∧
      ∀ (υ : U) (z : Cover) (m n : Fin 8 → ℤ),
        let a := υ.val
        let x := P.coord υ ((filtration a).mkQ (graphQuotientLift z)) - t υ
        let l := P.marking υ (m, n)
        graphPolarizationFactor a l z ^ 3 * μ (υ, z) =
          μ (υ, z + graphPeriodShift a l) *
            Complex.exp (-3 * Real.pi * Complex.I *
              ((∑ i, ∑ j, (n i : ℂ) * P.omega υ i j * (n j : ℂ)) +
                2 * ∑ i, (n i : ℂ) * x i)) := by
  classical
  by_cases hU : Nonempty U
  · obtain ⟨υ₀⟩ := hU
    let W := Fin 8 → ℂ
    let Z := Fin 8 → ℤ
    let V := ℂ ⊗[ℤ] Λ
    let a (m : Z) := P.marking υ₀ (m, 0)
    let c (n : Z) := P.marking υ₀ (0, n)
    let d (i : Fin 8) : ℂ := P.degree i
    have hd (i : Fin 8) : d i ≠ 0 := by
      change (P.degree i : ℂ) ≠ 0
      exact_mod_cast (P.degree_pos i).ne'
    let A : W →ₗ[ℂ] V := Fintype.linearCombination ℂ
      (fun i ↦ (d i)⁻¹ • b2_incl Λ (a (Pi.single i 1)))
    let α (m : Z) : W := fun i ↦ d i * (m i : ℂ)
    let β (υ : U) (n : Z) : W := fun i ↦ ∑ j, P.omega υ i j * (n j : ℂ)
    let x (p : U × Cover) := P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2))
    let q := (Q).baseChange ℂ
    have hA (υ : U) (w : W) :
        P.coord υ ((filtration υ.val).mkQ (A w)) = w := by
      have hb (i : Fin 8) : P.coord υ
          ((filtration υ.val).mkQ (b2_incl Λ (a (Pi.single i 1)))) =
          d i • (Pi.single i 1 : W) := by
        have hmark' : a (Pi.single i 1) = P.marking υ (Pi.single i 1, 0) := hmark υ₀ υ _
        exact (congrArg (fun l ↦ P.coord υ ((filtration υ.val).mkQ (b2_incl Λ l)))
          hmark').trans (graphNormalized_realColumn P υ i)
      let b : V →ₗ[ℂ] W := (P.coord υ).toLinearMap.comp (filtration υ.val).mkQ
      change b (A w) = w
      have hAw : A w = ∑ i, w i • ((d i)⁻¹ • b2_incl Λ (a (Pi.single i 1))) :=
        Fintype.linearCombination_apply ℂ _ _
      calc
        b (A w) = ∑ i, b (w i • ((d i)⁻¹ • b2_incl Λ (a (Pi.single i 1)))) :=
          (congrArg b hAw).trans (map_sum b _ _)
        _ = ∑ i, w i • (Pi.single i 1 : W) := by
          apply Finset.sum_congr rfl
          intro i _
          have hbi : b (b2_incl Λ (a (Pi.single i 1))) = d i • (Pi.single i 1 : W) := hb i
          rw [map_smul, map_smul, hbi, smul_smul (d i)⁻¹ (d i),
            inv_mul_cancel₀ (hd i), one_smul]
        _ = w := by
          simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin 8)).sum_repr w
    have hpair (l k : Λ) : q (b2_incl Λ l) (b2_incl Λ k) = (Q l k : ℂ) := by
      change (Q).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℤ] l) ((1 : ℂ) ⊗ₜ[ℤ] k) = _
      rw [LinearMap.BilinForm.baseChange_tmul, mul_one, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul,
        mul_one]
    have haa (m m' : Z) : Q (a m) (a m') = 0 := by
      have hp := P.pairing υ₀ m 0 m' 0
      change Q (a m) (a m') = _ at hp
      exact hp.trans (by simp)
    have hcc (n n' : Z) : Q (c n) (c n') = 0 := by
      have hp := P.pairing υ₀ 0 n 0 n'
      change Q (c n) (c n') = _ at hp
      exact hp.trans (by simp)
    have hAsum (v : W) :
        A v = ∑ i, v i • ((d i)⁻¹ • b2_incl Λ (a (Pi.single i 1))) :=
      Fintype.linearCombination_apply ℂ _ _
    have hAA (v w : W) : q (A v) (A w) = 0 := by
      rw [hAsum v]
      rw [congrArg (fun T : V →ₗ[ℂ] ℂ ↦ T (A w)) (map_sum q _ _), LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hq (j : Fin 8) :
          q (b2_incl Λ (a (Pi.single i 1))) (b2_incl Λ (a (Pi.single j 1))) = 0 :=
        (hpair _ _).trans (by rw [haa, Int.cast_zero])
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hAsum w]
      simp only [map_sum, map_smul, hq, smul_zero, Finset.sum_const_zero]
    let N (n : Z) (w : W) : ℂ := ∑ i, (n i : ℂ) * w i
    have hlA (m n : Z) (w : W) :
        q (b2_incl Λ (P.marking υ₀ (m, n))) (A w) = - N n w := by
      have hb (i : Fin 8) : Q (P.marking υ₀ (m, n)) (a (Pi.single i 1)) =
          -((P.degree i : ℤ) * n i) := by
        have hp := P.pairing υ₀ m n (Pi.single i 1) 0
        change Q (P.marking υ₀ (m, n)) (a (Pi.single i 1)) = _ at hp
        refine hp.trans ?_
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      change _ = -∑ i, (n i : ℂ) * w i
      rw [hAsum, map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hq : q (b2_incl Λ (P.marking υ₀ (m, n))) (b2_incl Λ (a (Pi.single i 1))) =
          -(d i * (n i : ℂ)) := (hpair _ _).trans (by
        rw [hb, Int.cast_neg, Int.cast_mul, Int.cast_natCast])
      rw [map_smul, map_smul, hq]
      simp only [smul_eq_mul]
      field_simp [hd i]
      <;> ring
    let χ (l : Λ) : ℂ := (b5_chi Λ Q l : ℂ) ^ 3
    have χnz (l : Λ) : χ l ≠ 0 := pow_ne_zero _ (b5_chi Λ Q l).coe_ne_zero
    have χzero : χ 0 = 1 := by simp [χ, b5_chi, b5_refinement]
    have χadd (l k : Λ) (hlk : Q l k = 0) : χ (l + k) = χ l * χ k := by
      simp only [χ, b5_semicharacter Λ (filtration υ₀.val) (graphPolarization_weightOne υ₀.val)
        Q (graphPolarization_riemann υ₀.val), hlk, Int.cast_zero, mul_zero, Circle.exp_zero,
        mul_one, Circle.coe_mul, mul_pow]
    let la (i : Fin 8) := Complex.log (χ (a (Pi.single i 1)))
    let lc (i : Fin 8) := Complex.log (χ (c (Pi.single i 1)))
    have hχa (m : Z) : Complex.exp (∑ i, (m i : ℂ) * la i) = χ (a m) := by
      refine RelativeTorusThetaSections.character_log_exp (χ ∘ a) ?_ ?_ (fun _ ↦ χnz _) m
      · change χ (P.marking υ₀ 0) = 1
        exact (congrArg χ (map_zero (P.marking υ₀))).trans χzero
      · intro v w
        change χ (P.marking υ₀ (v + w, 0)) = χ (a v) * χ (a w)
        rw [show ((v + w, 0) : Z × Z) = (v, 0) + (w, 0) by simp, map_add]
        exact χadd _ _ (haa v w)
    have hχc (n : Z) : Complex.exp (∑ i, (n i : ℂ) * lc i) = χ (c n) := by
      refine RelativeTorusThetaSections.character_log_exp (χ ∘ c) ?_ ?_ (fun _ ↦ χnz _) n
      · change χ (P.marking υ₀ 0) = 1
        exact (congrArg χ (map_zero (P.marking υ₀))).trans χzero
      · intro v w
        change χ (P.marking υ₀ (0, v + w)) = χ (c v) * χ (c w)
        rw [show ((0, v + w) : Z × Z) = (0, v) + (0, w) by simp, map_add]
        exact χadd _ _ (hcc v w)
    let L : W →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ (fun i ↦ la i / d i)
    let t (υ : U) : W := fun i ↦ (lc i - L (fun j ↦ P.omega υ j i)) / (6 * Real.pi * Complex.I)
    let E (p : U × Cover) : ℂ :=
      q (graphQuotientLift p.2) (graphQuotientLift p.2 - A (x p))
    let μ (p : U × Cover) : ℂ := Complex.exp (3 * Real.pi * Complex.I * E p + L (x p))
    have ht : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, W) ω t := by
      apply contMDiff_pi_module_iff.mpr
      intro i
      have h : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, W) ω
          (fun υ : U ↦ fun j ↦ P.omega υ j i) :=
        contMDiff_pi_module_iff.mpr (fun j ↦ P.omega_holomorphic j i)
      change ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ) ω
        (fun υ : U ↦ (lc i - L (fun j ↦ P.omega υ j i)) / (6 * Real.pi * Complex.I))
      simp only [div_eq_mul_inv]
      exact ((contMDiff_const (c := lc i)).sub
        (L.toContinuousLinearMap.contDiff.contMDiff.comp h)).mul contMDiff_const
    have hμ : ContMDiff GraphModel 𝓘(ℂ) ω μ := by
      let b := b2_coord V
      let s := (b.toLinearMap.comp graphQuotientLift).toContinuousLinearMap
      let A' := (b.toLinearMap.comp A).toContinuousLinearMap
      let q' := (q.compl₁₂ b.symm.toLinearMap b.symm.toLinearMap).toContinuousBilinearMap
      have hs : ContMDiff GraphModel 𝓘(ℂ, _) ω (fun p : U × Cover ↦ s p.2) :=
        s.contDiff.contMDiff.comp contMDiff_snd
      have hk := hs.sub (A'.contDiff.contMDiff.comp hx)
      have he : ContMDiff GraphModel 𝓘(ℂ) ω E := by
        refine ((q'.contDiff.contMDiff.comp hs).clm_apply hk).congr fun p ↦ ?_
        change q _ _ = q (b.symm (b _)) (b.symm (b _ - b _))
        rw [LinearEquiv.symm_apply_apply, ← map_sub b, LinearEquiv.symm_apply_apply]
      exact Complex.contDiff_exp.contMDiff.comp
        ((contMDiff_const.mul he).add (L.toContinuousLinearMap.contDiff.contMDiff.comp hx))
    refine ⟨t, μ, ht, hμ, fun _ ↦ Complex.exp_ne_zero _, fun υ z m n ↦ ?_⟩
    let l := P.marking υ (m, n)
    let L₀ := b2_incl Λ l
    let h := graphPeriodShift υ.val l
    let w := α m + β υ n
    let S := graphQuotientLift z
    let H := graphQuotientLift h
    let X := x (υ, z)
    have hl : l = P.marking υ₀ (m, n) := hmark υ υ₀ _
    have hw : P.coord υ ((filtration υ.val).mkQ L₀) = w := funext (P.periods υ m n)
    have hx' : x (υ, z + h) = X + w := graphNormalized_shift P υ z m n
    have hr (v : V) (u : W) (hu : P.coord υ ((filtration υ.val).mkQ v) = u) :
        v - A u ∈ filtration υ.val :=
      (Submodule.Quotient.eq (filtration υ.val)).mp
        ((P.coord υ).injective (hu.trans (hA υ u).symm))
    -- The lift differences lie in the isotropic filtration.
    have hL := hr L₀ w hw
    have hS := hr S X rfl
    have hH := hr H w ((congrArg (P.coord υ) (graphPeriodShift_mkQ υ.val l)).trans hw)
    let R := graphPolarization_riemann υ.val
    have hs := R.isotropic _ hL _ hS
    have hh := R.isotropic _ hL _ hH
    have hhs := R.isotropic _ hH _ hS
    have hsh : q S H = 0 := graphLift_pairing_zero _ _
    have hhs' : q H S = 0 := graphLift_pairing_zero _ _
    have hhh : q H H = 0 := graphLift_pairing_zero _ _
    have hskew : q (A w) S = -q S (A w) :=
      b2a_baseChange_antisymm Q R.alt _ _
    have hskew' : q (A w) H = -q H (A w) :=
      b2a_baseChange_antisymm Q R.alt _ _
    change q (L₀ - A w) (S - A X) = 0 at hs
    change q (L₀ - A w) (H - A w) = 0 at hh
    change q (H - A w) (S - A X) = 0 at hhs
    simp only [map_sub, LinearMap.sub_apply, hAA, hhs', sub_zero] at hs hh hhs
    have hquad :
        2 * q L₀ (graphQuotientLift (z + (2 : ℂ)⁻¹ • h)) + E (υ, z) =
          E (υ, z + h) + 2 * q L₀ (A X) + q L₀ (A w) := by
      change 2 * q L₀ (graphQuotientLift (z + (2 : ℂ)⁻¹ • h)) +
        q S (S - A X) = q (graphQuotientLift (z + h))
          (graphQuotientLift (z + h) - A (x (υ, z + h))) + _ + _
      have hhalf : graphQuotientLift (z + (2 : ℂ)⁻¹ • h) = S + (2 : ℂ)⁻¹ • H := by
        rw [map_add, map_smul]
      have hadd : graphQuotientLift (z + h) = S + H := map_add _ _ _
      have htwo : 2 * q L₀ (S + (2 : ℂ)⁻¹ • H) = 2 * q L₀ S + q L₀ H := by
        rw [map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc]
        norm_num
      rw [hx', hhalf, hadd, htwo]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsh, hhs', hhh]
      linear_combination 2 * hs + hh - hhs + hskew + hskew'
    have hLa : L (α m) = ∑ i, (m i : ℂ) * la i := by
      change (∑ i, (d i * (m i : ℂ)) * (la i / d i)) = _
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hd i]
      <;> ring
    have hLb : L (β υ n) = ∑ i, (n i : ℂ) * L (fun j ↦ P.omega υ j i) := by
      rw [show β υ n = ∑ i, (n i : ℂ) • (fun j ↦ P.omega υ j i) by
        funext j
        simp only [β, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm], map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, smul_eq_mul]
    have hπ : (6 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    have htN : (6 * Real.pi * Complex.I : ℂ) * N n (t υ) =
        (∑ i, (n i : ℂ) * lc i) - L (β υ n) := by
      rw [hLb]
      simp only [N, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        unfold t
        rw [mul_left_comm (6 * Real.pi * Complex.I : ℂ) (n i : ℂ),
          mul_div_cancel₀ _ hπ, mul_sub]
    have hcross : (Q (a m) (c n) : ℂ) = N n (α m) := by
      have hp := P.pairing υ₀ m 0 0 n
      change Q (a m) (c n) = _ at hp
      have he : Q (a m) (c n) = ∑ i, (P.degree i : ℤ) * (m i * n i) :=
        hp.trans (by simp)
      rw [he, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [N, α, d, Int.cast_mul, Int.cast_natCast]
        ring
    have hχ : χ l = Complex.exp ((∑ i, (m i : ℂ) * la i) +
        (∑ i, (n i : ℂ) * lc i) + 3 * Real.pi * Complex.I * N n (α m)) := by
      have hlac : l = a m + c n := by
        rw [hl]
        change P.marking υ₀ (m, n) = P.marking υ₀ (m, 0) + P.marking υ₀ (0, n)
        rw [← map_add]
        congr 1
        simp
      have hχadd : χ l = χ (a m) * χ (c n) * (Circle.exp (Real.pi * (Q (a m) (c n) : ℝ)) : ℂ) ^ 3 := by
        rw [hlac]
        have h := congrArg (fun u : Circle ↦ (u : ℂ) ^ 3)
          (b5_semicharacter Λ (filtration υ₀.val) (graphPolarization_weightOne υ₀.val)
            Q (graphPolarization_riemann υ₀.val) (a m) (c n))
        change (b5_chi Λ Q (a m + c n) : ℂ) ^ 3 =
          (↑(b5_chi Λ Q (a m) * b5_chi Λ Q (c n) *
            Circle.exp (Real.pi * (Q (a m) (c n) : ℝ))) : ℂ) ^ 3 at h
        simpa only [Circle.coe_mul, mul_pow] using h
      have hphase :
          (Circle.exp (Real.pi * (Q (a m) (c n) : ℝ)) : ℂ) ^ 3 =
            Complex.exp (3 * Real.pi * Complex.I * N n (α m)) := by
        rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← hcross]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Nat.cast_ofNat]
        ring
      rw [hχadd, hphase, Complex.exp_add, Complex.exp_add, hχa, hχc]
    have hNadd (u v : W) : N n (u + v) = N n u + N n v := by
      change (∑ i, (n i : ℂ) * (u i + v i)) = N n u + N n v
      simp only [mul_add, Finset.sum_add_distrib, N]
    have hNsub (u v : W) : N n (u - v) = N n u - N n v := by
      change (∑ i, (n i : ℂ) * (u i - v i)) = N n u - N n v
      simp only [mul_sub, Finset.sum_sub_distrib, N]
    have hNb : (∑ i, ∑ j, (n i : ℂ) * P.omega υ i j * (n j : ℂ)) =
        N n (β υ n) := by
      simp only [N, β, Finset.mul_sum, mul_assoc]
    change graphPolarizationFactor υ.val l z ^ 3 * μ (υ, z) =
      μ (υ, z + h) * Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, (n i : ℂ) * P.omega υ i j * (n j : ℂ)) + 2 * N n (X - t υ)))
    rw [hNb]
    unfold graphPolarizationFactor
    rw [mul_pow, ← Complex.exp_nat_mul]
    change χ l * Complex.exp _ * μ (υ, z) = _
    rw [hχ]
    unfold μ
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hLshift : L (x (υ, z + h)) = L X + ((∑ i, (m i : ℂ) * la i) + L (β υ n)) := by
      calc
        _ = L (X + (α m + β υ n)) := congrArg L hx'
        _ = _ := by rw [map_add L X, map_add L (α m), hLa]
    rw [hLshift, hNsub]
    have hlin₁ : q L₀ (A X) = -N n X := by
      change q (b2_incl Λ l) (A X) = _
      rw [hl]
      exact hlA m n X
    have hlin₂ : q L₀ (A w) = -N n w := by
      change q (b2_incl Λ l) (A w) = _
      rw [hl]
      exact hlA m n w
    rw [show (N n w) = N n (α m) + N n (β υ n) from hNadd _ _] at hlin₂
    change _ + (3 : ℂ) * (2 * Real.pi * Complex.I *
      q L₀ (graphQuotientLift (z + (2 : ℂ)⁻¹ • h))) + _ = _
    linear_combination (3 * Real.pi * Complex.I) * (hquad + 2 * hlin₁ + hlin₂) - htN
  · exact ⟨fun υ ↦ (hU ⟨υ⟩).elim, fun p ↦ (hU ⟨p.1⟩).elim,
      fun υ ↦ (hU ⟨υ⟩).elim, fun p ↦ (hU ⟨p.1⟩).elim, fun p ↦ (hU ⟨p.1⟩).elim,
      fun υ ↦ (hU ⟨υ⟩).elim⟩

/-- Transport the section space along the affine coordinate and the cubic factor identity.
Source: `b5_sections`, `IsNormalizedThetaSection` and `graphPolarizationFactor_gauge_aux`. -/
theorem graphNormalizedSectionEquiv_aux {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (υ : U) (t : Fin 8 → ℂ) (μ : Cover → ℂ)
    (he : Function.Bijective (graphThetaCoordinates υ.val))
    (hdμ : Differentiable ℂ μ) (hμ : ∀ z, μ z ≠ 0)
    (hfactor : ∀ (z : Cover) (m n : Fin 8 → ℤ),
      let a := υ.val
      let x := P.coord υ ((filtration a).mkQ (graphQuotientLift z)) - t
      let l := P.marking υ (m, n)
      graphPolarizationFactor a l z ^ 3 * μ z =
        μ (z + graphPeriodShift a l) *
          Complex.exp (-3 * Real.pi * Complex.I *
            ((∑ i, ∑ j, (n i : ℂ) * P.omega υ i j * (n j : ℂ)) +
              2 * ∑ i, (n i : ℂ) * x i))) :
    ∃ (S : Submodule ℂ ((Fin 8 → ℂ) → ℂ))
      (e : S ≃ₗ[ℂ] b5_sections Λ (filtration υ.val) (graphPolarization_weightOne υ.val) Q 3),
      (∀ f, f ∈ S ↔ IsNormalizedThetaSection P.degree (P.omega υ) f) ∧
      ∀ (f : S) z, graphPolarizationGauge υ.val z ^ 3 *
        (e f).val (graphThetaCoordinates υ.val z) =
          μ z * f.val (P.coord υ ((filtration υ.val).mkQ (graphQuotientLift z)) - t) := by
  classical
  let a := υ.val
  let V := b5_V Λ (filtration a)
  let W := Fin 8 → ℂ
  let e : Cover ≃ₗ[ℂ] V := LinearEquiv.ofBijective (graphThetaCoordinates a) he
  let k : V ≃ₗ[ℂ] W := (b2_coord _).symm.trans (P.coord υ)
  let G (z : Cover) := graphPolarizationGauge a z
  let R (z : Cover) := μ z / G z ^ 3
  let X (z : Cover) : W := k (e z) - t
  let A (m : Fin 8 → ℤ) : W := fun i ↦ (P.degree i : ℂ) * (m i : ℂ)
  let B (n : Fin 8 → ℤ) : W := fun i ↦ ∑ j, P.omega υ i j * (n j : ℂ)
  let C (n : Fin 8 → ℤ) (x : W) : ℂ := Complex.exp (-3 * Real.pi * Complex.I *
    ((∑ i, ∑ j, (n i : ℂ) * P.omega υ i j * (n j : ℂ)) +
      2 * ∑ i, (n i : ℂ) * x i))
  let F : (W → ℂ) →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun f w ↦ R (e.symm w) * f (k w - t)
      map_add' := fun f g ↦ funext fun w ↦ mul_add _ _ _
      map_smul' := fun c f ↦ funext fun w ↦ mul_left_comm _ _ _ }
  let T := b5_sections Λ (filtration a) (graphPolarization_weightOne a) Q 3
  have hG (z : Cover) : G z ≠ 0 := Complex.exp_ne_zero _
  have hR (z : Cover) : R z ≠ 0 := div_ne_zero (hμ z) (pow_ne_zero _ (hG z))
  have hX (z : Cover) :
      X z = P.coord υ ((filtration a).mkQ (graphQuotientLift z)) - t := by
    change (P.coord υ) ((b2_coord _).symm (b2_coord _
      ((filtration a).mkQ (graphQuotientLift z)))) - t = _
    rw [LinearEquiv.symm_apply_apply]
  have hFs (f : W → ℂ) (z : Cover) : F f (e z) = R z * f (X z) := by
    change R (e.symm (e z)) * f (X z) = _
    rw [LinearEquiv.symm_apply_apply]
  have hdG : Differentiable ℂ G := by
    let v := (b5_lift Λ (filtration a) (graphPolarization_weightOne a)).comp
      (graphThetaCoordinates a)
    let q := ((Q).baseChange ℂ).compl₁₂ graphQuotientLift (graphQuotientLift - v)
    have hq : Differentiable ℂ (fun z : Cover ↦ q z z) :=
      q.toContinuousBilinearMap.differentiable.clm_apply differentiable_id
    exact (hq.const_mul (Real.pi * Complex.I)).cexp
  have hdR : Differentiable ℂ R := by
    simp only [R, div_eq_mul_inv]
    exact hdμ.mul ((hdG.pow 3).inv (fun z ↦ pow_ne_zero _ (hG z)))
  have hdiff (f : W → ℂ) : Differentiable ℂ (F f) ↔ Differentiable ℂ f := by
    let ec := e.toContinuousLinearEquiv
    let kc := k.toContinuousLinearEquiv
    constructor
    · intro hf
      have hi : Differentiable ℂ (fun x : W ↦ k.symm (x + t)) :=
        kc.symm.toContinuousLinearMap.differentiable.comp (differentiable_id.add_const t)
      have hd : Differentiable ℂ (fun x : W ↦ F f (k.symm (x + t)) /
          R (e.symm (k.symm (x + t)))) := by
        simp only [div_eq_mul_inv]
        exact (hf.comp hi).mul
          ((hdR.comp (ec.symm.toContinuousLinearMap.differentiable.comp hi)).inv (fun x ↦ hR _))
      suffices hEq : (fun x : W ↦ F f (k.symm (x + t)) /
          R (e.symm (k.symm (x + t)))) = f from hEq ▸ hd
      funext x
      change R (e.symm (k.symm (x + t))) * f (k (k.symm (x + t)) - t) /
        R (e.symm (k.symm (x + t))) = f x
      rw [LinearEquiv.apply_symm_apply, add_sub_cancel_right,
        mul_comm (R _), mul_div_cancel_right₀ _ (hR _)]
    · intro hf
      exact (hdR.comp ec.symm.toContinuousLinearMap.differentiable).mul
        (hf.comp (kc.toContinuousLinearMap.differentiable.sub_const t))
  have hshift (z : Cover) (m n : Fin 8 → ℤ) :
      X (z + graphPeriodShift a (P.marking υ (m, n))) = X z + B n + A m := by
    rw [hX, hX]
    have hs := congrArg (fun x : W ↦ x - t) (graphNormalized_shift P υ z m n)
    change _ = (P.coord υ ((filtration a).mkQ (graphQuotientLift z)) + (A m + B n)) - t at hs
    rw [hs]
    abel
  -- Cancel the graph gauge before comparing the two section laws.
  have htransfer (f : W → ℂ) (z : Cover) (m n : Fin 8 → ℤ) :
      let l := P.marking υ (m, n)
      F f (e z + b5_lattice Λ (filtration a) l) =
          b5_factor Λ (filtration a) (graphPolarization_weightOne a) Q l (e z) ^ 3 * F f (e z)
        ↔ f (X z + B n + A m) = C n (X z) * f (X z) := by
    let l := P.marking υ (m, n)
    let z' := z + graphPeriodShift a l
    let b := b5_factor Λ (filtration a) (graphPolarization_weightOne a) Q l (e z)
    have hz' : e z' = e z + b5_lattice Λ (filtration a) l :=
      graphThetaCoordinates_add_shift a l z
    have hg := congrArg (fun q : ℂ ↦ q ^ 3) (graphPolarizationFactor_gauge_aux a l z)
    change (graphPolarizationFactor a l z * G z) ^ 3 = (G z' * b) ^ 3 at hg
    simp only [mul_pow] at hg
    have hf : graphPolarizationFactor a l z ^ 3 * μ z = μ z' * C n (X z) := by
      rw [hX]
      exact hfactor z m n
    have hC : R z' * C n (X z) = b ^ 3 * R z := by
      change (μ z' / G z' ^ 3) * C n (X z) = b ^ 3 * (μ z / G z ^ 3)
      rw [div_mul_eq_mul_div₀, ← hf, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (hG z')) (pow_ne_zero _ (hG z))]
      linear_combination μ z * hg
    change F f (e z + b5_lattice Λ (filtration a) l) = b ^ 3 * F f (e z) ↔ _
    rw [← hz', hFs, hFs, hshift, ← mul_assoc (b ^ 3), ← hC, mul_assoc]
    exact ⟨mul_left_cancel₀ (hR z'), congrArg (R z' * ·)⟩
  have hXsurj : Function.Surjective X := by
    intro x
    refine ⟨e.symm (k.symm (x + t)), ?_⟩
    simp only [X, LinearEquiv.apply_symm_apply, add_sub_cancel_right]
  have hmem (f : W → ℂ) : F f ∈ T ↔ IsNormalizedThetaSection P.degree (P.omega υ) f := by
    change (Differentiable ℂ (F f) ∧ _) ↔ _
    rw [IsNormalizedThetaSection, hdiff]
    apply and_congr_right
    intro _
    constructor
    · intro h
      have hA₀ : A 0 = 0 := by
        funext i
        change (P.degree i : ℂ) * ((0 : ℤ) : ℂ) = 0
        simp
      have hB₀ : B 0 = 0 := by
        funext i
        change (∑ j, P.omega υ i j * ((0 : ℤ) : ℂ)) = 0
        simp
      have hC₀ (x : W) : C 0 x = 1 := by simp [C]
      constructor
      · intro m x
        obtain ⟨z, rfl⟩ := hXsurj x
        have hz := (htransfer f z m 0).mp (h (P.marking υ (m, 0)) (e z))
        change f (X z + B 0 + A m) = C 0 (X z) * f (X z) at hz
        rw [hB₀, hC₀, add_zero, one_mul] at hz
        exact hz
      · intro n x
        obtain ⟨z, rfl⟩ := hXsurj x
        have hz := (htransfer f z 0 n).mp (h (P.marking υ (0, n)) (e z))
        change f (X z + B n + A 0) = C n (X z) * f (X z) at hz
        rw [hA₀, add_zero] at hz
        exact hz
    · rintro ⟨hm, hn⟩ l w
      obtain ⟨⟨m, n⟩, rfl⟩ := (P.marking υ).surjective l
      obtain ⟨z, rfl⟩ := e.surjective w
      exact (htransfer f z m n).mpr ((hm m (X z + B n)).trans (hn n (X z)))
  let S := T.comap F
  let F₀ : S →ₗ[ℂ] T := F.restrict (fun f hf ↦ hf)
  have hF₀ : Function.Bijective F₀ := by
    constructor
    · intro f g h
      apply Subtype.ext
      funext x
      obtain ⟨z, rfl⟩ := hXsurj x
      apply mul_left_cancel₀ (hR z)
      have hw := congrArg (fun u : T ↦ u.val (e z)) h
      change F f.val (e z) = F g.val (e z) at hw
      simpa only [hFs] using hw
    · intro g
      let f (x : W) : ℂ := g.val (k.symm (x + t)) / R (e.symm (k.symm (x + t)))
      have hf : F f = g.val := by
        funext w
        change R (e.symm w) *
          (g.val (k.symm (k w - t + t)) / R (e.symm (k.symm (k w - t + t)))) = _
        rw [sub_add_cancel, LinearEquiv.symm_apply_apply, mul_div_cancel₀ _ (hR _)]
      exact ⟨⟨f, show F f ∈ T from hf ▸ g.property⟩, Subtype.ext hf⟩
  refine ⟨S, LinearEquiv.ofBijective F₀ hF₀, hmem, fun f z ↦ ?_⟩
  change G z ^ 3 * F f.val (e z) = μ z * f.val _
  rw [hFs, hX, ← mul_assoc]
  congr 1
  exact mul_div_cancel₀ _ (pow_ne_zero _ (hG z))

/-- A joint change of coordinates and trivialization from the graph cube to the normalized cube.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §3.1;
`graphPolarizationFactor_gauge_aux` and `RelativeTorusThetaSections.appell_humbert_normalized`. -/
theorem graphCubeNormalizedTransport_aux {U : TopologicalSpace.Opens PeriodBase}
    (P : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration (fun _ ↦ Q) 8 U)
    (hmark : ∀ υ ν : U, ∀ v, P.marking υ v = P.marking ν v) :
    ∃ (coord : U × Cover → (Fin 8 → ℂ)) (multiplier : U × Cover → ℂ)
      (S : U → Submodule ℂ ((Fin 8 → ℂ) → ℂ))
      (transport : ∀ υ : U, S υ ≃ₗ[ℂ]
        b5_sections Λ (filtration υ.val) (graphPolarization_weightOne υ.val) Q 3),
      ContMDiff GraphModel 𝓘(ℂ, Fin 8 → ℂ) ω coord ∧
      ContMDiff GraphModel 𝓘(ℂ) ω multiplier ∧
      (∀ p, multiplier p ≠ 0) ∧
      (∀ υ f, f ∈ S υ ↔ IsNormalizedThetaSection P.degree (P.omega υ) f) ∧
      ∀ (υ : U) (f : S υ) z,
        graphPolarizationGauge υ.val z ^ 3 *
          (transport υ f).val (graphThetaCoordinates υ.val z) =
            multiplier (υ, z) * f.val (coord (υ, z)) := by
  obtain ⟨he, hx⟩ := graphNormalizedCoordinates_aux P hmark
  obtain ⟨t, μ, ht, hdμ, hμ, hfactor⟩ := graphNormalizedCubeFactor_aux P hmark hx
  have hfibre (υ : U) : Differentiable ℂ (fun z : Cover ↦ μ (υ, z)) := by
    have hi : ContMDiff 𝓘(ℂ, Cover) GraphModel ω (fun z : Cover ↦ (υ, z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (contMDiff_iff_contDiff.mp (hdμ.comp hi)).differentiable (by simp)
  choose S transport hS htransport using fun υ : U ↦
    graphNormalizedSectionEquiv_aux P υ (t υ) (fun z ↦ μ (υ, z))
      (he υ) (hfibre υ) (fun z ↦ hμ (υ, z)) (hfactor υ)
  exact ⟨fun p ↦ P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2)) - t p.1,
    μ, S, transport, hx.sub (ht.comp contMDiff_fst), hdμ, hμ, hS, htransport⟩

/-- Distinct residue classes have disjoint Fourier supports.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §3.1. -/
theorem normalizedThetaIndependent_aux {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) :
    LinearIndependent ℂ (fun a z ↦ b2_levelThreeTheta d Ω z a) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a₀
  let A := ∀ i, Fin (3 * d i)
  let K := A × (Fin g → ℤ)
  let r := RelativeTorusThetaSections.thetaResidues (fun i ↦ 3 * d i)
    (fun i ↦ Nat.mul_pos (by decide) (hd i))
  let k₀ : K := (a₀, 0)
  let freq (p : K) : Fin g → ℤ := r p - r k₀
  let x (p : K) (i : Fin g) : ℂ := (p.2 i : ℂ) + ((p.1 i).val : ℂ) / (3 * (d i : ℂ))
  let exponent (p : K) := RelativeTorusThetaProofs.levelThreeThetaExponent (x p)
  let C (p : K) := c p.1 * Complex.exp (exponent p (Ω, 0))
  have hfreq (p : K) : (∀ i, freq p i = 0) ↔ p = k₀ := by
    constructor
    · intro h
      apply r.injective
      funext i
      exact sub_eq_zero.mp (h i)
    · rintro rfl i
      exact sub_self _
  have hs (a : A) : Summable (fun n : Fin g → ℤ ↦ ‖C (a, n)‖) := by
    obtain ⟨ε, hε, hmaj⟩ :=
      RelativeTorusThetaProofs.levelThreeTheta_exponentialMajorant_aux d a Ω 0 hpos
    apply (hmaj.mul_left ‖c a‖).of_nonneg_of_le
    · exact fun n ↦ norm_nonneg _
    · intro n
      change ‖C (a, n)‖ ≤ ‖c a‖ *
        (‖Complex.exp (exponent (a, n) (Ω, 0))‖ * Real.exp (ε * ‖exponent (a, n)‖))
      rw [show ‖C (a, n)‖ = ‖c a‖ * ‖Complex.exp (exponent (a, n) (Ω, 0))‖ from
        norm_mul _ _]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr
          (mul_nonneg hε.le (norm_nonneg _)))) (norm_nonneg _)
  have hsum : Summable (fun p : K ↦ ‖C p‖) :=
    (summable_prod_of_nonneg (fun p : K ↦ norm_nonneg (C p))).mpr
      ⟨hs, (hasSum_fintype _).summable⟩
  let z (t : Fin g → ℝ) (i : Fin g) : ℂ := (d i : ℂ) * (t i : ℂ)
  let e (q : Fin g → ℤ) (t : Fin g → ℝ) : ℂ :=
    ∏ j, Complex.exp (((2 * Real.pi * q j * t j : ℝ) : ℂ) * Complex.I)
  have hfrequency (p : K) (j : Fin g) :
      3 * x p j * (d j : ℂ) = (r p j : ℂ) := by
    change 3 * ((p.2 j : ℂ) + ((p.1 j).val : ℂ) / (3 * (d j : ℂ))) * (d j : ℂ) =
      ((((p.1 j).val : ℤ) + ((3 * d j : ℕ) : ℤ) * p.2 j : ℤ) : ℂ)
    have hdj : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne'
    push_cast
    field_simp [hdj]
    <;> ring
  have hterm (t : Fin g → ℝ) (p : K) :
      C p * e (freq p) t =
        e (-r k₀) t * (c p.1 * Complex.exp (exponent p (Ω, z t))) := by
    have hexp (q : Fin g → ℤ) : e q t =
        Complex.exp (2 * Real.pi * Complex.I * ∑ j, (q j : ℂ) * (t j : ℂ)) := by
      unfold e
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hexp, hexp]
    unfold C
    rw [mul_assoc, ← Complex.exp_add, mul_left_comm (Complex.exp _) (c p.1), ← Complex.exp_add]
    apply congrArg (fun q : ℂ ↦ c p.1 * Complex.exp q)
    simp only [exponent, RelativeTorusThetaProofs.levelThreeThetaExponent_apply,
      freq, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_neg, sub_mul,
      Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hlin : 3 * (∑ j, x p j * z t j) = ∑ j, (r p j : ℂ) * (t j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show x p j * z t j = (x p j * (d j : ℂ)) * (t j : ℂ) from
          (mul_assoc _ _ _).symm, ← mul_assoc, ← mul_assoc, hfrequency]
    linear_combination (-2 * Real.pi * Complex.I) * hlin
  have hz (t : Fin g → ℝ) : (∑' p : K, C p * e (freq p) t) = 0 := by
    have he (p : K) : ‖e (freq p) t‖ = 1 := by
      simp only [e, norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one]
    have habs : Summable (fun p : K ↦ ‖C p * e (freq p) t‖) := by
      simpa only [norm_mul, he, mul_one] using hsum
    rw [habs.of_norm.tsum_prod, tsum_fintype]
    simp only [hterm, tsum_mul_left, ← Finset.mul_sum]
    have hc' := congrFun hc (z t)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc'
    simp only [b2_levelThreeTheta] at hc'
    simp only [exponent, RelativeTorusThetaProofs.levelThreeThetaExponent_apply, x]
    rw [hc', mul_zero]
  have hzero := HodgeLean.Adapters.fourier_const_eq_zero freq k₀ hfreq C hsum.of_norm hz
  exact (mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _)

/-- The residue series form a basis of the normalized section module.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §3.1;
`RelativeTorusThetaSections.normalized_theta_fourier_span`. -/
private theorem normalizedThetaBasis {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (hsymm : ∀ i j, Ω i j = Ω j i)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (S : Submodule ℂ ((Fin g → ℂ) → ℂ))
    (hS : ∀ f, f ∈ S ↔ IsNormalizedThetaSection d Ω f) :
    ∃ b : Basis (∀ i, Fin (3 * d i)) ℂ S,
      ∀ z a, (b a).val z = b2_levelThreeTheta d Ω z a := by
  let v (a : ∀ i, Fin (3 * d i)) : S := ⟨fun z ↦ b2_levelThreeTheta d Ω z a, by
    apply (hS _).mpr
    refine ⟨fun z ↦ ?_, fun m z ↦ levelThreeTheta_integerPeriod d Ω z a m,
      fun n z ↦ levelThreeTheta_complexPeriod d Ω hsymm z a n⟩
    exact ((RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux d a Ω z hpos).comp
      ((analyticAt_const (v := fun i j : Fin g ↦ Ω i j)).prod analyticAt_id)).differentiableAt⟩
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp S.subtype (normalizedThetaIndependent_aux d hd Ω hpos)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro f _
    obtain ⟨c, hc⟩ := RelativeTorusThetaSections.normalized_theta_fourier_span
      d hd Ω hsymm hpos f.val ((hS f.val).mp f.property)
    have heq : f = ∑ a, c a • v a := by
      apply Subtype.ext
      funext z
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v] using hc z
    rw [heq]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨Basis.mk hli hspan, fun z a ↦
    congrArg (fun s : S ↦ s.val z) (Basis.mk_apply hli hspan a)⟩

end BoundaryPeriodPolarizationProofs

theorem graphCubeLocalFrame_exists_aux (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)),
      ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
        𝓘(ℂ, Fin (n + 1) → ℂ) ω sections ∧
      ∀ υ : U, ∃ b : Basis (Fin (n + 1)) ℂ
        (b5_sections Λ (filtration υ.val) (graphPolarization_weightOne υ.val) Q 3),
        ∀ z i, sections (υ, z) i =
          graphPolarizationGauge υ.val z ^ 3 *
            (b i).val (graphThetaCoordinates υ.val z) := by
  have hT : b2_IsPolarizedTorusFamily PeriodModel latticeSystem filtration (fun _ ↦ Q) :=
    ⟨holomorphicFiltration, fun _ _ _ _ _ ↦ rfl, graphPolarization_weightOne,
      graphPolarization_riemann⟩
  have hrank (υ : PeriodBase) : Module.finrank ℤ (latticeSystem.fiber υ) = 2 * 8 := by
    change Module.finrank ℤ Λ = 2 * 8
    simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨U, hτ, P, hU, hflat⟩ :=
    RelativeTorusThetaProofs.local_flat_normalized_periods
      latticeSystem filtration (fun _ ↦ Q) hT 8 hrank τ
  have hmark (υ ν : U) (v : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
      P.marking υ v = P.marking ν v :=
    (b2a_const_transport Λ (b2_LatticeLocalSystem.classIn (U : Set PeriodBase) hU υ ν)
      (P.marking υ v)).symm.trans (hflat υ ν v)
  obtain ⟨coord, multiplier, S, transport, hcoord, hmultiplier, _, hS, htransport⟩ :=
    BoundaryPeriodPolarizationProofs.graphCubeNormalizedTransport_aux P hmark
  obtain ⟨n, idx, θ, hθ, hhol⟩ := b2_levelThreeTheta_holomorphic P
  let sections : U × Cover → (Fin (n + 1) → ℂ) :=
    fun p i ↦ multiplier p * θ (p.1, coord p) i
  have hchange : ContMDiff GraphModel
      (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Fin 8 → ℂ)) ω
      (fun p : U × Cover ↦ (p.1, coord p)) :=
    contMDiff_fst.prodMk hcoord
  have hθcomp := hhol.comp hchange
  refine ⟨U, hτ, n, sections, contMDiff_pi_module_iff.mpr ?_, ?_⟩
  · intro i
    exact hmultiplier.mul ((contMDiff_pi_module_iff.mp hθcomp) i)
  · intro υ
    obtain ⟨basis, hbasis⟩ := BoundaryPeriodPolarizationProofs.normalizedThetaBasis
      P.degree P.degree_pos (P.omega υ) (P.symmetric υ) (P.positive υ) (S υ) (hS υ)
    refine ⟨(basis.reindex idx.symm).map (transport υ), fun z i ↦ ?_⟩
    change multiplier (υ, z) * θ (υ, coord (υ, z)) i = _
    rw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm, htransport, hbasis, hθ]

theorem graphCubeFibreEmbedding_aux (τ : PeriodBase) (n : ℕ)
    (b : Basis (Fin (n + 1)) ℂ
      (b5_sections Λ (filtration τ) (graphPolarization_weightOne τ) Q 3)) :
    ∃ j : (boundary_g34_universalFamily.univ τ).X.left ⟶
        ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ),
      IsClosedImmersion j ∧
      j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
        (boundary_g34_universalFamily.univ τ).X.hom ∧
      ∀ z : Cover,
        let values : Fin (n + 1) → ℂ := fun i ↦
          graphPolarizationGauge τ z ^ 3 * (b i).val (graphThetaCoordinates τ z)
        ∃ hn : values ≠ 0,
          (theta τ (QuotientAddGroup.mk ((filtration τ).mkQ (graphQuotientLift z)))).left ≫ j =
            ComplexProjectiveSpace.vectorToProjectiveSpace values hn := by
  let thetaFor (fibres : PeriodBase → wtr_Variety 4)
      (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
      b2_fiberTorus (B := PeriodBase) latticeSystem filtration τ ≃ₜ ComplexPoint (fibres τ).X := by
    rw [h]
    exact b5_thetaEquiv Λ (filtration τ) (graphPolarization_weightOne τ) Q
      (graphPolarization_riemann τ)
  suffices h : ∀ (fibres : PeriodBase → wtr_Variety 4)
      (hfibre : fibres = weil_period_fibre 3 1 (by norm_num)),
      ∃ j : (fibres τ).X.left ⟶ ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ),
        IsClosedImmersion j ∧
        j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) = (fibres τ).X.hom ∧
        ∀ z : Cover,
          let values : Fin (n + 1) → ℂ := fun i ↦
            graphPolarizationGauge τ z ^ 3 * (b i).val (graphThetaCoordinates τ z)
          ∃ hn : values ≠ 0,
            (thetaFor fibres hfibre
              (QuotientAddGroup.mk ((filtration τ).mkQ (graphQuotientLift z)))).left ≫ j =
                ComplexProjectiveSpace.vectorToProjectiveSpace values hn by
    exact h boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres
  intro fibres hfibre
  cases hfibre
  let F := filtration τ
  let W := graphPolarization_weightOne τ
  let R := graphPolarization_riemann τ
  let G := b5_grade Λ F W Q
  let I := Fin (n + 1)
  let H := MvPolynomial.homogeneousSubmodule I ℂ
  let v := b54_basisGenerator Λ F W Q b
  have hv (i : I) : v i ∈ G 1 := ⟨b i, rfl⟩
  have hvSurj : Function.Surjective (MvPolynomial.aeval (R := ℂ) v) :=
    (AlgHom.range_eq_top _).mp ((Algebra.adjoin_range_eq_range_aeval ℂ v).symm.trans
      (b54_basis_generates Λ F W Q b (b5_S_generated_one Λ F W Q R)))
  let f := b54_gradedAeval G v hv
  let hrel := b54_irrelevant_le_map_of_surjective f hvSurj
  let φ := Proj.map f hrel
  haveI : IsClosedImmersion φ := b54_polynomial_proj_immersion G v hv hvSurj
  let e := s2_polynomialProjectiveSpaceIso ℂ I
  haveI : IsIso e.hom := e.isIso_hom
  have hj : IsClosedImmersion (φ ≫ e.hom) := IsClosedImmersion.comp φ e.hom
  change ∃ j : (b5_model Λ F W Q).left ⟶ ProjectiveSpace I (Spec ↧ℂ), _
  refine ⟨φ ≫ e.hom, hj, ?_, ?_⟩
  · let c : H 0 →+* G 0 :=
      (algebraMap ℂ (G 0)).comp (ProjectiveSpace.degreeZeroEquiv I ℂ).toRingHom
    have hc (a : H 0) : (c a : b5_S Λ F W Q) = f (a : MvPolynomial I ℂ) := by
      have ha : MvPolynomial.C (ProjectiveSpace.degreeZeroEquiv I ℂ a) =
          (a : MvPolynomial I ℂ) :=
        congrArg Subtype.val ((ProjectiveSpace.degreeZeroEquiv I ℂ).symm_apply_apply a)
      conv_rhs => rw [← ha]
      exact (MvPolynomial.aeval_C _ _).symm
    change (φ ≫ e.hom) ≫ ProjectiveSpace.toBase I (Spec ↧ℂ) =
      (b5_model Λ F W Q).hom
    rw [Category.assoc, s2_polynomialProjectiveSpaceIso_toBase, ← Category.assoc,
      s2_projMap_toSpecZero H G f hrel c hc, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change c ((ProjectiveSpace.degreeZeroEquiv I ℂ).symm a) = algebraMap ℂ (G 0) a
    exact congrArg (algebraMap ℂ (G 0)) ((ProjectiveSpace.degreeZeroEquiv I ℂ).apply_symm_apply a)
  · intro z
    let x := graphThetaCoordinates τ z
    let u := b54_sectionCoordinates Λ F W Q b x
    have hu : u ≠ 0 :=
      b54_sectionCoordinates_ne_zero Λ F W Q b x (b5_Lcube_basepointFree Λ F W Q R x)
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hz
      exact hu (funext hz)
    let a := graphPolarizationGauge τ z ^ 3
    have ha : a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hscaled : a • u ≠ 0 := smul_ne_zero ha hu
    refine ⟨hscaled, ?_⟩
    change (b5_theta Λ F W Q R
      (QuotientAddGroup.mk (F.mkQ (graphQuotientLift z)))).left ≫ (φ ≫ e.hom) =
        ComplexProjectiveSpace.vectorToProjectiveSpace (a • u) hscaled
    refine Eq.trans ?_ (ComplexProjectiveSpace.vectorToProjectiveSpace_smul u hu a ha).symm
    have htheta := congrArg (fun p : ComplexPoint (b5_model Λ F W Q) ↦ p.left)
      (b5_theta_descent Λ F W Q R (F.mkQ (graphQuotientLift z)))
    rw [htheta]
    let g := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    have hEval : (b5_evalGlobal Λ F W Q x).comp f.toRingHom =
        g.comp (MvPolynomial.eval u) := by
      apply RingHom.ext
      intro p
      exact congrArg g (b54_eval_basis_polynomial Λ F W Q b p x)
    have hiEval : IsUnit (MvPolynomial.eval u (MvPolynomial.X i)) := by
      rw [MvPolynomial.eval_X]
      exact isUnit_iff_ne_zero.mpr hi
    have hPol : (HomogeneousIdeal.irrelevant H).toIdeal.map
        (g.comp (MvPolynomial.eval u)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem H zero_lt_one
          (MvPolynomial.isHomogeneous_X ℂ i))) (hiEval.map g)
    have hPol' : (HomogeneousIdeal.irrelevant H).toIdeal.map
        ((b5_evalGlobal Λ F W Q x).comp f.toRingHom) = ⊤ := hEval.symm ▸ hPol
    have hNatural := b54_fromOfGlobalSections_graded_natural f hrel
      (b5_evalGlobal Λ F W Q x) (b5_evaluation_irrelevant Λ F W Q R x) hPol'
    have hChart := b54_fromOfGlobalSections_eq_awayEvaluation (G := H) (MvPolynomial.eval u)
      (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one hiEval hPol
    change (Proj.fromOfGlobalSections G (b5_evalGlobal Λ F W Q x)
      (b5_evaluation_irrelevant Λ F W Q R x)) ≫ (φ ≫ e.hom) = _
    rw [← Category.assoc, hNatural]
    have hPoint (s t : MvPolynomial I ℂ →+* Γ(Spec ↧ℂ, ⊤)) (h : s = t)
        (hs : (HomogeneousIdeal.irrelevant H).toIdeal.map s = ⊤)
        (ht : (HomogeneousIdeal.irrelevant H).toIdeal.map t = ⊤) :
        Proj.fromOfGlobalSections H s hs = Proj.fromOfGlobalSections H t ht := by
      subst t
      rfl
    rw [hPoint _ _ hEval hPol' hPol, hChart]
    simpa only [Category.assoc] using
      BoundaryPeriodPolarizationProofs.complexPolynomialAwayPoint u i hi

theorem graphCubeChart_exists_aux (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (sections : U × Cover → (Fin (n + 1) → ℂ)), IsGraphCubeChart U n sections := by
  obtain ⟨U, hτ, n, sections, hhol, hbasis⟩ := graphCubeLocalFrame_exists_aux τ
  refine ⟨U, hτ, n, sections, hhol, ?_, ?_⟩
  · intro υ l z
    obtain ⟨b, heval⟩ := hbasis υ
    funext i
    have hsection : Differentiable ℂ (b i).val ∧ ∀ l z,
        (b i).val (z + b5_lattice Λ (filtration υ.val) l) =
          b5_factor Λ (filtration υ.val) (graphPolarization_weightOne υ.val) Q l z ^ 3 *
            (b i).val z :=
      (b i).property
    rw [Pi.smul_apply, smul_eq_mul, heval (z + graphPeriodShift υ.val l) i, heval z i,
      BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift, hsection.2]
    rw [← mul_assoc, ← mul_pow, ← graphPolarizationFactor_gauge_aux, mul_pow, mul_assoc]
  · intro υ
    obtain ⟨b, heval⟩ := hbasis υ
    obtain ⟨j, hj, hbase, hpoint⟩ := graphCubeFibreEmbedding_aux υ.val n b
    refine ⟨j, hj, hbase, ?_⟩
    intro z
    simpa only [← funext (heval z)] using hpoint z

#print axioms BoundaryPeriodPolarizationProofs.graphNormalizedCoordinates_aux
#print axioms BoundaryPeriodPolarizationProofs.graphNormalizedCubeFactor_aux
#print axioms BoundaryPeriodPolarizationProofs.graphNormalizedSectionEquiv_aux
#print axioms BoundaryPeriodPolarizationProofs.graphCubeNormalizedTransport_aux
#print axioms graphCubeLocalFrame_exists_aux
#print axioms BoundaryPeriodPolarizationProofs.normalizedThetaIndependent_aux
#print axioms graphPolarizationFactor_contMDiff_aux
#print axioms graphPolarizationFactor_gauge_aux
#print axioms graphCubeFibreEmbedding_aux
#print axioms graphCubeChart_exists_aux

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
