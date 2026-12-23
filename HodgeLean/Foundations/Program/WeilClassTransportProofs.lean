module
-- shake: keep-all
public import HodgeLean.Foundations.Program.WeilClassTransportDefs
public import HodgeLean.Blocks.Weil.RationalKernel
import HodgeLean.Foundations.AbelianVariety.QuadraticWeilLinearHelpers


@[expose] public section

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Program

open HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport
open CategoryTheory

private theorem castMarking_apply {X : Over (Spec ↧ℂ)} {i j : ℕ} (h : i = j)
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : HQ X j ≃ₗ[ℚ] M) (x : HQ X i) :
    (Eq.mpr (congrArg (fun k ↦ HQ X k ≃ₗ[ℚ] M) h) f) x =
      f (HQ.castEquiv X h x) := by
  subst j
  rfl

private def wedgeDegreeEquiv (U : Type*) [AddCommGroup U] [Module ℚ U]
    {i j : ℕ} (h : i = j) : (⋀[ℚ]^i U) ≃ₗ[ℚ] (⋀[ℚ]^j U) := by
  subst j
  exact LinearEquiv.refl ℚ _

private theorem castCup_cancel (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {i j : ℕ} (h : i = j) (x : ⋀[ℚ]^i (HQ X 1)) :
    ((torusCohomology_cupProductOf X).cupWedgeEquiv j).symm
      (HQ.castEquiv X h ((cupProductOf X).cupWedgeMap i x)) =
      wedgeDegreeEquiv (HQ X 1) h x := by
  subst j
  exact ((torusCohomology_cupProductOf X).cupWedgeEquiv i).symm_apply_apply x

private theorem exteriorMap_cast {U W : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup W] [Module ℚ W] {i j : ℕ} (h : i = j)
    (f : U →ₗ[ℚ] W) (x : ⋀[ℚ]^i U) :
    exteriorPower.map j f (wedgeDegreeEquiv U h x) =
      wedgeDegreeEquiv W h (exteriorPower.map i f x) := by
  subst j
  rfl

set_option maxHeartbeats 400000 in
theorem wtr_weilClass_map_transport_of_commutes_aux
    {B : Type*} [TopologicalSpace B] {n : ℕ} (P : B → wtr_Variety n)
    (hP : ∀ b, wtr_PolarizedWeil n (P b)) (V L : d1_LocalSystem B)
    (compare : ∀ b, V.fiber b ≃ₗ[ℚ] HQ (P b).X 1)
    (e : ∀ b, (⋀[ℚ]^(2 * n) (V.fiber b)) ≃ₗ[ℚ] L.fiber b)
    {b c : B} (γ : Path.Homotopic.Quotient b c)
    (he : (e b).trans (L.transport γ) =
      (exteriorPowerEquiv (V.transport γ) (2 * n)).trans (e c))
    (hJ : ∀ x : V.fiber b,
      V.transport γ ((compare b).symm ((P b).W.J (compare b x))) =
        (compare c).symm ((P c).W.J (compare c (V.transport γ x)))) :
    let mark := weilCupWedgeMarking P hP V L compare e
    (weilClassOf (finiteBetti_abelian (P b).X) (spec_bettiDeRhamIso_abelian (P b).X)
      (hodgeDecomposition_of_abelian (P b).X) (torusCohomology_cupProductOf (P b).X)
      (P b).W (hP b).isWeilType).map ((mark b).trans (L.transport γ)).toLinearMap =
    (weilClassOf (finiteBetti_abelian (P c).X) (spec_bettiDeRhamIso_abelian (P c).X)
      (hodgeDecomposition_of_abelian (P c).X) (torusCohomology_cupProductOf (P c).X)
      (P c).W (hP c).isWeilType).map (mark c).toLinearMap := by
  dsimp only
  let f := (compare b).symm.trans ((V.transport γ).trans (compare c))
  have hf : ∀ x, f ((P b).W.J x) = (P c).W.J (f x) := by
    intro x
    have hx := congrArg (compare c) (hJ ((compare b).symm x))
    simpa only [f, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hx
  have hmarked (a : B) :
      (weilClassOf (finiteBetti_abelian (P a).X) (spec_bettiDeRhamIso_abelian (P a).X)
        (hodgeDecomposition_of_abelian (P a).X) (torusCohomology_cupProductOf (P a).X)
        (P a).W (hP a).isWeilType).map (weilCupWedgeMarking P hP V L compare e a).toLinearMap =
      (LinearMap.ker (HodgeBlocks.WeilAction.derivationKernelOperatorQ (P a).W n)).map
        ((e a).toLinearMap ∘ₗ
          exteriorPower.map (2 * n) (compare a).symm.toLinearMap ∘ₗ
          (wedgeDegreeEquiv (HQ (P a).X 1) (two_mul n).symm).toLinearMap) := by
    letI := (torusCohomology_cupProductOf (P a).X).finite
    have hd : f1_weilDegree (P a) = n := (weil_member_hodge_dimensions (P a) (hP a)).2.1
    have hcast := congrArg (fun k : ℕ ↦ 2 * k) hd
    have hm :
        (weilCupWedgeMarking P hP V L compare e a).toLinearMap =
          ((e a).toLinearMap ∘ₗ exteriorPower.map (2 * n) (compare a).symm.toLinearMap ∘ₗ
            ((torusCohomology_cupProductOf (P a).X).cupWedgeEquiv (2 * n)).symm.toLinearMap) ∘ₗ
            (HQ.castEquiv (P a).X hcast).toLinearMap := by
      apply LinearMap.ext
      intro x
      exact castMarking_apply hcast
        (((torusCohomology_cupProductOf (P a).X).cupWedgeEquiv (2 * n)).symm.trans
          ((exteriorPowerEquiv (compare a).symm (2 * n)).trans (e a))) x
    rw [hm, Submodule.map_comp]
    unfold weilClassOf
    rw [(P a).W.weilClasses_eq_ker_derivationKernelOperatorQ _ (hP a).isWeilType
      (by norm_num : (0 : ℚ) < 3),
      qwt_reindex_kernel_image (P a).X (P a).W hd hcast, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, castCup_cancel]
  have htrans :
      ((weilCupWedgeMarking P hP V L compare e b).trans (L.transport γ)).toLinearMap =
        (L.transport γ).toLinearMap ∘ₗ (weilCupWedgeMarking P hP V L compare e b).toLinearMap :=
    rfl
  rw [htrans, Submodule.map_comp, hmarked b, hmarked c]
  letI := (torusCohomology_cupProductOf (P b).X).finite
  letI := (torusCohomology_cupProductOf (P c).X).finite
  have hk := qwt_kernel_transport (P b).W (P c).W f.toLinearMap f.bijective hf n
  rw [← hk, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  let xb := wedgeDegreeEquiv (HQ (P b).X 1) (two_mul n).symm x
  have hx := DFunLike.congr_fun he (exteriorPower.map (2 * n) (compare b).symm.toLinearMap xb)
  simp only [LinearEquiv.trans_apply] at hx
  change L.transport γ (e b (exteriorPower.map (2 * n) (compare b).symm.toLinearMap xb)) = _
  rw [hx, ← exteriorMap_cast]
  apply congrArg (e c)
  change exteriorPower.map (2 * n) (V.transport γ).toLinearMap
    (exteriorPower.map (2 * n) (compare b).symm.toLinearMap xb) =
      exteriorPower.map (2 * n) (compare c).symm.toLinearMap
        (exteriorPower.map (2 * n) f.toLinearMap xb)
  have hcomp : (V.transport γ).toLinearMap ∘ₗ (compare b).symm.toLinearMap =
      (compare c).symm.toLinearMap ∘ₗ f.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun
    ((exteriorPower.map_comp _ _).symm.trans
      ((congrArg (exteriorPower.map (2 * n)) hcomp).trans (exteriorPower.map_comp _ _))) xb

set_option maxHeartbeats 400000 in
theorem weil_period_character_compare_action_aux
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Domain (m + 1) → wtr_Variety (m + 1))
    (hmodel : P = weil_period_fibre m q hq) (b : wtr_Domain (m + 1))
    (compare : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) ≃ₗ[ℚ] HQ (P b).X 1)
    (heval : ∀ x l, b63g4_periodEval (P b).X
      (weilPeriodIntegralMarking m q hq P hmodel b l) (compare x) = x l)
    (x : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))) :
    compare.symm ((P b).W.J (compare x)) =
      b60b_dualPrecomp weil_period_omega.toAddMonoidHom x := by
  subst P
  let X := (weil_period_fibre m q hq b).X
  let marking := weilPeriodIntegralMarking m q hq (weil_period_fibre m q hq) rfl b
  let canonical := weil_period_cohomologyEquiv m q hq b
  have hcompare : compare = canonical := by
    apply LinearEquiv.ext
    intro y
    apply (b60b_periodLinearEquiv X).injective
    apply LinearMap.ext
    intro l
    have hy := heval y (marking.symm l)
    change b60b_periodLinearEquiv X (compare y) (marking (marking.symm l)) =
      y (marking.symm l) at hy
    rw [marking.apply_symm_apply] at hy
    have hcanonical : b60b_periodLinearEquiv X (canonical y) l = y (marking.symm l) := by
      have h := (b60b_periodLinearEquiv X).apply_symm_apply
        (@weil_marked_markedDualEquiv (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))
          _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m)
          (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) b))
          (weil_period_fibre._proof_3 m q hq b) (weil_period_E (weil_period_diag m q))
          (weil_period_fibre._proof_4 m q hq b) weil_period_omega.toAddMonoidHom
          (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q b) y)
      exact LinearMap.congr_fun h l
    exact hy.trans hcanonical.symm
  rw [hcompare]
  apply canonical.injective
  calc
    canonical (canonical.symm ((weil_period_fibre m q hq b).W.J (canonical x))) =
        (weil_period_fibre m q hq b).W.J (canonical x) := canonical.apply_symm_apply _
    _ = canonical (b60b_dualPrecomp weil_period_omega.toAddMonoidHom x) :=
      (@weil_marked_cohomologyEquiv_action (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))
          _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m)
          (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) b))
          (weil_period_fibre._proof_3 m q hq b) (weil_period_E (weil_period_diag m q))
          (weil_period_fibre._proof_4 m q hq b) weil_period_omega.toAddMonoidHom
          (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q b) x).symm

#print axioms wtr_weilClass_map_transport_of_commutes_aux
#print axioms weil_period_character_compare_action_aux

end HodgeLean.Foundations.Program
