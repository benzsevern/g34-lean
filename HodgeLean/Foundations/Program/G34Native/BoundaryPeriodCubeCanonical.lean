module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlap
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
import HodgeLean.Foundations.Program.ProjectiveLinearTwist
import HodgeLean.Foundations.Program.SchoenPolynomialProjectivePermutations
import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The algebraic hyperplane line on a shared marked fibre under cubic theta frame change. -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HodgeLean.Foundations.AbelianQuotient HodgeLean.Foundations.Program HodgeLean.Papers Module

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "P[" n "]" => ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ)
local notation "base[" n "]" => ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem polynomialProjectiveSpaceIso_eq_comparison (n : ℕ) :
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
      (ProjSpace.projectiveSpaceIso ℂ n).inv := by
  change _ = ProjSpace.projectiveSpaceComparison ℂ n
  apply pullback.hom_ext
  · change _ ≫ base[n] = _ ≫ base[n]
    rw [s2_polynomialProjectiveSpaceIso_toBase, ProjSpace.projectiveSpaceComparison_toBase]
    unfold ProjSpace.π
    congr 1
  · letI := ProjSpace.integerCoefficientAlgebra ℂ
    have h : s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)) =
        ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n := by
      have hr : (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1))).toRingHom =
          (ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
              MvPolynomial.X (MvPolynomial.C c) =
            MvPolynomial.map (algebraMap (ULift.{0} ℤ) ℂ) (MvPolynomial.C c)
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
          exact (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ) c.down).symm
        · intro i
          change s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)) (MvPolynomial.X i) =
            ProjSpace.mvMapGraded (ULift.{0} ℤ) ℂ n (MvPolynomial.X i)
          rw [s2_polynomialIntegralCoordinates_X, ProjSpace.mvMapGraded_X]
      exact GradedRingHom.ext fun f ↦ congrArg (fun g ↦ g f) hr
    have hMap :
        Proj.map (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)))
          (s2_polynomialIntegralCoordinates_irrelevant ℂ (Fin (n + 1))) =
            ProjSpace.map (ULift.{0} ℤ) ℂ n := by
      rw [ProjSpace.map_eq]
      congr 1
    exact (s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (n + 1))).trans
      (hMap.trans (ProjSpace.projectiveSpaceComparison_snd ℂ n).symm)

private theorem vectorToProjectiveSpace_congr {n : ℕ}
    {u v : Fin (n + 1) → ℂ} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0) :
    vectorToProjectiveSpace u hu = vectorToProjectiveSpace v hv := by
  subst v
  rfl

private theorem linearProjectiveIso_on_points {n k : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)) :
    ∃ e : P[n] ≅ P[k], e.hom ≫ base[k] = base[n] ∧
      (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        vectorToProjectiveSpace v hv ≫ e.hom =
          vectorToProjectiveSpace (T v) (T.map_ne_zero_iff.mpr hv)) ∧
      Nonempty (((Scheme.Modules.pullback ((ProjSpace.projectiveSpaceIso ℂ n).inv ≫
        e.hom ≫ (ProjSpace.projectiveSpaceIso ℂ k).hom)).obj
          (ProjSpace.twistingSheaf ℂ k)) ≅ ProjSpace.twistingSheaf ℂ n) := by
  have hd : n + 1 = k + 1 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using T.finrank_eq
  have hn : n = k := Nat.succ.inj hd
  subst k
  refine ⟨s2e_linearProjectiveSpaceIso T, s2e_linearProjectiveSpaceIso_toBase T, ?_, ?_⟩
  · intro v hv
    let X := Over.mk (base[n])
    let f : X ⟶ X := (s2e_linearProjectiveOverIso T).hom
    have hPoint : Point.map f (vectorToComplexPoint v hv) =
        vectorToComplexPoint (T v) (T.map_ne_zero_iff.mpr hv) :=
      ComplexPoint.underlying_injective_of_locallyOfFiniteType
        (show (Point.map f (vectorToComplexPoint v hv)).underlying = _ from
          s2e_linearProjectiveOverIso_point T v hv)
    exact congrArg (fun x : ComplexPoint X ↦ x.left) hPoint
  · have hInv : (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).inv =
        (ProjSpace.projectiveSpaceIso ℂ n).hom := by
      have he : s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1)) =
          (ProjSpace.projectiveSpaceIso ℂ n).symm :=
        Iso.ext (polynomialProjectiveSpaceIso_eq_comparison n)
      exact congrArg Iso.inv he
    have h : (ProjSpace.projectiveSpaceIso ℂ n).inv ≫
        (s2e_linearProjectiveSpaceIso T).hom ≫ (ProjSpace.projectiveSpaceIso ℂ n).hom =
          (s2e_linearProjIso T).hom := by
      rw [← polynomialProjectiveSpaceIso_eq_comparison n, ← hInv]
      simp only [s2e_linearProjectiveSpaceIso, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    exact ProjectiveLinearTwist.pullback_twistingSheaf_iso T

private theorem graphFibrePoint_from_cover (p : PeriodBase)
    (x : ComplexPoint (boundary_g34_universalFamily.univ p).X) :
    ∃ z : Cover, theta p (QuotientAddGroup.mk ((filtration p).mkQ (graphQuotientLift z))) = x := by
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective ((theta p).symm x)
  obtain ⟨v, hv⟩ := (filtration p).mkQ_surjective w
  let z := graphQuotientCoordinates p v
  have hz : (filtration p).mkQ v = (filtration p).mkQ (graphQuotientLift z) :=
    (Submodule.Quotient.eq (filtration p)).mpr (graphQuotientCoordinates_remainder_mem p v)
  exact ⟨z, by rw [← hz, hv, hw, Homeomorph.apply_symm_apply]⟩

private theorem graphCubeFrame_immersion_comp {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain)
    (e : P[A.n] ≅ P[B.n]) (heBase : e.hom ≫ base[B.n] = base[A.n])
    (hMorphism : ∀ (v : Fin (A.n + 1) → ℂ) (hv : v ≠ 0),
      ∃ hw : (graphCubeOverlapMatrix A B ha hb).mulVec v ≠ 0,
        vectorToProjectiveSpace v hv ≫ e.hom =
          vectorToProjectiveSpace ((graphCubeOverlapMatrix A B ha hb).mulVec v) hw) :
    (A.chart.2.2 ⟨p, ha⟩).choose ≫ e.hom = (B.chart.2.2 ⟨p, hb⟩).choose := by
  let certA := (A.chart.2.2 ⟨p, ha⟩).choose_spec
  let certB := (B.chart.2.2 ⟨p, hb⟩).choose_spec
  let jA := (A.chart.2.2 ⟨p, ha⟩).choose
  let jB := (B.chart.2.2 ⟨p, hb⟩).choose
  let X := (boundary_g34_universalFamily.univ p).X
  let Y := Over.mk (base[B.n])
  haveI : IsProjective Y.hom := ⟨⟨⟨B.n, 𝟙 _, Category.id_comp _⟩⟩⟩
  let j₁ : X ⟶ Y := Over.homMk (jA ≫ e.hom)
    ((Category.assoc _ _ _).trans ((congrArg (jA ≫ ·) heBase).trans certA.2.1))
  let j₂ : X ⟶ Y := Over.homMk jB certB.2.1
  have hj : Point.map j₁ = Point.map j₂ := by
    funext x
    obtain ⟨z, rfl⟩ := graphFibrePoint_from_cover p x
    obtain ⟨hvA, hpA⟩ := certA.2.2 z
    obtain ⟨hvB, hpB⟩ := certB.2.2 z
    obtain ⟨hw, hp⟩ := hMorphism (A.values (⟨p, ha⟩, z)) hvA
    apply Over.OverMorphism.ext
    change _ ≫ (jA ≫ e.hom) = _ ≫ jB
    rw [← Category.assoc, hpA, hp]
    exact (vectorToProjectiveSpace_congr (graphCubeOverlap_apply A B ha hb z) hw hvB).trans
      hpB.symm
  exact congrArg (fun f : X ⟶ Y ↦ f.left) (abq_over_hom_ext_of_point_map hj)

set_option maxHeartbeats 400000 in
/-- A change of the retained theta basis acts by the overlap matrix on the coordinates
and preserves the hyperplane pullback on the shared marked fibre.
Source: `graphCubeOverlap_apply`, `s2e_linearProjectiveOverIso_point`, and
`ProjectiveLinearTwist.pullback_twistingSheaf_iso`. -/
theorem graphCubeFrame_pullback_twistingSheaf_iso {a b p : PeriodBase}
    (A : GraphCubeFrameData a) (B : GraphCubeFrameData b)
    (ha : p ∈ A.domain) (hb : p ∈ B.domain) :
    let jA := (A.chart.2.2 ⟨p, ha⟩).choose
    let jB := (B.chart.2.2 ⟨p, hb⟩).choose
    ∃ e : ProjectiveSpace (Fin (A.n + 1)) (Spec ↧ℂ) ≅
        ProjectiveSpace (Fin (B.n + 1)) (Spec ↧ℂ),
      (∀ (v : Fin (A.n + 1) → ℂ) (hv : v ≠ 0),
        ∃ hw : (graphCubeOverlapMatrix A B ha hb).mulVec v ≠ 0,
          ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ e.hom =
            ComplexProjectiveSpace.vectorToProjectiveSpace
              ((graphCubeOverlapMatrix A B ha hb).mulVec v) hw) ∧
      jA ≫ e.hom = jB ∧
      Nonempty
        (((Scheme.Modules.pullback (jA ≫ (ProjSpace.projectiveSpaceIso ℂ A.n).hom)).obj
          (ProjSpace.twistingSheaf ℂ A.n)) ≅
         ((Scheme.Modules.pullback (jB ≫ (ProjSpace.projectiveSpaceIso ℂ B.n).hom)).obj
          (ProjSpace.twistingSheaf ℂ B.n))) := by
  let source := A.basis ⟨p, ha⟩
  let target := B.basis ⟨p, hb⟩
  let T : (Fin (A.n + 1) → ℂ) ≃ₗ[ℂ] (Fin (B.n + 1) → ℂ) :=
    (source.constr ℂ (M' := ℂ)).trans (target.constr ℂ (M' := ℂ)).symm
  have hT (v : Fin (A.n + 1) → ℂ) : T v = (graphCubeOverlapMatrix A B ha hb).mulVec v := by
    funext j
    change (source.constr ℂ v) (target j) = ∑ i, source.repr (target j) i * v i
    calc
      (source.constr ℂ v) (target j) =
          (source.constr ℂ v) (∑ i, source.repr (target j) i • source i) :=
        congrArg (source.constr ℂ v) (source.sum_repr (target j)).symm
      _ = ∑ i, source.repr (target j) i * v i := by
        simp only [map_sum, map_smul, Basis.constr_basis, smul_eq_mul]
  obtain ⟨e, heBase, hPoints, ⟨hTwist⟩⟩ := linearProjectiveIso_on_points T
  have hMorphism (v : Fin (A.n + 1) → ℂ) (hv : v ≠ 0) :
      ∃ hw : (graphCubeOverlapMatrix A B ha hb).mulVec v ≠ 0,
        vectorToProjectiveSpace v hv ≫ e.hom =
          vectorToProjectiveSpace ((graphCubeOverlapMatrix A B ha hb).mulVec v) hw := by
    have ht : T v ≠ 0 := T.map_ne_zero_iff.mpr hv
    have hm : (graphCubeOverlapMatrix A B ha hb).mulVec v ≠ 0 := hT v ▸ ht
    exact ⟨hm, (hPoints v hv).trans (vectorToProjectiveSpace_congr (hT v) ht hm)⟩
  let jA := (A.chart.2.2 ⟨p, ha⟩).choose
  let jB := (B.chart.2.2 ⟨p, hb⟩).choose
  have hChart : jA ≫ e.hom = jB :=
    graphCubeFrame_immersion_comp A B ha hb e heBase hMorphism
  refine ⟨e, hMorphism, hChart, ?_⟩
  let aIso := ProjSpace.projectiveSpaceIso ℂ A.n
  let bIso := ProjSpace.projectiveSpaceIso ℂ B.n
  let f := jA ≫ aIso.hom
  let g := aIso.inv ≫ e.hom ≫ bIso.hom
  have hfg : f ≫ g = jB ≫ bIso.hom := by
    change (jA ≫ aIso.hom) ≫ aIso.inv ≫ e.hom ≫ bIso.hom = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hChart]
  exact ⟨(Scheme.Modules.pullback f).mapIso hTwist.symm ≪≫
    (Scheme.Modules.pullbackComp f g).app (ProjSpace.twistingSheaf ℂ B.n) ≪≫
    (Scheme.Modules.pullbackCongr hfg).app (ProjSpace.twistingSheaf ℂ B.n)⟩

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

#print axioms HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus.graphCubeFrame_pullback_twistingSheaf_iso
