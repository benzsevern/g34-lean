module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34O1RetainedSectionComparison
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChart
public import HodgeLean.Foundations.Library.Families.ThetaReferenceFrames

import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
import all HodgeLean.Foundations.Program.RelativeTorusThetaProofs

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotient
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
import HodgeLean.Foundations.Program.TorusTorsion
import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
import all HodgeLean.Foundations.Library.Families.ThetaAmpleSections
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.Representation.FiniteCharacterMarking
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaGroupLaw
import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_iso_forall_app_eq_of_toProj_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_sum_smul_toProj_eq_comp_linMap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers Module
open NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped BigOperators ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs

open G34CTrimAffineClassifiersProofs G34PaperHmwc G34PaperModuliA2W G34RetainedCubic
open BoundaryPeriodTorus.BoundaryPeriodPolarizationProofs

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "P[" n "]" => ProjectiveSpace (Fin (n + 1)) CSpec
local notation "base[" n "]" => ProjectiveSpace.toBase (Fin (n + 1)) CSpec
local notation "H" => (Fin 8 → ZMod 3)
local notation "frame(" b ")" => graphCubeFrameAt b
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

/-- Proofs for `b2_levelThreeTheta_thirdPeriod`. -/
theorem b2_levelThreeTheta_thirdPeriod_aux
    {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hSym : ∀ i j, Ω i j = Ω j i)
    (hPos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (z : Fin g → ℂ) (a : Fin g → ZMod 3) (v u : Fin g → ℤ) :
    let r : Fin g → ℂ := fun i ↦ (v i : ℂ) / 3
    let k := fun (m : Fin g → ZMod 3) i ↦ (ZMod.finEquiv 3).symm (m i)
    let θ := b2_levelThreeTheta (fun _ : Fin g ↦ 1) Ω
    θ (fun i ↦ z i + ∑ j, Ω i j * r j) (k a) =
      Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, r i * Ω i j * r j) + 2 * ∑ i, r i * z i)) *
        θ z (k (a + fun i ↦ (v i : ZMod 3))) ∧
    θ (fun i ↦ z i + (u i : ℂ) / 3) (k a) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (a i).val * (u i : ℂ)) / 3) *
        θ z (k a) := by
  let x (n : Fin g → ℤ) (i : Fin g) : ℂ := (n i : ℂ) + ((a i).val : ℂ) / 3
  constructor
  · let b : Fin g → ZMod 3 := a + fun i ↦ (v i : ZMod 3)
    let r (i : Fin g) : ℂ := (v i : ℂ) / 3
    let pairing (s t : Fin g → ℂ) : ℂ := ∑ i, ∑ j, s i * Ω i j * t j
    let eval (s : Fin g → ℂ) : ℂ := ∑ i, s i * z i
    have hdiv (i : Fin g) : (3 : ℤ) ∣ (a i).val + v i - (b i).val := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub ((b i).val : ℤ)
        ((a i).val + v i) 3).mp
      simp only [Int.cast_natCast, Int.cast_add, ZMod.natCast_zmod_val, b, Pi.add_apply]
    choose q hq using hdiv
    let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight q
    let y (n : Fin g → ℤ) (i : Fin g) : ℂ := (n i : ℂ) + ((b i).val : ℂ) / 3
    have hx (n : Fin g → ℤ) : y (e n) = x n + r := by
      funext i
      have hcast := congrArg (fun m : ℤ ↦ (m : ℂ)) (hq i)
      push_cast at hcast
      change ((n i + q i : ℤ) : ℂ) + ((b i).val : ℂ) / 3 =
        (n i : ℂ) + ((a i).val : ℂ) / 3 + (v i : ℂ) / 3
      rw [Int.cast_add]
      linear_combination -(1 / 3 : ℂ) * hcast
    have hswap (s : Fin g → ℂ) : pairing r s = pairing s r := by
      unfold pairing
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hSym j i]
      ring
    have hquad (s : Fin g → ℂ) : pairing (s + r) (s + r) =
        pairing s s + pairing r s + (pairing s r + pairing r r) := by
      simp only [pairing, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    have heval (s : Fin g → ℂ) : eval (s + r) = eval s + eval r := by
      simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hlinear (s : Fin g → ℂ) : (∑ i, s i * (z i + ∑ j, Ω i j * r j)) =
        eval s + pairing s r := by
      simp only [eval, pairing, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    let f (n : Fin g → ℤ) :=
      Complex.exp (-3 * Real.pi * Complex.I * (pairing r r + 2 * eval r)) *
        Complex.exp (3 * Real.pi * Complex.I * (pairing (y n) (y n) + 2 * eval (y n)))
    unfold b2_levelThreeTheta
    simp only [Nat.cast_one, mul_one]
    rw [← tsum_mul_left]
    change (∑' n, Complex.exp (3 * Real.pi * Complex.I *
        (pairing (x n) (x n) + 2 * ∑ i, x n i * (z i + ∑ j, Ω i j * r j)))) = ∑' n, f n
    rw [← e.tsum_eq f]
    apply tsum_congr
    intro n
    dsimp only [f]
    rw [← Complex.exp_add, hlinear (x n), hx n, hquad (x n), hswap (x n), heval (x n)]
    congr 1
    ring
  · unfold b2_levelThreeTheta
    simp only [Nat.cast_one, mul_one]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    let quad : ℂ := ∑ i, ∑ j, x n i * Ω i j * x n j
    have hshift : (∑ i, x n i * (z i + (u i : ℂ) / 3)) = (∑ i, x n i * z i) +
        (∑ i, (n i : ℂ) * (u i : ℂ)) / 3 + (∑ i, (a i).val * (u i : ℂ)) / 9 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [x]
      ring
    have hexp : Complex.exp ((∑ i, (n i : ℂ) * (u i : ℂ)) *
        (2 * Real.pi * Complex.I)) = 1 := by
      simpa only [Int.cast_mul, Int.cast_sum] using
        Complex.exp_int_mul_two_pi_mul_I (∑ i, n i * u i)
    change Complex.exp (3 * Real.pi * Complex.I *
        (quad + 2 * ∑ i, x n i * (z i + (u i : ℂ) / 3))) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (a i).val * (u i : ℂ)) / 3) *
        Complex.exp (3 * Real.pi * Complex.I * (quad + 2 * ∑ i, x n i * z i))
    rw [show 3 * (Real.pi : ℂ) * Complex.I *
          (quad + 2 * ∑ i, x n i * (z i + (u i : ℂ) / 3)) =
        (∑ i, (n i : ℂ) * (u i : ℂ)) * (2 * Real.pi * Complex.I) +
          (2 * Real.pi * Complex.I * (∑ i, (a i).val * (u i : ℂ)) / 3 +
            3 * Real.pi * Complex.I * (quad + 2 * ∑ i, x n i * z i)) by rw [hshift]; ring,
      Complex.exp_add, hexp, one_mul, Complex.exp_add]

open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations.AbelianQuotient
open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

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

/-- The point formula from `BoundaryPeriodCubeCanonical`, in the matrix presentation
used to compare the global sections. -/
private theorem linearProjectiveIso_on_points {n : ℕ}
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hT : IsUnit T.toLinearMap.toMatrix') :
    ∃ e : P[n] ≅ P[n], e.hom ≫ base[n] = base[n] ∧
      (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        vectorToProjectiveSpace v hv ≫ e.hom =
          vectorToProjectiveSpace (T v) (T.map_ne_zero_iff.mpr hv)) ∧
      (ProjSpace.projectiveSpaceIso ℂ n).inv ≫
        e.hom ≫ (ProjSpace.projectiveSpaceIso ℂ n).hom =
          ProjSpace.linMap ℂ n T.toLinearMap.toMatrix' hT := by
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
    rw [← polynomialProjectiveSpaceIso_eq_comparison n, ← hInv]
    simp only [s2e_linearProjectiveSpaceIso, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

private theorem translation_fst_identity {m : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) m ℂ)
    (x : SchemeHomOver (𝟙 CSpec) A.f) :
    Polarisation.translate A.f A.L (𝟙 CSpec) x ≫ pullback.fst A.f (𝟙 CSpec) =
      pullback.fst A.f (𝟙 CSpec) ≫ A.L.translate x := by
  let p := pullback.fst A.f (𝟙 CSpec)
  let s := pullback.snd A.f (𝟙 CSpec)
  have hps : p ≫ A.f = s := pullback.condition.trans (Category.comp_id s)
  have hc : p ≫ A.f = s ≫ 𝟙 CSpec := pullback.condition
  have hn := A.L.mul_natural A.f (s ≫ 𝟙 CSpec) p hc
    ⟨𝟙 _, Category.id_comp _⟩
    ⟨A.f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩
  rw [Polarisation.translate_fst]
  change _ = p ≫ (A.L.mul A.f ⟨𝟙 _, _⟩ ⟨A.f ≫ x.1, _⟩).1
  have h₁ : schemeHomOverComp p hc (⟨𝟙 _, Category.id_comp _⟩ :
      SchemeHomOver A.f A.f) = Polarisation.prPt A.f (𝟙 CSpec) :=
    Subtype.ext (Category.comp_id p)
  have h₂ : schemeHomOverComp p hc (⟨A.f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩ :
      SchemeHomOver A.f A.f) = Polarisation.constPtR A.f (𝟙 CSpec) x :=
    Subtype.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.1) hps))
  rw [h₁, h₂] at hn
  exact (congrArg Subtype.val hn).symm

private theorem exists_presentation_pullback_over {X Y : Scheme} {f : Y ⟶ CSpec}
    {L : Y.Modules} {n : ℕ} (P : L.ProjPresentation f n)
    (p : X ⟶ Y) (s : X ⟶ CSpec) (h : p ≫ f = s) :
    ∃ P' : ((Scheme.Modules.pullback p).obj L).ProjPresentation s n,
      (∀ i, P'.σ i = Scheme.Modules.pullbackLocalSection p (P.σ i)) ∧
      P'.toProj = p ≫ P.toProj := by
  subst s
  exact P.exists_projPresentation_pullback_sigma_eq_toProj_eq p

private theorem thetaLift_of_projective_action {n m : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) m ℂ) (P : A.pol.ProjPresentation A.f n)
    (x : SchemeHomOver (𝟙 CSpec) A.f) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : IsUnit M) (k : Fin (n + 1) → Fin (n + 1)) (c : Fin (n + 1) → ℂ)
    (hrow : ∀ i j, M i j = if j = k i then c i else 0)
    (hProj : A.L.translate x ≫ P.toProj =
      P.toProj ≫ ProjSpace.linMap ℂ n M hM) :
    let t := 𝟙 CSpec
    let σ : Fin (n + 1) → Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol, ⊤) :=
      fun i ↦ Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i)
    ∃ θ : Polarisation.ThetaPt A.f A.L A.pol t,
      θ.pt = x ∧ ∀ i, θ.act (σ i) = Polarisation.baseScalar A.f t (c i) • σ (k i) := by
  classical
  let t := 𝟙 CSpec
  let p := pullback.fst A.f t
  let s := pullback.snd A.f t
  let τ := Polarisation.translate A.f A.L t x
  let σ : Fin (n + 1) → Γ((Scheme.Modules.pullback p).obj A.pol, ⊤) :=
    fun i ↦ Scheme.Modules.pullbackLocalSection p (P.σ i)
  have hp : p ≫ A.f = s := pullback.condition.trans (Category.comp_id s)
  obtain ⟨P₀, hσ, hP₀⟩ := exists_presentation_pullback_over P p s hp
  have hs : τ ≫ s = s := Polarisation.translate_snd A.f A.L t x
  obtain ⟨P₁, hσ₁, hP₁⟩ := exists_presentation_pullback_over P₀ τ s hs
  obtain ⟨P₂, hσ₂, hP₂⟩ := P₀.exists_sigma_eq_sum_smul_toProj_eq_comp_linMap M hM
  have hEq : P₁.toProj = P₂.toProj := by
    rw [hP₁, hP₂, hP₀, ← Category.assoc, translation_fst_identity,
      Category.assoc, hProj, Category.assoc]
  obtain ⟨φ, hφ⟩ := P₁.exists_iso_forall_app_eq_of_toProj_eq P₂ hEq
  refine ⟨⟨x, φ⟩, rfl, fun i ↦ ?_⟩
  change φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection τ (σ i)) =
    Polarisation.baseScalar A.f t (c i) • σ (k i)
  have hσ' (j : Fin (n + 1)) : P₀.σ j = σ j := hσ j
  rw [← hσ' i, ← hσ₁ i, hφ, hσ₂, Fintype.sum_eq_single (k i)]
  · rw [hrow, if_pos rfl, hσ']
    rw [show s.appLE ⊤ ⊤ le_top = s.appTop from s.appLE_eq_app (U := ⊤)] <;> rfl
  · intro j hj
    rw [hrow, if_neg hj, map_zero, map_zero, zero_smul]

private theorem point_map_translate {m : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) m ℂ)
    (x : SchemeHomOver (𝟙 CSpec) A.f) (y : ComplexPoint (Over.mk A.f)) :
    letI := A.L.grpObjOverMk
    Point.map (Over.homMk (A.L.translate x) (A.L.translate_over x) :
      Over.mk A.f ⟶ Over.mk A.f) y =
        y * (overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f).symm x := by
  letI := A.L.grpObjOverMk
  let E := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f
  apply E.injective
  rw [A.L.overHomEquivSchemeHomOver_mul, Equiv.apply_symm_apply]
  have hy : y.left ≫ A.f = 𝟙 CSpec := Over.w y
  have hn := A.L.mul_natural A.f (𝟙 CSpec) y.left hy
    ⟨𝟙 _, Category.id_comp _⟩
    ⟨A.f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩
  have h₁ : schemeHomOverComp y.left hy (⟨𝟙 _, Category.id_comp _⟩ :
      SchemeHomOver A.f A.f) = E y := Subtype.ext (Category.comp_id y.left)
  have h₂ : schemeHomOverComp y.left hy (⟨A.f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩ :
      SchemeHomOver A.f A.f) = x := by
    apply Subtype.ext
    change y.left ≫ A.f ≫ x.val = x.val
    calc
      y.left ≫ A.f ≫ x.val = (y.left ≫ A.f) ≫ x.val := (Category.assoc _ _ _).symm
      _ = (𝟙 CSpec) ≫ x.val := congrArg (fun p ↦ p ≫ x.val) hy
      _ = x.val := Category.id_comp x.val
  rw [h₁, h₂] at hn
  exact hn

private theorem pointed_comparison {m : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) m ℂ)
    {Y : Over CSpec} [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (δ : Over.mk A.f ≅ Y) :
    letI := A.L.grpObjOverMk
    ∃ E : ComplexPoint (Over.mk A.f) ≃* ComplexPoint Y,
      ∀ x y : ComplexPoint (Over.mk A.f),
        Point.map δ.hom (y * x) = Point.map δ.hom y * E x := by
  letI := A.L.grpObjOverMk
  haveI : IsCommMonObj (Over.mk A.f) := A.L.isCommMonObj_grpObjOverMk A.comm
  letI : IsIntegral (Over.mk A.f).left := FLTComplexAdapters.isIntegral_left A
  letI : IsProjective (Over.mk A.f).hom := FLTComplexAdapters.isProjective_hom A
  let E₀ := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f
  let c : ComplexPoint (Over.mk A.f) := Point.map δ.inv 1
  let τ : Over.mk A.f ⟶ Over.mk A.f :=
    Over.homMk (A.L.translate (E₀ c)) (A.L.translate_over (E₀ c))
  have hτ (z : ComplexPoint (Over.mk A.f)) : Point.map τ z = z * c := by
    simpa only [τ, E₀, Equiv.symm_apply_apply] using point_map_translate A (E₀ c) z
  have hδ : Point.map δ.hom c = 1 := by
    change Point.map δ.hom (Point.map δ.inv 1) = 1
    rw [← Point.map_comp_apply, δ.inv_hom_id, Point.map_id]
  let f := τ ≫ δ.hom
  have hf : Point.map f 1 = 1 := by
    rw [Point.map_comp_apply, hτ, one_mul, hδ]
  letI : IsMonHom f := G34PaperModuliU4cPointed.isMonHom_of_pointed f hf
  let F := IsMonHom.monoidHom f (Over.mk (𝟙 CSpec))
  have hF (z : ComplexPoint (Over.mk A.f)) : F z = Point.map δ.hom (z * c) := by
    change Point.map f z = _
    rw [Point.map_comp_apply, hτ]
  have hb : Function.Bijective (Point.map δ.hom) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨Point.map δ.inv, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [← Point.map_comp_apply, δ.hom_inv_id, Point.map_id]
    · rw [← Point.map_comp_apply, δ.inv_hom_id, Point.map_id]
  have hbij : Function.Bijective F :=
    have hfun : (F : ComplexPoint (Over.mk A.f) → ComplexPoint Y) =
        (Point.map δ.hom) ∘ Equiv.mulRight c := funext hF
    hfun.symm ▸ hb.comp (Equiv.mulRight c).bijective
  refine ⟨MulEquiv.ofBijective F hbij, fun x y ↦ ?_⟩
  change Point.map δ.hom (y * x) = Point.map δ.hom y * F x
  have hleft : F (y * c⁻¹) = Point.map δ.hom y := by rw [hF, inv_mul_cancel_right]
  rw [← hleft, ← map_mul, hF]
  congr 1
  rw [mul_right_comm y c⁻¹ x, inv_mul_cancel_right]

private def periodRep {g : ℕ} (a : Fin g → ZMod 3) : Fin g → ℤ := fun i ↦ (a i).val

private theorem periodRep_cast {g : ℕ} (a : Fin g → ZMod 3) (i : Fin g) :
    (periodRep a i : ZMod 3) = a i := by
  rw [periodRep, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem periods_mod_three {g : ℕ} {L : Type} [AddCommGroup L] [Module ℤ L]
    (mark : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L) :
    ∃ E : ((Fin g → ZMod 3) × (Fin g → ZMod 3)) ≃
        (L ⧸ (nsmulAddMonoidHom 3 : L →+ L).range),
      ∀ a, E a = QuotientAddGroup.mk (mark (periodRep a.1, periodRep a.2)) := by
  let red : (Fin g → ℤ) →+ (Fin g → ZMod 3) :=
    AddMonoidHom.mk' (fun a i ↦ (a i : ZMod 3)) (by
      intro a b
      funext i
      exact Int.cast_add (a i) (b i))
  let f := (red.prodMap red).comp mark.symm.toAddMonoidHom
  have hrep (a : (Fin g → ZMod 3) × (Fin g → ZMod 3)) :
      f (mark (periodRep a.1, periodRep a.2)) = a := by
    change (red (mark.symm (mark _)).1, red (mark.symm (mark _)).2) = a
    rw [mark.symm_apply_apply]
    exact Prod.ext (funext (periodRep_cast a.1)) (funext (periodRep_cast a.2))
  have hsur : Function.Surjective f := fun a ↦ ⟨_, hrep a⟩
  have hker : f.ker = (nsmulAddMonoidHom 3 : L →+ L).range := by
    ext x
    change (red (mark.symm x).1, red (mark.symm x).2) = (0, 0) ↔
      ∃ l : L, 3 • l = x
    constructor
    · intro hx
      have h₁ (i : Fin g) : (3 : ℤ) ∣ (mark.symm x).1 i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.fst hx) i)
      have h₂ (i : Fin g) : (3 : ℤ) ∣ (mark.symm x).2 i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.snd hx) i)
      choose u hu using h₁
      choose v hv using h₂
      refine ⟨mark (u, v), mark.symm.injective ?_⟩
      rw [map_nsmul, mark.symm_apply_apply]
      apply Prod.ext <;> funext i
      · change (3 : ℕ) • u i = (mark.symm x).1 i
        simpa only [nsmul_eq_mul, Nat.cast_ofNat] using (hu i).symm
      · change (3 : ℕ) • v i = (mark.symm x).2 i
        simpa only [nsmul_eq_mul, Nat.cast_ofNat] using (hv i).symm
    · rintro ⟨l, rfl⟩
      change f (3 • l) = 0
      rw [map_nsmul]
      have hthree : (3 : ZMod 3) = 0 := by decide
      apply Prod.ext <;> funext i
      · change (3 : ℕ) • (f l).1 i = 0
        rw [nsmul_eq_mul, Nat.cast_ofNat, hthree, zero_mul]
      · change (3 : ℕ) • (f l).2 i = 0
        rw [nsmul_eq_mul, Nat.cast_ofNat, hthree, zero_mul]
  let G := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsur)
  refine ⟨G.toEquiv.symm, fun a ↦ G.injective ?_⟩
  rw [show G (G.toEquiv.symm a) = a from G.apply_symm_apply a]
  exact (hrep a).symm

private def periodCharacter (u : H) : AddChar H ℂ :=
  (ZMod.stdAddChar (N := 3)).compAddMonoidHom
    (AddMonoidHom.mk' (fun a ↦ ∑ i, a i * u i) (by
      intro a b
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]))

private theorem periodCharacter_single (u : H) (i : Fin 8) :
    periodCharacter u (Pi.single i 1) = ZMod.stdAddChar (u i) := by
  change ZMod.stdAddChar (∑ j, (Pi.single i 1 : H) j * u j) = _
  rw [Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro j hj
    rw [Pi.single_eq_of_ne hj, zero_mul]

private theorem periodCharacter_bijective : Function.Bijective periodCharacter := by
  classical
  refine ⟨fun u v h ↦ funext (fun i ↦ ZMod.injective_stdAddChar ?_), ?_⟩
  · rw [← periodCharacter_single u, ← periodCharacter_single v, h]
  · intro χ
    have hroot (i : Fin 8) : χ (Pi.single i 1) ^ 3 = 1 := by
      rw [← χ.map_nsmul_eq_pow]
      have hz (a : H) : 3 • a = 0 := by
        funext j
        change (3 : ℕ) • a j = 0
        rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul]
      rw [hz, χ.map_zero_eq_one]
    have hex (i : Fin 8) : ∃ u : ZMod 3, ZMod.stdAddChar u = χ (Pi.single i 1) := by
      have hn : χ (Pi.single i 1) ≠ 0 := by
        intro h
        have hp := hroot i
        rw [h, zero_pow (by decide : 3 ≠ 0)] at hp
        exact zero_ne_one hp
      let z : rootsOfUnity 3 ℂ :=
        ⟨Units.mk0 _ hn, (mem_rootsOfUnity' _ _).mpr (hroot i)⟩
      obtain ⟨u, hu⟩ := (HodgeLean.Foundations.standardRootsCoordinates 3).surjective z
      exact ⟨u.toAdd, (HodgeLean.Foundations.standardRootsCoordinates_value 3 u).symm.trans
        (congrArg (fun z : rootsOfUnity 3 ℂ ↦ ((z : ℂˣ) : ℂ)) hu)⟩
    choose u hu using hex
    refine ⟨u, ?_⟩
    ext a
    have ha : ∑ i, (a i).val • (Pi.single i 1 : H) = a := by
      funext j
      rw [Finset.sum_apply]
      change (∑ i, (a i).val • (Pi.single i 1 : H) j) = a j
      rw [Fintype.sum_eq_single j]
      · rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro k hk
        rw [Pi.single_eq_of_ne (Ne.symm hk), nsmul_zero]
    have hsum (s : Finset (Fin 8)) :
        periodCharacter u (∑ i ∈ s, (a i).val • (Pi.single i 1 : H)) =
          χ (∑ i ∈ s, (a i).val • (Pi.single i 1 : H)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ih,
          AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, periodCharacter_single, hu]
    exact (congrArg (periodCharacter u) ha).symm.trans
      ((hsum Finset.univ).trans (congrArg χ ha))

private theorem periodCharacter_exp (u a : H) :
    periodCharacter u a =
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ i, (a i).val * (periodRep u i : ℂ)) / 3) := by
  let m : ℤ := ∑ i, ((a i).val : ℤ) * periodRep u i
  have hm : (m : ZMod 3) = ∑ i, a i * u i := by
    simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, periodRep_cast]
  change ZMod.stdAddChar (∑ i, a i * u i) = _
  rw [← hm, ZMod.stdAddChar_coe]
  simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]

private def graphShift {b : PeriodBase} (w : frame(b).domain)
    (D : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration
      (fun _ ↦ Q) 8 frame(b).domain)
    (u h : H) : (latticeSystem.cFiber w.val) ⧸ filtration w.val :=
  (3 : ℂ)⁻¹ • b2_latticeMap Λ (filtration w.val) (D.marking w (periodRep u, periodRep h))

private theorem point_map_family_theta {B V : Type} [TopologicalSpace V]
    (f g : B → g32t_Sixfold) (h : f = g) (b : B)
    (e : V ≃ₜ ComplexPoint (g b).X) (z : V) :
    Point.map (eqToIso (congrArg (fun w : B → g32t_Sixfold ↦ (w b).X) h).symm).hom (e z) =
      (show V ≃ₜ ComplexPoint (f b).X from by rw [h]; exact e) z := by
  subst f
  exact Point.map_id (e z)

private theorem overHomEquivSchemeHomOver_pow {g d n : ℕ}
    (A : PolarisedAbelianScheme g d n ℂ)
    (x : Over.mk (𝟙 CSpec) ⟶ Over.mk A.f) (k : ℕ) :
    letI := A.L.grpObjOverMk
    overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f (x ^ k) =
      A.L.nsmul (𝟙 CSpec) k (overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f x) := by
  letI := A.L.grpObjOverMk
  induction k with
  | zero =>
    rw [pow_zero]
    exact A.L.overHomEquivSchemeHomOver_one _
  | succ k ih =>
    rw [pow_succ]
    exact (A.L.overHomEquivSchemeHomOver_mul _ _ _).trans
      (congrArg (fun P ↦ A.L.mul _ P _) ih)

set_option maxHeartbeats 400000 in
private theorem graphTorsionLabels {b : PeriodBase} (w : frame(b).domain) {m : ℕ}
    (D : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration
      (fun _ ↦ Q) 8 frame(b).domain)
    (A : PolarisedAbelianScheme 8 (g34N + 1) m ℂ) (δ : Over.mk A.f ≅ X[w.val]) :
    letI := A.L.grpObjOverMk
    let E₀ := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f
    ∃ labels : {x : SchemeHomOver (𝟙 CSpec) A.f // A.L.nsmul (𝟙 CSpec) 3 x = A.L.one (𝟙 CSpec)} ≃
        (H × H),
      ∀ x (z : b2_fiberTorus latticeSystem filtration w.val),
        Point.map δ.hom ((Point.map δ.inv (theta w.val z)) * E₀.symm x.val) =
          theta w.val (z + QuotientAddGroup.mk
            (graphShift w D (labels x).2 (labels x).1)) := by
  letI := A.L.grpObjOverMk
  let E₀ := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) A.f
  let R := weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_sign 3 1 (by norm_num)) w.val
  let Y := b5_model Λ (filtration w.val) (weightOne w.val) Q
  letI : GrpObj Y := b5_groupObj Λ (filtration w.val) (weightOne w.val) Q R
  letI : IsCommMonObj Y := b5_commutative Λ (filtration w.val) (weightOne w.val) Q R
  letI : IsIntegral Y.left := b5_integral Λ (filtration w.val) (weightOne w.val) Q R
  letI : Smooth Y.hom := b5_smooth Λ (filtration w.val) (weightOne w.val) Q R
  letI : IsProjective Y.hom := b5_projective Λ (filtration w.val) (weightOne w.val) Q R
  let B := weil_period_fibre 3 1 (by norm_num)
  have hf : boundary_g34_universalFamily.univ = B := boundary_g34_universalFamily_fibres
  let j : Y ≅ X[w.val] := eqToIso (congrArg (fun f : PeriodBase → g32t_Sixfold ↦
    (f w.val).X) hf).symm
  let θ : b2_fiberTorus latticeSystem filtration w.val → ComplexPoint Y :=
    b5_theta Λ (filtration w.val) (weightOne w.val) Q R
  have hj (z : b2_fiberTorus latticeSystem filtration w.val) :
      Point.map j.hom (θ z) = theta w.val z := by
    exact point_map_family_theta _ _ hf w.val
      (b5_thetaEquiv Λ (filtration w.val) (weightOne w.val) Q R) z
  let δ' := δ.trans j.symm
  obtain ⟨E, hE⟩ := pointed_comparison A δ'
  obtain ⟨K, hK⟩ := b5_torsion_equiv Λ (filtration w.val) (weightOne w.val) Q R 3 (by decide)
  obtain ⟨J, hJ⟩ := periods_mod_three (D.marking w)
  let F := E₀.symm.trans E.toEquiv
  have ht (x : SchemeHomOver (𝟙 CSpec) A.f) :
      A.L.nsmul (𝟙 CSpec) 3 x = A.L.one (𝟙 CSpec) ↔
        F x ∈ (powMonoidHom 3 : ComplexPoint Y →* ComplexPoint Y).ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    change _ ↔ E (E₀.symm x) ^ 3 = 1
    have hn : E₀ ((E₀.symm x) ^ 3) = A.L.nsmul (𝟙 CSpec) 3 x :=
      (overHomEquivSchemeHomOver_pow A (E₀.symm x) 3).trans
        (congrArg (A.L.nsmul (𝟙 CSpec) 3) (E₀.apply_symm_apply x))
    have h₁ : E₀ 1 = A.L.one (𝟙 CSpec) := A.L.overHomEquivSchemeHomOver_one _
    constructor
    · intro hx
      have heq : (E₀.symm x) ^ 3 = 1 := E₀.injective (hn.trans (hx.trans h₁.symm))
      exact (map_pow E _ _).symm.trans ((congrArg E heq).trans (map_one E))
    · intro hx
      have heq : (E₀.symm x) ^ 3 = 1 :=
        E.injective ((map_pow E _ _).trans (hx.trans (map_one E).symm))
      exact hn.symm.trans ((congrArg E₀ heq).trans h₁)
  let labels := (Equiv.subtypeEquiv F ht).trans (K.toEquiv.symm.trans
    (Multiplicative.toAdd.trans J.symm))
  refine ⟨labels.trans (Equiv.prodComm _ _), fun x z ↦ ?_⟩
  have hlabel : (J (labels x)) = (K.toEquiv.symm ((Equiv.subtypeEquiv F ht) x)).toAdd := by
    exact J.apply_symm_apply _
  have hpoint : E (E₀.symm x.val) =
      θ (QuotientAddGroup.mk (graphShift w D (labels x).1 (labels x).2)) := by
    let l := D.marking w (periodRep (labels x).1, periodRep (labels x).2)
    have hk : K (Multiplicative.ofAdd (J (labels x))) = (Equiv.subtypeEquiv F ht) x := by
      rw [hlabel, ofAdd_toAdd]
      exact K.toEquiv.apply_symm_apply _
    have hmk : J (labels x) = QuotientAddGroup.mk l := hJ (labels x)
    calc
      E (E₀.symm x.val) = (K (Multiplicative.ofAdd (J (labels x)))).val :=
        congrArg Subtype.val hk.symm
      _ = (K (Multiplicative.ofAdd (QuotientAddGroup.mk l))).val :=
        congrArg (fun a ↦ (K (Multiplicative.ofAdd a)).val) hmk
      _ = _ := hK l
  let p := Point.map δ.inv (theta w.val z)
  have hp : Point.map δ'.hom p = θ z := by
    change Point.map (δ.hom ≫ j.inv) (Point.map δ.inv (theta w.val z)) = _
    rw [← Point.map_comp_apply, δ.inv_hom_id_assoc, ← hj, ← Point.map_comp_apply,
      j.hom_inv_id, Point.map_id]
  have hmul (a b : b2_fiberTorus latticeSystem filtration w.val) :
      θ (a + b) = θ a * θ b := (b5_group_aux Λ (filtration w.val) (weightOne w.val) Q R).2.1 a b
  have hc := congrArg (Point.map j.hom) (hE (E₀.symm x.val) p)
  change Point.map j.hom (Point.map (δ.hom ≫ j.inv) (p * E₀.symm x.val)) =
    Point.map j.hom (Point.map δ'.hom p * E (E₀.symm x.val)) at hc
  rw [← Point.map_comp_apply, Category.assoc, j.inv_hom_id, Category.comp_id,
    hp, hpoint, ← hmul, hj] at hc
  exact hc

private theorem scale_shifted_value (m m' factor char value : ℂ) (hm : m ≠ 0) :
    m' * (char * (factor * value)) = (m' * factor / m) * (char * (m * value)) := by
  rw [div_mul_eq_mul_div, eq_div_iff hm]
  ring

set_option maxHeartbeats 400000 in
private theorem normalized_values_shift {b : PeriodBase} (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (D : b2_NormalizedThetaPeriods (E := PeriodModel) latticeSystem filtration
      (fun _ ↦ Q) 8 frame(b).domain)
    (multiplier : frame(b).domain × Cover → ℂ) (offset : frame(b).domain → (Fin 8 → ℂ))
    (hD : ∀ i, D.degree i = 1)
    (hμ : ∀ p, multiplier p ≠ 0)
    (hval : ∀ z i, frame(b).values (w, z) i = multiplier (w, z) *
      b2_levelThreeTheta (fun _ : Fin 8 ↦ 1) (D.omega w)
        (D.coord w ((filtration w.val).mkQ (graphQuotientLift z)) - offset w)
        (fun j ↦ (ZMod.finEquiv 3).symm (e i j)))
    (u h : H) (z : Cover) :
    ∃ z' : Cover, ∃ c : ℂ, c ≠ 0 ∧
      (filtration w.val).mkQ (graphQuotientLift z') =
        (filtration w.val).mkQ (graphQuotientLift z) + graphShift w D u h ∧
      ∀ i, frame(b).values (w, z') i = c *
        (periodCharacter u (e i) * frame(b).values (w, z) (e.symm (h + e i))) := by
  let Ω := D.omega w
  let q := (filtration w.val).mkQ
  let a := D.coord w (q (graphQuotientLift z)) - offset w
  let r (i : Fin 8) : ℂ := (periodRep h i : ℂ) / 3
  let a' (i : Fin 8) : ℂ := a i + (periodRep u i : ℂ) / 3
  let F := Complex.exp (-3 * Real.pi * Complex.I *
    ((∑ i, ∑ j, r i * Ω i j * r j) + 2 * ∑ i, r i * a i))
  obtain ⟨v, hv⟩ := (filtration w.val).mkQ_surjective (graphShift w D u h)
  let v' : TensorProduct ℤ ℂ Λ := graphQuotientLift z + (show TensorProduct ℤ ℂ Λ from v)
  let z' := graphQuotientCoordinates w.val v'
  have hz' : q (graphQuotientLift z') = q (graphQuotientLift z) + graphShift w D u h := by
    calc
      q (graphQuotientLift z') = q v' :=
        ((Submodule.Quotient.eq (filtration w.val)).mpr
          (graphQuotientCoordinates_remainder_mem w.val v')).symm
      _ = q (graphQuotientLift z) + q v := q.map_add _ _
      _ = _ := congrArg (q (graphQuotientLift z) + ·) hv
  have hcoord : D.coord w (q (graphQuotientLift z')) - offset w =
      fun i ↦ a' i + ∑ j, Ω i j * r j := by
    rw [hz', map_add]
    funext i
    have hsum : (3 : ℂ)⁻¹ * (∑ j, Ω i j * (periodRep h j : ℂ)) = ∑ j, Ω i j * r j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (3 : ℂ)⁻¹ * (Ω i j * (periodRep h j : ℂ)) =
        Ω i j * ((periodRep h j : ℂ) / 3)
      ring
    have hscalar :
        D.coord w (graphShift w D u h) i = (periodRep u i : ℂ) / 3 + ∑ j, Ω i j * r j := by
      calc
        _ = (3 : ℂ)⁻¹ * D.coord w
            (b2_latticeMap Λ (filtration w.val) (D.marking w (periodRep u, periodRep h))) i :=
          congrFun ((D.coord w).map_smul (3 : ℂ)⁻¹ _) i
        _ = _ := by
          have hperiod : D.coord w
                (b2_latticeMap Λ (filtration w.val) (D.marking w (periodRep u, periodRep h))) i =
              (D.degree i : ℂ) * (periodRep u i : ℂ) + ∑ j, Ω i j * (periodRep h j : ℂ) :=
            D.periods w (periodRep u) (periodRep h) i
          rw [hperiod, hD, Nat.cast_one, one_mul, mul_add]
          change (3 : ℂ)⁻¹ * (periodRep u i : ℂ) +
            (3 : ℂ)⁻¹ * (∑ j, Ω i j * (periodRep h j : ℂ)) = _
          rw [hsum]
          ring
    simp only [Pi.sub_apply, Pi.add_apply, hscalar, a', a]
    ring
  have hF : F ≠ 0 := Complex.exp_ne_zero _
  let C := multiplier (w, z') * F / multiplier (w, z)
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero (hμ (w, z')) hF) (hμ (w, z))
  refine ⟨z', C, hC, hz', ?_⟩
  intro i
  let a₀ (i : Fin 8) : ℂ := a i + ∑ j, Ω i j * r j
  have hchar := (b2_levelThreeTheta_thirdPeriod_aux Ω (D.symmetric w) (D.positive w)
    a₀ (e i) (periodRep h) (periodRep u)).2
  have hshift := (b2_levelThreeTheta_thirdPeriod_aux Ω (D.symmetric w) (D.positive w)
    a (e i) (periodRep h) (periodRep u)).1
  have heq : (fun i ↦ a' i + ∑ j, Ω i j * r j) =
      fun i ↦ a₀ i + (periodRep u i : ℂ) / 3 := by
    funext j
    exact add_right_comm _ _ _
  rw [hval, hcoord, heq]
  dsimp only at hshift hchar
  rw [hchar, ← periodCharacter_exp, hshift]
  simp only [show (fun j ↦ (periodRep h j : ZMod 3)) = h from funext (periodRep_cast h)]
  rw [hval, Equiv.apply_symm_apply, add_comm h (e i)]
  exact scale_shifted_value (multiplier (w, z)) (multiplier (w, z')) F _ _ (hμ (w, z))

set_option maxHeartbeats 400000 in
/-- Proofs for `g34ThetaPts_of_retainedFrame`. -/
theorem g34ThetaPts_of_retainedFrame_aux
    {b : PeriodBase} {n : ℕ} (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let t := 𝟙 CSpec
    let σ : Fin (frame(b).n + 1) →
        Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol, ⊤) :=
      fun i ↦ Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i)
    ∃ labels : {x : SchemeHomOver t A.f // A.L.nsmul t 3 x = A.L.one t} ≃
        (H × AddChar H ℂ),
      ∀ x, ∃ θ : Polarisation.ThetaPt A.f A.L A.pol t,
        θ.pt = x.val ∧ ∀ i, θ.act (σ i) =
          Polarisation.baseScalar A.f t ((labels x).2 (e i)) •
            σ (e.symm ((labels x).1 + e i)) := by
  classical
  letI := A.L.grpObjOverMk
  letI : IsIntegral (Over.mk A.f).left := FLTComplexAdapters.isIntegral_left A
  obtain ⟨D, idx, θ, coord, multiplier, offset, _, _, _, hD, _, he, hθ, hcoord, hμ, _, _, _, _, hval⟩ :=
    hTheta
  have hval' (z : Cover) (i : Fin (frame(b).n + 1)) :
      frame(b).values (w, z) i = multiplier (w, z) *
        b2_levelThreeTheta (fun _ : Fin 8 ↦ 1) (D.omega w)
          (D.coord w ((filtration w.val).mkQ (graphQuotientLift z)) - offset w)
          (fun j ↦ (ZMod.finEquiv 3).symm (e i j)) := by
    rw [hval, hθ, hcoord]
    simp only [b2_levelThreeTheta, hD, he, Nat.cast_one, mul_one] <;> rfl
  obtain ⟨labels, hlabels⟩ := graphTorsionLabels w D A δ
  let chars : H ≃ AddChar H ℂ := Equiv.ofBijective periodCharacter periodCharacter_bijective
  refine ⟨labels.trans (Equiv.prodCongr (Equiv.refl H) chars), fun x ↦ ?_⟩
  let h := (labels x).1
  let u := (labels x).2
  let k := e.trans ((Equiv.addLeft h).trans e.symm)
  let c (i : Fin (frame(b).n + 1)) := periodCharacter u (e i)
  have hc (i : Fin (frame(b).n + 1)) : c i ≠ 0 := by
    change periodCharacter u (e i) ≠ 0
    rw [periodCharacter_exp]
    exact Complex.exp_ne_zero _
  let T : (Fin (frame(b).n + 1) → ℂ) ≃ₗ[ℂ] (Fin (frame(b).n + 1) → ℂ) :=
    (LinearEquiv.piCongrLeft' ℂ (fun _ : Fin (frame(b).n + 1) ↦ ℂ) k.symm).trans
      (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ (c i) (hc i))
  have hT (v : Fin (frame(b).n + 1) → ℂ) (i : Fin (frame(b).n + 1)) :
      T v i = c i * v (k i) := by
    change c i • v (k.symm.symm i) = _
    rw [Equiv.symm_symm, smul_eq_mul]
  let M := T.toLinearMap.toMatrix'
  have hrow (i j : Fin (frame(b).n + 1)) : M i j = if j = k i then c i else 0 := by
    change T (Pi.single j 1) i = _
    by_cases hij : j = k i
    · subst j
      rw [if_pos rfl, hT, Pi.single_eq_same, mul_one]
    · rw [if_neg hij, hT, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  have hM : IsUnit M := LinearMap.isUnit_toMatrix'_iff.mpr
    ⟨⟨T.toLinearMap, T.symm.toLinearMap,
      LinearMap.ext T.apply_symm_apply, LinearMap.ext T.symm_apply_apply⟩, rfl⟩
  obtain ⟨g, hg, hPoints, hLin⟩ := linearProjectiveIso_on_points T hM
  apply thetaLift_of_projective_action A P x.val M hM k c hrow
  let j := (frame(b).chart.2.2 w).choose
  let hj := (frame(b).chart.2.2 w).choose_spec
  let comparison := ProjSpace.projectiveSpaceIso ℂ frame(b).n
  let Y := Over.mk (base[frame(b).n])
  let jOver : X[w.val] ⟶ Y := Over.homMk j hj.2.1
  let f : Over.mk A.f ⟶ Y := δ.hom ≫ jOver
  let g' : Y ⟶ Y := Over.homMk g.hom hg
  let τ : Over.mk A.f ⟶ Over.mk A.f :=
    Over.homMk (A.L.translate x.val) (A.L.translate_over x.val)
  haveI : IsProjective Y.hom := ⟨⟨⟨frame(b).n, 𝟙 _, Category.id_comp _⟩⟩⟩
  haveI : LocallyOfFiniteType (Over.mk A.f).hom := by
    letI : Smooth (Over.mk A.f).hom := FLTComplexAdapters.smooth_hom A
    infer_instance
  have hcomp : τ ≫ f = f ≫ g' := by
    apply abq_over_hom_ext_of_point_map
    funext y
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective ((theta w.val).symm (Point.map δ.hom y))
    obtain ⟨v, hv⟩ := (filtration w.val).mkQ_surjective q
    let z := graphQuotientCoordinates w.val v
    have hz : (filtration w.val).mkQ (graphQuotientLift z) = q :=
      ((Submodule.Quotient.eq (filtration w.val)).mpr (graphQuotientCoordinates_remainder_mem w.val v)).symm.trans hv
    have hy : Point.map δ.hom y = theta w.val
        (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z))) := by
      rw [hz, hq, Homeomorph.apply_symm_apply]
    obtain ⟨z', C, hC, hz', hcz⟩ := normalized_values_shift w e D multiplier offset hD hμ hval' u h z
    have hτ : Point.map δ.hom (Point.map τ y) =
        theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z'))) := by
      rw [point_map_translate, hz', QuotientAddGroup.mk_add]
      have hy' := congrArg (Point.map δ.inv) hy
      rw [← Point.map_comp_apply, δ.hom_inv_id, Point.map_id] at hy'
      conv_lhs => rw [hy']
      exact hlabels x _
    obtain ⟨hn, hJn⟩ := hj.2.2 z
    obtain ⟨hn', hJn'⟩ := hj.2.2 z'
    have hvec : frame(b).values (w, z') = C • T (frame(b).values (w, z)) := by
      funext i
      rw [hcz, Pi.smul_apply, smul_eq_mul, hT]
      rfl
    have hscale (hv' : frame(b).values (w, z') ≠ 0) :
        vectorToProjectiveSpace (frame(b).values (w, z')) hv' =
          vectorToProjectiveSpace (T (frame(b).values (w, z))) (T.map_ne_zero_iff.mpr hn) := by
      revert hv'
      rw [hvec]
      intro hv'
      exact vectorToProjectiveSpace_smul _ (T.map_ne_zero_iff.mpr hn) _ hC
    apply Over.OverMorphism.ext
    change _ ≫ (τ.left ≫ δ.hom.left ≫ j) = _ ≫ ((δ.hom.left ≫ j) ≫ g.hom)
    have hyleft : y.left ≫ δ.hom.left =
        (theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))).left :=
      congrArg (fun x : ComplexPoint X[w.val] ↦ x.left) hy
    have hτleft : (y.left ≫ τ.left) ≫ δ.hom.left =
        (theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z')))).left :=
      congrArg (fun x : ComplexPoint X[w.val] ↦ x.left) hτ
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      hτleft, hyleft, hJn', hJn, hPoints]
    exact hscale hn'
  have hjg : τ.left ≫ δ.hom.left ≫ j = (δ.hom.left ≫ j) ≫ g.hom :=
    congrArg (fun f : Over.mk A.f ⟶ Y ↦ f.left) hcomp
  rw [hP]
  change τ.left ≫ δ.hom.left ≫ j ≫ comparison.hom =
    (δ.hom.left ≫ j ≫ comparison.hom) ≫ ProjSpace.linMap ℂ frame(b).n M hM
  have hgComp : g.hom ≫ comparison.hom =
      comparison.hom ≫ ProjSpace.linMap ℂ frame(b).n M hM := by
    rw [← hLin]
    exact (Iso.hom_inv_id_assoc comparison _).symm
  calc
    _ = (τ.left ≫ δ.hom.left ≫ j) ≫ comparison.hom := by simp only [Category.assoc]
    _ = ((δ.hom.left ≫ j) ≫ g.hom) ≫ comparison.hom :=
      congrArg (· ≫ comparison.hom) hjg
    _ = (δ.hom.left ≫ j) ≫ (g.hom ≫ comparison.hom) := Category.assoc _ _ _
    _ = _ := by rw [hgComp] <;> simp only [Category.assoc]


#print axioms g34ThetaPts_of_retainedFrame_aux

open Scheme.Modules in
private def pullbackGlobalSectionsOverBase {Y Z : Scheme.{0}}
    {f : Y ⟶ CSpec} {g : Z ⟶ CSpec} (p : Z ⟶ Y) (hp : p ≫ f = g) (M : Y.Modules) :
    sectionModuleOverBase f M ⊤ →ₗ[ℂ] sectionModuleOverBase g ((Scheme.Modules.pullback p).obj M) ⊤ where
  toFun s := pullbackLocalSection p s
  map_add' := pullbackLocalSection_add p
  map_smul' c s := by
    let c₀ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c
    let s₀ : Γ(M, ⊤) := s
    let unit := (pullbackPushforwardAdjunction p).unit.app M
    let unitSections : Γ(M, ⊤) →+ Γ((Scheme.Modules.pullback p).obj M, ⊤) := (unit.app ⊤).hom
    change unitSections (f.appLE ⊤ ⊤ le_top c₀ • s₀) = g.appLE ⊤ ⊤ le_top c₀ • unitSections s₀
    have hcoeff : p.app ⊤ (f.appLE ⊤ ⊤ le_top c₀) = g.appLE ⊤ ⊤ le_top c₀ := by
      have hf : f.appLE ⊤ ⊤ le_top = f.appTop := Scheme.Hom.appLE_eq_app f
      have hg : g.appLE ⊤ ⊤ le_top = g.appTop := Scheme.Hom.appLE_eq_app g
      calc
        _ = p.appTop (f.appTop c₀) :=
          congrArg (fun k : Γ(CSpec, ⊤) ⟶ Γ(Y, ⊤) ↦ p.appTop (k c₀)) hf
        _ = g.appTop c₀ := congrArg (fun k : Z ⟶ CSpec ↦ k.appTop c₀) hp
        _ = _ := congrArg (fun k : Γ(CSpec, ⊤) ⟶ Γ(Z, ⊤) ↦ k c₀) hg.symm
    exact (Hom.app_smul unit (f.appLE ⊤ ⊤ le_top c₀) s₀).trans
      (congrArg (fun a : Γ(Z, ⊤) ↦ a • unitSections s₀) hcoeff)

private theorem graphThetaCoordinates_onto (m : PeriodBase) :
    Function.Surjective (graphThetaCoordinates m) := by
  intro q
  let coord := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ filtration m)
  obtain ⟨v, hv⟩ := (filtration m).mkQ_surjective (coord.symm q)
  let z := graphQuotientCoordinates m v
  have hz : (filtration m).mkQ (graphQuotientLift z) = (filtration m).mkQ v :=
    ((Submodule.Quotient.eq (filtration m)).mpr (graphQuotientCoordinates_remainder_mem m v)).symm
  exact ⟨z, (congrArg coord (hz.trans hv)).trans (coord.apply_symm_apply q)⟩

set_option maxHeartbeats 400000 in
open Scheme.Modules G34O1Theta HodgeLean.Foundations.Library.Families.ThetaAmpleComparison in
private theorem retainedSection_linearCombination_injective {b : PeriodBase} {n : ℕ}
    (w : frame(b).domain) (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
    (δ : Over.mk A.f ≅ X[w.val]) (P : A.pol.ProjPresentation A.f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    Function.Injective (Fintype.linearCombination ℂ (M := sectionModuleOverBase A.f A.pol ⊤) P.σ) := by
  classical
  obtain ⟨u, form, C, lift, _, hsections⟩ := g34RetainedSections_analytify_eq_graphBasis w A δ P hP
  let B := frame(b).basis w
  let V := sectionModuleOverBase A.f A.pol ⊤
  let σ : Fin (frame(b).n + 1) → V := P.σ
  let combination := Fintype.linearCombination ℂ (M := V) σ
  let eval (z : Cover) : V →ₗ[ℂ] ℂ :=
    (LinearMap.proj (lift z)).comp ((Submodule.subtype _).comp
      ((sectionMapOfFactor u form 3 0 C).comp
        (pullbackGlobalSectionsOverBase δ.inv.left (Over.w δ.inv) A.pol)))
  let graphEval (z : Cover) : b5_sections Λ (filtration w.val)
      (graphPolarization_weightOne w.val) Q 3 →ₗ[ℂ] ℂ :=
    (LinearMap.proj (graphThetaCoordinates w.val z)).comp (Submodule.subtype _)
  have hval (i : Fin (frame(b).n + 1)) (z : Cover) :
      eval z (σ i) = graphEval z (B i) := hsections i z
  have hsum (c : Fin (frame(b).n + 1) → ℂ) (z : Cover) :
      eval z (combination c) = graphEval z (B.equivFun.symm c) := by
    calc
      _ = ∑ i, eval z (c i • σ i) := map_sum (eval z) _ _
      _ = ∑ i, graphEval z (c i • B i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [(eval z).map_smul, (graphEval z).map_smul, hval]
      _ = graphEval z (∑ i, c i • B i) := (map_sum (graphEval z) _ _).symm
      _ = _ := congrArg (graphEval z) (B.equivFun_symm_apply c).symm
  intro c d h
  apply B.equivFun.symm.injective
  apply Subtype.ext
  funext q
  obtain ⟨z, rfl⟩ := graphThetaCoordinates_onto w.val q
  change graphEval z (B.equivFun.symm c) = graphEval z (B.equivFun.symm d)
  exact (hsum c z).symm.trans ((congrArg (eval z) h).trans (hsum d z))

open Scheme.Modules in
private theorem sectionBasis_coefficients_bijective {Y : Scheme.{0}} (f : Y ⟶ CSpec)
    (M : Y.Modules) {m : ℕ} (σ : Fin m → Γ(M, ⊤)) (hσ : IsSectionBasis f M σ) :
    Function.Bijective (Fintype.linearCombination ℂ (M := sectionModuleOverBase f M ⊤) σ) :=
  hσ

open Scheme.Modules in
private theorem retainedSection_linearCombination_bijective {b : PeriodBase} {n : ℕ}
    (D : MarkedFibres n) (w : frame(b).domain) (e : Fin (frame(b).n + 1) ≃ H)
    (δ : Over.mk (D.obj w.val).f ≅ X[w.val])
    (P : (D.obj w.val).pol.ProjPresentation (D.obj w.val).f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let A := D.obj w.val
    Function.Bijective (Fintype.linearCombination ℂ (M := sectionModuleOverBase A.f A.pol ⊤) P.σ) := by
  classical
  let A := D.obj w.val
  let V := sectionModuleOverBase A.f A.pol ⊤
  let original := Fintype.linearCombination ℂ (M := V) A.frame.σ
  have hOriginal : Function.Bijective original :=
    sectionBasis_coefficients_bijective A.f A.pol A.frame.σ A.frame_basis
  letI : FiniteDimensional ℂ V := FiniteDimensional.of_surjective original hOriginal.surjective
  have hdim : Module.finrank ℂ (Fin (frame(b).n + 1) → ℂ) = Module.finrank ℂ V := by
    rw [← (LinearEquiv.ofBijective original hOriginal).finrank_eq]
    simpa only [Module.finrank_fintype_fun_eq_card] using Fintype.card_congr (e.trans g34FrameIndex.symm)
  have hinj := retainedSection_linearCombination_injective w A.toPolarisedAbelianScheme δ P hP
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

set_option maxHeartbeats 400000 in
/-- Proofs for `g34SchrodingerFrame_of_retainedFrame`. Apply
`g34RetainedSections_analytify_eq_graphBasis` to `P` and use O1.3
(`g34ThetaPts_of_retainedFrame_aux`) for the action on its sections. -/
theorem g34SchrodingerFrame_of_retainedFrame_aux
    {b : PeriodBase} {n : ℕ} (D : MarkedFibres n) (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (δ : Over.mk (D.obj w.val).f ≅ X[w.val])
    (P : (D.obj w.val).pol.ProjPresentation (D.obj w.val).f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let A := D.obj w.val
    let t := 𝟙 CSpec
    ∃ F : Polarisation.SchrodingerFrame A.f A.L A.pol t g34Delta,
      ∀ i, F.σ (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol,
            (pullback.fst A.f t) ⁻¹ᵁ ⊤)) := by
  classical
  let A := D.obj w.val
  let t := 𝟙 CSpec
  let p := pullback.fst A.f t
  let s := pullback.snd A.f t
  let M := (Scheme.Modules.pullback p).obj A.pol
  let V := Scheme.Modules.sectionModuleOverBase A.f A.pol ⊤
  let combination := Fintype.linearCombination ℂ (M := V) P.σ
  let σ (i : Fin (frame(b).n + 1)) : Γ(M, ⊤) := Scheme.Modules.pullbackLocalSection p (P.σ i)
  let pb := pullbackGlobalSectionsOverBase p (f := A.f) (g := s)
    (by rw [pullback.condition, Category.comp_id]) A.pol
  haveI : IsIso p := inferInstanceAs (IsIso (pullback.fst A.f (𝟙 _)))
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app A.pol) :=
    Scheme.Modules.CechSchemeIsoTransport.isIso_pullbackUnit_of_iso (asIso p) A.pol
  have hpb : Function.Bijective pb :=
    ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app A.pol).app ⊤)
  have hcoeff (a : ℂ) : s.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a) =
      Polarisation.baseScalar A.f t a :=
    congrArg (fun k : Γ(CSpec, ⊤) ⟶ Γ(Limits.pullback A.f t, ⊤) ↦
      k ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a)) (Scheme.Hom.appLE_eq_app s)
  have hsum (c : H → ℂ) :
      pb (combination (c ∘ e)) =
      (∑ h, Polarisation.baseScalar A.f t (c h) • σ (e.symm h) : Γ(M, ⊤)) := by
    calc
      _ = ∑ i, pb (c (e i) • (show V from P.σ i)) := map_sum pb _ _
      _ = _ := Fintype.sum_equiv e _ _ fun i ↦ by
        rw [pb.map_smul, Equiv.symm_apply_apply]
        exact congrArg (fun a : Γ(Limits.pullback A.f t, ⊤) ↦ a • σ i) (hcoeff (c (e i)))
  have hbasis : Function.Bijective (fun c : H → ℂ ↦
      ∑ h, Polarisation.baseScalar A.f t (c h) • σ (e.symm h)) := by
    have h : Function.Bijective (fun c : H → ℂ ↦ (show Γ(M, ⊤) from pb (combination (c ∘ e)))) :=
      hpb.comp ((retainedSection_linearCombination_bijective D w e δ P hP).comp
        (Equiv.arrowCongr e.symm (Equiv.refl ℂ)).bijective)
    have hfun : (fun c : H → ℂ ↦ (show Γ(M, ⊤) from pb (combination (c ∘ e)))) =
        fun c ↦ ∑ h, Polarisation.baseScalar A.f t (c h) • σ (e.symm h) := funext hsum
    exact hfun ▸ h
  obtain ⟨labels, hlabels⟩ := g34ThetaPts_of_retainedFrame_aux w e hTheta A.toPolarisedAbelianScheme δ P hP
  choose lifts hlifts using hlabels
  refine ⟨{ σ := fun h ↦ σ (e.symm h)
            basis := hbasis
            lift := fun h ↦ lifts (labels.symm (h, 0))
            dualLift := fun χ ↦ lifts (labels.symm (0, χ))
            lift_act := ?_
            dualLift_act := ?_ }, fun i ↦ congrArg σ (e.symm_apply_apply i)⟩
  · intro h k
    have hone : Polarisation.baseScalar A.f (𝟙 CSpec) (1 : ℂ) = 1 :=
      map_one (Polarisation.baseScalarHom A.f t)
    have hact : (lifts (labels.symm (h, 0))).act (σ (e.symm k)) =
        (1 : Γ(Limits.pullback A.f t, ⊤)) • σ (e.symm (h + k)) := by
      simpa only [Equiv.apply_symm_apply, AddChar.zero_apply, hone] using
        (hlifts (labels.symm (h, 0))).2 (e.symm k)
    exact hact.trans (one_smul (Γ(Limits.pullback A.f t, ⊤)) (σ (e.symm (h + k))))
  · intro χ k
    simpa only [Equiv.apply_symm_apply, zero_add] using
      (hlifts (labels.symm (0, χ))).2 (e.symm k)

#print axioms g34SchrodingerFrame_of_retainedFrame_aux

/-- Proofs for `cTrimThetaAdapted_of_retainedFrames`. Obtain
`⟨e, hTheta⟩` once from `(graphCubeFrameAt b).thetaPresentation`
and use that index for O1.4 at every `w`. -/
theorem cTrimThetaAdapted_of_retainedFrames_aux
    {b : PeriodBase} {n : ℕ} (D : MarkedFibres n)
    (W₀ : TopologicalSpace.Opens frame(b).domain)
    (F : W₀ → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hPolarised : ∀ w, (F w).toPolarisedAbelianScheme =
      (D.obj w.val.val).toPolarisedAbelianScheme)
    (δ : ∀ w, Over.mk (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).f ≅ X[w.val.val])
    (hFrame : ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).frame.toProj =
      (δ w).hom.left ≫ retainedCubicImmersion w.val) :
    ∃ e : Fin (frame(b).n + 1) ≃ H, GraphCubeThetaPresentation frame(b).values frame(b).basis e ∧
      ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).IsThetaAdapted g34Delta e := by
  obtain ⟨e, hTheta⟩ := (graphCubeFrameAt b).thetaPresentation
  refine ⟨e, hTheta, ?_⟩
  intro w
  let hasSchrodingerFrame (d : ℕ) (A : PolarisedAbelianScheme 8 d n ℂ) : Prop :=
    ∀ (iso : Over.mk A.f ≅ X[w.val.val]) (P : A.pol.ProjPresentation A.f frame(b).n),
      P.toProj = iso.hom.left ≫ retainedCubicImmersion w.val →
      ∃ T : Polarisation.SchrodingerFrame A.f A.L A.pol (𝟙 CSpec) g34Delta,
        ∀ i, T.σ (e i) =
          (Scheme.Modules.pullbackLocalSection (pullback.fst A.f (𝟙 CSpec)) (P.σ i) :
            Γ((Scheme.Modules.pullback (pullback.fst A.f (𝟙 CSpec))).obj A.pol,
              (pullback.fst A.f (𝟙 CSpec)) ⁻¹ᵁ ⊤))
  have hMarked : hasSchrodingerFrame (g34N + 1) (F w).toPolarisedAbelianScheme := by
    rw [hPolarised w]
    exact g34SchrodingerFrame_of_retainedFrame_aux D w.val e hTheta
  have hAtRank {N : ℕ} (hN : N = g34N) :
      hasSchrodingerFrame (N + 1) (g34_atChartRank hN (F w)).toPolarisedAbelianScheme := by
    subst N
    exact hMarked
  exact hAtRank (g34_graphCubeFrameAt_rank b) (δ w)
    (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).frame (hFrame w)

end HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs
