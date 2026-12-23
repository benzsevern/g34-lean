module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianDefs
import HodgeLean.Foundations.Algebraic.GrassmannianSheafUnivProp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec coefficientSpecMap)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicGrassmannianProofs

private theorem monomialBasis_apply {N d k s : ℕ}
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) (u : Fin k ⊕ Fin s) :
    retainedDegreeMonomialBasis order u = retainedCubicMonomialForm (order u) := by
  classical
  apply Subtype.ext
  let S : Set (Fin (N + 1) →₀ ℕ) := {ν | ν.degree = d}
  let e := LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
    (Fin (N + 1)) ℂ d)
  change (e.symm ((AddMonoidAlgebra.supportedEquivFinsupp S).symm
    ((Finsupp.domLCongr (R := ℂ) order.symm).symm (Finsupp.single u 1)))).val = _
  rw [Finsupp.domLCongr_symm, Equiv.symm_symm, Finsupp.domLCongr_single]
  change AddMonoidAlgebra.ofCoeff
    ((Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) S).symm
      (Finsupp.single (order u) (1 : ℂ))).val = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

private theorem projection_eval {N d k s : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) (B : Fin s → Fin k → R)
    (q : R →ₐ[ℂ] ℂ) (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d) (l : Fin k) :
    q (retainedDegreeProjection order B f l) =
      retainedDegreeProjection order (fun j a ↦ q (B j a)) f l := by
  have he : q.toLinearMap.comp ((LinearMap.proj l).comp (retainedDegreeProjection order B)) =
      (LinearMap.proj l).comp (retainedDegreeProjection order (fun j a ↦ q (B j a))) := by
    apply (retainedDegreeMonomialBasis order).ext
    intro u
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
      retainedDegreeProjection, Module.Basis.constr_basis]
    cases u with
    | inl a =>
      simp only [Sum.elim_inl, Pi.single_apply]
      split <;> simp only [map_zero, map_one]
    | inr j => rfl
  exact LinearMap.congr_fun he f

private theorem splitDegreeMatrix {N d k s : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N d) (B : Fin s → Fin k → R) :
    Epi (f5sheaf_matHom (retainedDegreeQuotientMatrix order B)) := by
  let β := retainedDegreeMonomialBasis order
  let e := degreeCoordinates N d
  let Q := retainedDegreeProjection order B
  let ρ : R →+* Γ((coefficientSpec R).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  let Z : Matrix (Fin (projectiveDegreeRank N d)) (Fin k) Γ((coefficientSpec R).left, ⊤) :=
    fun u j ↦ ρ (algebraMap ℂ R (e (β (Sum.inl j)) u))
  have hRight : retainedDegreeQuotientMatrix order B * Z = 1 := by
    ext l j
    rw [Matrix.mul_apply]
    let v := e (β (Sum.inl j))
    change (∑ u, ρ (Q (e.symm (Pi.single u 1)) l) * ρ (algebraMap ℂ R (v u))) =
      (1 : Matrix _ _ _) l j
    have hv : (∑ u, v u • Pi.single u (1 : ℂ)) = v := by
      simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun ℂ _).sum_repr v
    have hcol : (∑ u, v u • Q (e.symm (Pi.single u 1))) = Pi.single j 1 := by
      calc
        _ = Q (e.symm (∑ u, v u • Pi.single u 1)) := by simp only [map_sum, map_smul]
        _ = _ := by
          rw [hv, show e.symm v = β (Sum.inl j) from e.symm_apply_apply _]
          exact β.constr_basis ℂ _ (Sum.inl j)
    calc
      _ = ρ (∑ u, v u • Q (e.symm (Pi.single u 1)) l) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [Algebra.smul_def, map_mul, mul_comm]
      _ = ρ (Pi.single (M := fun _ ↦ R) j 1 l) := congrArg ρ (by
        simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun hcol l)
      _ = _ := by
        by_cases hl : l = j
        · subst l
          rw [Pi.single_eq_same, map_one, Matrix.one_apply_eq]
        · rw [Pi.single_eq_of_ne hl, map_zero, Matrix.one_apply_ne hl]
  exact f5sheaf_epi_matHom_of_mul_eq_one _ Z hRight

theorem retainedCubic_exists_degreeGrassmannian_aux
    {b : wtr_Domain 4} {d k s : ℕ} (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (sample : Fin k → ((Fin 4 ⊕ Fin 4) → ℂ))
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
    (B : Fin s → Fin k → R₀)
    (hdet : ∀ w : W₀, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0)
    (hker : ∀ w : W₀, (retainedCubicSampleEval sample w.val).ker =
      (retainedCubicRestriction w.val d).ker)
    (hB : ∀ (w : W₀) a j,
      (∑ l, retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val a l * q₀ w (B j l)) =
        retainedCubicSampleEval sample w.val (retainedCubicMonomialForm (order (Sum.inr j))) a) :
    ∃ i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (graphCubeFrameAt b).n d k,
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient i)
        (f5sheaf_matHom (retainedDegreeQuotientMatrix order B)) ∧
      ∀ w : W₀,
        f5sheaf_QuotIso (grassmannianLocusSectionQuotient (coefficientSpecMap (q₀ w) ≫ i))
          (f5sheaf_matHom (retainedDegreeQuotientMatrix order (fun j l ↦ q₀ w (B j l)))) ∧
        (retainedDegreeProjection order (fun j l ↦ q₀ w (B j l))).ker =
          (retainedCubicRestriction w.val d).ker := by
  classical
  let _ := splitDegreeMatrix order B
  have hFree : f5_IsLocallyFreeOfRank k (f5sheaf_free (coefficientSpec R₀).left (Fin k)) :=
    fun x ↦ ⟨⊤, by trivial, ⟨(f5sheaf_restrictFreeIso _ _).symm⟩⟩
  let G := projectiveDegreeGrassmannian (graphCubeFrameAt b).n d k
  obtain ⟨g, hg⟩ := f5sheaf_exists_hom_quotIso (f5sheaf_matHom (retainedDegreeQuotientMatrix order B)) hFree
  let i : coefficientSpec R₀ ⟶ G := Over.homMk
    (pullback.lift (coefficientSpec R₀).hom g (specZIsTerminal.hom_ext _ _)) (pullback.lift_fst _ _ _)
  have hi : i.left ≫ pullback.snd f5_complexStructure
      (f5_grassmannian k (projectiveDegreeRank (graphCubeFrameAt b).n d)).hom = g :=
    pullback.lift_snd _ _ _
  have hQ : f5sheaf_QuotIso (grassmannianLocusSectionQuotient i)
      (f5sheaf_matHom (retainedDegreeQuotientMatrix order B)) := by
    unfold grassmannianLocusSectionQuotient
    rwa [hi]
  refine ⟨i, hQ, fun w ↦ ⟨?_, ?_⟩⟩
  · let f := coefficientSpecMap (q₀ w)
    let γ : G.left ⟶ (f5_grassmannian k (projectiveDegreeRank (graphCubeFrameAt b).n d)).left :=
      pullback.snd f5_complexStructure (f5_grassmannian k (projectiveDegreeRank (graphCubeFrameAt b).n d)).hom
    have hcomp : f5sheaf_QuotIso (grassmannianLocusSectionQuotient (f ≫ i))
        (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)) := by
      change f5sheaf_QuotIso (f5sheaf_pb ((f.left ≫ i.left) ≫ γ) _)
        (f5sheaf_pb f.left (f5sheaf_pb (i.left ≫ γ) _))
      rw [Category.assoc]
      exact f5sheaf_pb_comp f.left (i.left ≫ γ) _
    have hEval : f5sheaf_matPullback f.left (retainedDegreeQuotientMatrix order B) =
        retainedDegreeQuotientMatrix order (fun j l ↦ q₀ w (B j l)) := by
      ext l j
      change ((Scheme.ΓSpecIso (CommRingCat.of R₀)).inv ≫
        (Spec.map (CommRingCat.ofHom (q₀ w).toRingHom)).appTop) _ = (Scheme.ΓSpecIso ↧ℂ).inv _
      rw [← Scheme.ΓSpecIso_inv_naturality]
      exact congrArg (Scheme.ΓSpecIso ↧ℂ).inv (projection_eval order B (q₀ w) _ l)
    rw [← hEval]
    exact hcomp.trans ((hQ.pb f.left).trans (f5sheaf_pb_matHom f.left _))
  · let M := retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val
    let P := retainedDegreeProjection order (fun j l ↦ q₀ w (B j l))
    have hfactor : M.mulVecLin.comp P = retainedCubicSampleEval sample w.val := by
      apply (retainedDegreeMonomialBasis order).ext
      intro u
      rw [LinearMap.comp_apply]
      change M.mulVec (retainedDegreeProjection order _ (retainedDegreeMonomialBasis order u)) =
        retainedCubicSampleEval sample w.val (retainedDegreeMonomialBasis order u)
      simp only [retainedDegreeProjection, Module.Basis.constr_basis]
      rw [monomialBasis_apply]
      cases u with
      | inl l => exact Matrix.mulVec_single_one M l
      | inr j => exact funext fun a ↦ hB w a j
    rw [← hker w, ← hfactor]
    exact (LinearMap.ker_comp_of_ker_eq_bot P
      (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero (hdet w)))).symm

#print axioms retainedCubic_exists_degreeGrassmannian_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicGrassmannianProofs
