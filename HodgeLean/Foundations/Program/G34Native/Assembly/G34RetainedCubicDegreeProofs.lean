module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDefs

import HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBound
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_pullback_id)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open HodgeLean.Papers
open HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicDegreeProofs

local notation "ComplexBase" =>
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))

set_option maxHeartbeats 400000 in
private theorem eventualRank_of_geometricPolynomial {N : ℕ}
    (J : (degreeProjectiveSpace N).left.IdealSheafData)
    (h : HasGeometricHilbertPolynomial (degreeProjectiveSpace N) ComplexBase
      (projectiveDegreeTwist N) retainedCubicPolynomial
      (J.comap (pullback.fst (degreeProjectiveSpace N).hom (ComplexBase).hom))) :
    ∃ B : ℕ, ∀ d ≥ B, (complexProjQuotientRank J d : ℚ) = retainedCubicPolynomial.eval (d : ℚ) := by
  let X := degreeProjectiveSpace N
  let r := pullback.fst X.hom (ComplexBase).hom
  let s := pullback.snd X.hom (ComplexBase).hom
  let H := J.comap r
  have hbase : (ComplexBase).hom = 𝟙 (Spec ↧ℂ) := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
  have : IsIso (ComplexBase).hom := hbase.symm ▸ (Iso.refl (Spec ↧ℂ)).isIso_hom
  have : IsIso r := inferInstanceAs (IsIso (pullback.fst X.hom (ComplexBase).hom))
  let e : H.subscheme ≅ J.subscheme := J.comapIso r ≪≫ asIso (pullback.snd r J.subschemeι)
  have he : e.hom ≫ J.subschemeι = H.subschemeι ≫ r := by
    change ((J.comapIso r).hom ≫ pullback.snd r J.subschemeι) ≫ J.subschemeι = _
    rw [Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  have hrs : r ≫ X.hom = s :=
    pullback.condition.trans ((congrArg (s ≫ ·) hbase).trans (Category.comp_id s))
  have hp : e.hom ≫ J.subschemeι ≫ X.hom = H.subschemeι ≫ s := by
    rw [← Category.assoc, he, Category.assoc, hrs]
  have h0 := h ℂ (ComplexBase).hom (𝟙 ComplexBase)
  change FibreHasHilbertPolynomial X (projectiveDegreeTwist N) retainedCubicPolynomial
    ℂ (ComplexBase).hom (H.comap (productMap X (𝟙 ComplexBase))) at h0
  rw [ideal_pullback_id] at h0
  obtain ⟨B, hB⟩ := h0
  refine ⟨B, fun d hd => ?_⟩
  let M := projectiveDegreeTwist N d
  let Mj := (Scheme.Modules.pullback J.subschemeι).obj M
  let Mh := (Scheme.Modules.pullback (H.subschemeι ≫ r)).obj M
  let et : (Scheme.Modules.pullback e.hom).obj Mj ≅ Mh :=
    (pullbackComp e.hom J.subschemeι).app M ≪≫ (pullbackCongr he).app M
  let v := (pushforwardComp J.subschemeι X.hom).app Mj ≪≫
    (pushforward (J.subschemeι ≫ X.hom)).mapIso
      (CechSchemeIsoTransport.isoPushforwardOfPullbackIso e Mj et) ≪≫
    (pushforwardComp e.hom (J.subschemeι ≫ X.hom)).app Mh ≪≫ (pushforwardCongr hp).app Mh
  let ev := (SheafOfModules.evaluation (Spec ↧ℂ).ringCatSheaf (Opposite.op ⊤)).mapIso
    ((sheafOfModulesEquivalence (Spec ↧ℂ)).functor.mapIso v)
  exact (congrArg (fun k : ℕ => (k : ℚ)) ev.toLinearEquiv.finrank_eq).trans (hB d hd).2

set_option maxHeartbeats 400000 in
theorem retainedCubic_exists_uniformDegree_aux
    {b : wtr_Domain 4} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (_hcenter : (⟨b, (graphCubeFrameAt b).center_mem⟩ : (graphCubeFrameAt b).domain) ∈ W)
    (hpoly : ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) ComplexBase
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val)) :
    ∃ d k : ℕ, 0 < d ∧ k = 3 ^ 8 * d ^ 8 ∧ ∀ w : W,
      let J := (retainedCubicImmersion w.val).ker
      let M := projectiveDegreeTwist (graphCubeFrameAt b).n d
      let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
      Function.Surjective (retainedCubicRestriction w.val d) ∧
      Function.Surjective (retainedCubicRestriction w.val (d + 1)) ∧
      complexProjQuotientRank J d = k ∧
      complexProjQuotientRank J (d + 1) = 3 ^ 8 * (d + 1) ^ 8 ∧
      Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app (kernel q)) := by
  obtain ⟨D, hD⟩ := complexProj_uniform_native_regularity (graphCubeFrameAt b).n retainedCubicPolynomial
  let d := max D 1
  have hd : D ≤ d := le_max_left D 1
  refine ⟨d, 3 ^ 8 * d ^ 8, zero_lt_one.trans_le (le_max_right D 1), rfl, fun w => ?_⟩
  let J := (retainedCubicImmersion w.val).ker
  have hJ := eventualRank_of_geometricPolynomial J (hpoly w)
  obtain ⟨I, hIJ, hreg⟩ := hD J hJ
  have hnext : D ≤ d + 1 := hd.trans (Nat.le_succ d)
  have restriction (m : ℕ) (hm : D ≤ m) :
      Function.Surjective (retainedCubicRestriction w.val m) :=
    (complexProj_quotient_vanishes_and_restriction_surjective hIJ D hreg m hm).2.comp
      (projectiveTwistSectionEquiv ℂ (graphCubeFrameAt b).n m).surjective
  have rank (m : ℕ) (hm : D ≤ m) : complexProjQuotientRank J m = 3 ^ 8 * m ^ 8 := by
    have h := (complexProj_degreeBoundAt_of_native_regularity retainedCubicPolynomial D
      J I hIJ hJ hreg m hm).2.2
    have heval : retainedCubicPolynomial.eval (m : ℚ) = ((3 ^ 8 * m ^ 8 : ℕ) : ℚ) := by
      simp only [retainedCubicPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact h.trans (by rw [heval, Nat.floor_natCast])
  exact ⟨restriction d hd, restriction (d + 1) hnext, rank d hd, rank (d + 1) hnext,
    complexProj_kernel_counit_epi_of_native_regularity hIJ D hreg d hd⟩

#print axioms eventualRank_of_geometricPolynomial
#print axioms retainedCubic_exists_uniformDegree_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicDegreeProofs
