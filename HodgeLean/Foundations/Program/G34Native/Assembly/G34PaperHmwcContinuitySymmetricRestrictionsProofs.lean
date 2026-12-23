module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

/-! # Symmetric affine restrictions of the marked HMWC family -/

public section

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuitySymmetricRestrictionsProofs

open G34PaperHmwcContinuity
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Curves.Picard.LineBundles

private theorem symmetric_of_lineIso {S : Type} [CommRing S] {Y : Scheme.{0}}
    {f : Y ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) {M N : Y.Modules}
    (e : M ≅ N) (h : Polarisation.IsSymmetric f L M) : Polarisation.IsSymmetric f L N := by
  intro y
  obtain ⟨V, hy, ⟨i⟩⟩ := h y
  let F := Scheme.Modules.pullback (f ⁻¹ᵁ V).ι
  exact ⟨V, hy, ⟨F.mapIso ((Scheme.Modules.pullback (Polarisation.negMor f L)).mapIso e.symm) ≪≫
    i ≪≫ F.mapIso e⟩⟩

set_option maxHeartbeats 400000 in
/-- Complex points whose ring maps kill the ideal lift continuously along the quotient. -/
private theorem continuousLift_through_affine_quotient
    {S : CommRingCat.{0}} (I : Ideal S) (s : Spec S ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] (q : C(V, ComplexPoint (Over.mk s)))
    (hI : ∀ v, I.map (Spec.preimage (q v).left).hom = ⊥) :
    let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
    ∃ q' : C(V, ComplexPoint (Over.mk (Spec.map φ ≫ s))),
      ∀ v, (q' v).left ≫ Spec.map φ = (q v).left := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let i : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk s := Over.homMk (Spec.map φ) rfl
  have hfactor (v : V) : ∃ qv : ComplexPoint (Over.mk (Spec.map φ ≫ s)),
      qv.left ≫ Spec.map φ = (q v).left := by
    let ρ := Spec.preimage (q v).left
    have hker : I ≤ RingHom.ker ρ.hom := (Ideal.map_eq_bot_iff_le_ker _).1 (hI v)
    let ρ' := CommRingCat.ofHom (Ideal.Quotient.lift I ρ.hom (fun a ha ↦ hker ha))
    have hcomp : φ ≫ ρ' = ρ := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a ↦ Ideal.Quotient.lift_mk I ρ.hom (fun b hb ↦ hker hb)
    have h : Spec.map ρ' ≫ Spec.map φ = (q v).left := by
      rw [← Spec.map_comp, hcomp, Spec.map_preimage]
    refine ⟨Over.homMk (Spec.map ρ') ?_, h⟩
    change Spec.map ρ' ≫ Spec.map φ ≫ s = 𝟙 _
    rw [← Category.assoc, h]
    exact (q v).w
  choose q' hq' using hfactor
  haveI : IsClosedImmersion i.left :=
    IsClosedImmersion.spec_of_surjective φ (Ideal.Quotient.mk_surjective (I := I))
  have hmap (v : V) : Point.map i (q' v) = q v := Over.OverMorphism.ext (hq' v)
  have hcont : Continuous q' := by
    apply (isEmbedding_map_of_closedImmersion i).continuous_iff.2
    exact q.continuous.congr fun v ↦ (hmap v).symm
  exact ⟨⟨q', hcont⟩, hq'⟩

set_option maxHeartbeats 400000 in
/-- Fibrewise symmetry cuts out a closed affine restriction carrying the same chart lift.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369
(checked against source for the moduli setting). -/
theorem exists_symmetricRestriction : SymmetricRestrictions := by
  intro n hn C U D hs
  obtain ⟨Z, j, hj, hjfp, hZ⟩ :=
    D.X.bundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback D.X.L
      ((Scheme.Modules.pullback (Polarisation.negMor D.X.f D.X.L)).obj D.X.pol) D.X.pol
      (Scheme.Modules.IsInvertible.pullback _ D.X.pol_isInvertible) D.X.pol_isInvertible
  letI : IsClosedImmersion j := hj
  letI : LocallyOfFinitePresentation j := hjfp
  obtain ⟨I, _, hI⟩ := WeilModuliU2LSteps.exists_ideal_fg_of_isClosedImmersion j
  have criterion (S' : Type) [CommRing S'] (ρ : D.S →+* S') {Y : Scheme.{0}}
      {f : Y ⟶ Spec (CommRingCat.of S')} (L : RelativeGroupLaw S' f) (g : Y ⟶ D.X.A)
      (hg : IsGroupPullback ρ D.X.L L g) :
      I.map ρ = ⊥ ↔ Polarisation.IsSymmetric f L ((Scheme.Modules.pullback g).obj D.X.pol) := by
    obtain ⟨hp, hmul⟩ := hg
    exact (hI S' ρ).symm.trans ((hZ S' ρ g hp).trans
      (WeilModuliU2LSteps.isSymmetric_iff_locIsoOnBase_of_isGroupPullback
        ρ D.X.L L ⟨hp, hmul⟩ D.X.pol).symm)
  have hvanishes (w : U) : I.map (Spec.preimage (D.q w).left).hom = ⊥ := by
    let ρ := Spec.preimage (D.q w).left
    have hρ : Spec.map (CommRingCat.ofHom ρ.hom) = (D.q w).left := by
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    have hg : IsGroupPullback ρ.hom D.X.L (C.obj w.val).L (D.fibre w) := by
      refine ⟨?_, ?_⟩
      · simpa only [hρ] using D.fibre_pullback w
      · intro T t x y
        exact (D.fibre_mul w t x y).trans (SatisfyingUniversalFamily.mul_val_congr D.X.L
          (congrArg (t ≫ ·) hρ.symm) _ _ _ _ rfl rfl)
    obtain ⟨e⟩ := D.line w
    exact (criterion ℂ ρ.hom (C.obj w.val).L (D.fibre w) hg).2
      (symmetric_of_lineIso (C.obj w.val).L e.symm (hs w))
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  obtain ⟨q', hq'⟩ := continuousLift_through_affine_quotient I D.s D.q hvanishes
  obtain ⟨D', ψ, e, he, hψ, hs', hchart, hlift, hpb⟩ :=
    exists_affineFamily_baseChange_of_surjective D φ (Ideal.Quotient.mk_surjective (I := I)) q' hq'
  have hψvanishes : I.map ψ.hom = ⊥ := by
    apply (Ideal.map_eq_bot_iff_le_ker _).2
    intro a ha
    change ψ.hom a = 0
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) a
    change e.hom.hom (ψ.hom a) = Ideal.Quotient.mk I a at h
    rw [h, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ha
  have hpullback := hpb
  obtain ⟨g, hg, hmul, _, ⟨eline⟩, _⟩ := hpullback
  have hsym := (criterion D'.S ψ.hom D'.X.L g ⟨hg, hmul⟩).1 hψvanishes
  exact ⟨⟨D', ψ, hψ, hs', hchart, hlift, hpb, symmetric_of_lineIso D'.X.L eline hsym⟩⟩

#print axioms exists_symmetricRestriction

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuitySymmetricRestrictionsProofs
