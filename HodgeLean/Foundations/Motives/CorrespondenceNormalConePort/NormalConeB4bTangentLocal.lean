module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bSym
public import HodgeLean.Adapters.NormalConeB2Glue

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_isPushout_mvPolynomial {k R : Type u} [Field k] [CommRing R] (φ : k →+* R)
    (r : ℕ) :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin r) k)))
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin r) R))
      (CommRingCat.ofHom (MvPolynomial.map φ)) := by
  let _ : Algebra k R := φ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin r) k) (MvPolynomial (Fin r) R) :=
    MvPolynomial.algebraMvPolynomial
  have h := CommRingCat.isPushout_of_isPushout k R (MvPolynomial (Fin r) k)
    (MvPolynomial (Fin r) R)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl rfl rfl ?_
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
    rfl
  · intro i
    simp

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_tangent_isPullback {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) (H : (a3b3_tangentDiagramMap p).Coequifibered)
    (U : Y.affineOpens) {r : ℕ}
    (b : letI := (a3b2_fieldMap k Y p U.1).toAlgebra
      Module.Basis (Fin r) Γ(Y, U.1) Ω[Γ(Y, U.1)⁄k]) :
    ∃ coord : ((a3b3_tangentBundleProj p H) ⁻¹ᵁ U.1).toScheme ⟶
        Spec (CommRingCat.of (MvPolynomial (Fin r) k)),
      IsPullback (a3b3_tangentBundleProj p H ∣_ U.1) coord (U.1.ι ≫ p)
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin r) k)))) := by
  let := (a3b2_fieldMap k Y p U.1).toAlgebra
  let d := Scheme.AffineZariskiSite.relativeGluingData H
  let U' : Y.AffineZariskiSite := ⟨U.1, U.2⟩
  have : (d.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  have h1 := d.isPullback_natTrans_ι_toBase U'
  have h2 := isPullback_morphismRestrict d.toBase U.1
  have hnat : d.natTrans.app U' = Spec.map (CommRingCat.ofHom (a3b4b_tangentScalar k Γ(Y, U.1))) ≫
      U.2.isoSpec.inv := by
    simp only [d, Scheme.AffineZariskiSite.relativeGluingData, NatTrans.comp_app,
      Functor.whiskerRight_app, Scheme.AffineZariskiSite.restrictIsoSpec_inv_app]
    rfl
  have P := isPullback_SpecMap_of_isPushout _ _ _ _
    (a3b4b_isPushout_mvPolynomial (a3b2_fieldMap k Y p U.1) r)
  let eR := (RingEquiv.ofBijective (a3b4b_tangentPoly k Γ(Y, U.1) b)
    (a3b4b_tangentPoly_bijective k Γ(Y, U.1) b)).symm.toCommRingCatIso
  have heR : CommRingCat.ofHom (a3b4b_tangentPoly k Γ(Y, U.1) b) ≫ eR.hom = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (RingEquiv.ofBijective (a3b4b_tangentPoly k Γ(Y, U.1) b)
      (a3b4b_tangentPoly_bijective k Γ(Y, U.1) b)).symm_apply_apply x
  have P1 : IsPullback (d.natTrans.app U') (Spec.map eR.inv ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (a3b2_fieldMap k Y p U.1)))) (U.1.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin r) k)))) := by
    refine P.of_iso (Scheme.Spec.mapIso eR.op) U.2.isoSpec.symm (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · change _ = Spec.map eR.hom ≫ _
      rw [Iso.symm_hom, hnat]
      have : Spec.map eR.hom ≫ Spec.map (CommRingCat.ofHom (a3b4b_tangentScalar k Γ(Y, U.1))) =
          Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        refine RingHom.ext fun a => ?_
        change eR.hom (a3b4b_tangentScalar k Γ(Y, U.1) a) = MvPolynomial.C a
        rw [← a3b4b_tangentPoly_C k Γ(Y, U.1) b a]
        exact (RingEquiv.ofBijective (a3b4b_tangentPoly k Γ(Y, U.1) b)
          (a3b4b_tangentPoly_bijective k Γ(Y, U.1) b)).symm_apply_apply _
      exact ((reassoc_of% this) _).symm
    · change _ ≫ 𝟙 _ = Spec.map eR.hom ≫ _
      have : Spec.map eR.hom ≫ Spec.map eR.inv = 𝟙 _ := by
        rw [← Spec.map_comp, eR.inv_hom_id, Spec.map_id]
      rw [Category.comp_id]
      exact ((reassoc_of% this) _).symm
    · change _ ≫ 𝟙 _ = U.2.isoSpec.inv ≫ U.1.ι ≫ p
      rw [Category.comp_id, ← a3b2_fromSpec_comp k p U.2]
      rfl
    · rfl
  let ψ := h1.isoIsPullback _ _ h2
  refine ⟨ψ.inv ≫ Spec.map eR.inv ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (a3b2_fieldMap k Y p U.1))), ?_⟩
  refine P1.of_iso ψ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom]
    exact (h1.isoIsPullback_hom_fst _ _ h2).symm
  · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rfl
  · rfl

theorem a3b4b_exists_free_differentials {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧ ∃ r : ℕ, Nonempty
      (letI := (a3b2_fieldMap k Y p U.1).toAlgebra;
        Module.Basis (Fin r) Γ(Y, U.1) Ω[Γ(Y, U.1)⁄k]) := by
  obtain ⟨U₀, -, V, hV, hyV, e, hss⟩ := Smooth.exists_isStandardSmooth p y
  have hU₀ : U₀ = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have : z = p y := Subsingleton.elim _ _
    rw [this]
    exact e hyV
  subst hU₀
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  let := (a3b2_fieldMap k Y p V).toAlgebra
  have h1 : (a3b2_fieldMap k Y p V).IsStandardSmooth := by
    have := RingHom.isStandardSmooth_respectsIso.right
      (e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv) _ hss
    exact this
  have : Algebra.IsStandardSmooth k Γ(Y, V) :=
    (RingHom.isStandardSmooth_algebraMap (R := k) (S := Γ(Y, V))).1 h1
  exact ⟨_, ⟨(Module.Free.chooseBasis Γ(Y, V) Ω[Γ(Y, V)⁄k]).reindex
    (Fintype.equivFin _)⟩⟩

theorem a3b4b_isPullback_restrict_iso {N T Y Z V : Scheme.{u}} (f : N ⟶ T) [IsIso f]
    (π : T ⟶ Y) (U : Y.Opens) (coord : (π ⁻¹ᵁ U).toScheme ⟶ Z) (g₁ : U.toScheme ⟶ V)
    (g₂ : Z ⟶ V) (hP : IsPullback (π ∣_ U) coord g₁ g₂) :
    ∃ coord' : ((f ≫ π) ⁻¹ᵁ U).toScheme ⟶ Z, IsPullback ((f ≫ π) ∣_ U) coord' g₁ g₂ := by
  rw [morphismRestrict_comp]
  refine ⟨(f ∣_ π ⁻¹ᵁ U) ≫ coord, ?_⟩
  refine hP.of_iso (asIso (f ∣_ π ⁻¹ᵁ U)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

end HodgeLean.Adapters
