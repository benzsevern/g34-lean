module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aChart

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

section Bundle
variable {E S : Scheme.{0}} {pS : S ⟶ Spec (CommRingCat.of ℂ)} {π : E ⟶ S} {r : ℕ}

def a3b4b_localSection (π : E ⟶ S) (U : S.affineOpens)
    (coord : (π ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ))) (m : Fin r) :
        Γ(E, (π ⁻¹ᵁ U.1).ι ''ᵁ ⊤) :=
  ((π ⁻¹ᵁ U.1).ι.appIso ⊤).inv
    (coord.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X m)))

def a3b4b_localFibreCoord (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S) (U : S.affineOpens)
    (coord : (π ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ)))
    (z : ComplexPoint (Over.mk (π ≫ pS))) : Fin r → ℂ :=
  fun m => Point.evaluate ((π ⁻¹ᵁ U.1).ι ''ᵁ ⊤) (a3b4b_localSection π U coord m) z

theorem a3b4b_local_isHomeomorph [LocallyOfFiniteType pS] (U : S.affineOpens)
    (coord : (π ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ)))
    (hP : IsPullback (π ∣_ U.1) coord (U.1.ι ≫ pS)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ))))) :
    IsHomeomorph (fun z : {z : ComplexPoint (Over.mk (π ≫ pS)) //
        z ∈ Point.overOpen (R := ℂ) (X := Over.mk (π ≫ pS)) (π ⁻¹ᵁ U.1)} =>
      (a3b4a_bundleProj pS π U.1 z, a3b4b_localFibreCoord pS π U coord z.1)) := by
  have ha : π ∣_ U.1 ≫ U.1.ι ≫ pS = (π ⁻¹ᵁ U.1).ι ≫ π ≫ pS := by
    rw [morphismRestrict_ι_assoc]
  have h2 := a3b4a_isHomeomorph_pair' hP ha (hP.w.symm.trans ha)
  let H1 := ComplexPoint.openHomeomorph (Over.mk (π ≫ pS)) (π ⁻¹ᵁ U.1)
  let H3 := ComplexPoint.openHomeomorph (Over.mk pS) U.1
  let H4 := (ComplexPoint.affineSpecHomeomorph (MvPolynomial (Fin r) ℂ)).trans
    (ComplexAlgHom.mvPolynomialAlgHomHomeomorph r)
  have h := (H3.prodCongr H4).isHomeomorph.comp (h2.comp H1.symm.isHomeomorph)
  convert h using 1
  funext z
  obtain ⟨z', rfl⟩ := H1.surjective z
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change Point.map _ (Point.map _ z') = Point.map _ (Point.map _ z')
    rw [← Point.map_comp_apply, ← Point.map_comp_apply]
    congr 1
    ext1
    simp
  · funext m
    change Point.evaluate _ _ (Point.map (ComplexPoint.openInclusion _ _) z') =
      ComplexPoint.affineSpecEquiv _ (Point.map _ z') (MvPolynomial.X m)
    rw [a3b4b_localSection, ComplexPoint.evaluate_openEquiv, ComplexPoint.affineSpecEquiv_apply,
      Point.evaluate_map]
    rfl

end Bundle

section Chart

open HodgeLean.Foundations.Analytic in

theorem a3b4b_flatteningChart_local
    {E S : Scheme.{0}} (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S)
    [LocallyOfFiniteType pS] [QuasiCompact pS] [IsSeparated pS]
    [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
    {r : ℕ} (U : S.affineOpens)
    (coord : (π ⁻¹ᵁ U.1).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) ℂ)))
    (hP : IsPullback (π ∣_ U.1) coord (U.1.ι ≫ pS)
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ))))) {a c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk pS)) ((Fin a → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart pS e) (x : ComplexPoint (Over.mk pS)) (hx : x ∈ e.source)
    (hi : x.underlying ∈ U.1) :
    ∃ (W : Set (ComplexPoint (Over.mk pS)))
      (E' : OpenPartialHomeomorph (ComplexPoint (Over.mk (π ≫ pS)))
        ((Fin (a + r) → ℂ) × (Fin c → ℂ))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ e.source ∧ a3b4_IsHolChart (π ≫ pS) E' ∧
        (∀ z : ComplexPoint (Over.mk (π ≫ pS)), a3b4_anMap (q' := pS) π rfl z ∈ W →
          z ∈ E'.source ∧ (E' z).2 = (e (a3b4_anMap (q' := pS) π rfl z)).2) ∧
        ∀ z ∈ E'.source, a3b4_anMap (q' := pS) π rfl z ∈ W := by
  have : LocallyOfFiniteType (Over.mk pS).hom := ‹LocallyOfFiniteType pS›
  have : QuasiCompact (Over.mk pS).hom := ‹QuasiCompact pS›
  have : IsSeparated (Over.mk pS).hom := ‹IsSeparated pS›
  have : LocallyOfFiniteType (Over.mk (π ≫ pS)).hom :=
    (inferInstance : LocallyOfFiniteType (π ≫ pS))
  have : QuasiCompact (Over.mk (π ≫ pS)).hom := (inferInstance : QuasiCompact (π ≫ pS))
  have : IsSeparated (Over.mk (π ≫ pS)).hom := (inferInstance : IsSeparated (π ≫ pS))
  have hΘ := a3b4b_local_isHomeomorph (pS := pS) (π := π) U coord hP
  let Θ := hΘ.homeomorph
  let Ov := a3b4a_overOpens (X := Over.mk (π ≫ pS)) (π ⁻¹ᵁ U.1)
  let F : Ov → ComplexPoint (Over.mk pS) × (Fin r → ℂ) := fun z => ((Θ z).1.1, (Θ z).2)
  have hF : Topology.IsOpenEmbedding F :=
    ((IsOpen.isOpenEmbedding_subtypeVal (a3b4a_overOpens (X := Over.mk pS) U.1).2).prodMap
      Topology.IsOpenEmbedding.id).comp Θ.isOpenEmbedding
  have hne : Nonempty Ov := ⟨Θ.symm (⟨x, hi⟩, 0)⟩
  let πc := (Over.homMk π rfl : Over.mk (π ≫ pS) ⟶ Over.mk pS)
  let τ := a3b4b_localFibreCoord pS π U coord
  have hFv : ∀ z (hz : z ∈ Ov), F ⟨z, hz⟩ = (Point.map πc z, τ z) := fun z hz => rfl
  let e₂ := (e.prod (OpenPartialHomeomorph.refl (Fin r → ℂ))).trans
    (a3b4a_appendHomeomorph a c r).toOpenPartialHomeomorph
  let E' := a3b4a_chartOfEmbedding Ov hne F hF e₂
  have hsrc : ∀ z, z ∈ E'.source ↔ z ∈ Ov ∧ Point.map πc z ∈ e.source := by
    intro z
    rw [a3b4a_chartOfEmbedding_source]
    constructor
    · rintro ⟨hz, h⟩
      rw [hFv z hz] at h
      simp only [e₂, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
        Set.mem_prod] at h
      exact ⟨hz, h.1⟩
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      rw [hFv z hz]
      simp only [e₂, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
        Set.mem_prod, OpenPartialHomeomorph.refl_source, Set.mem_univ, and_true]
      exact h
  have hval : ∀ z (hz : z ∈ Ov),
      E' z = (Fin.append (e (Point.map πc z)).1 (τ z), (e (Point.map πc z)).2) := by
    intro z hz
    rw [a3b4a_chartOfEmbedding_apply _ _ _ _ _ hz, hFv z hz]
    rfl
  have hA : ∀ g : e.source → ℂ, (f4_analytification (Over.mk pS)).IsHolFun g →
      (f4_analytification (Over.mk (π ≫ pS))).IsHolFun
        (fun y : E'.source => g ⟨Point.map πc y, ((hsrc y).1 y.2).2⟩) := by
    intro g hg
    have h1 := (f4_map_isHom πc).2 e.source e.open_source g hg
    exact anb_isHolFun_restrict _ (fun y hy => ((hsrc y).1 hy).2) h1
  have hB : ∀ m, (f4_analytification (Over.mk (π ≫ pS))).IsHolFun
      (fun y : E'.source => τ y m) := by
    intro m
    have h1 := f4_isHolFun_evaluate (Over.mk (π ≫ pS)) ((π ⁻¹ᵁ U.1).ι ''ᵁ ⊤)
      (a3b4b_localSection π U coord m)
    refine anb_isHolFun_restrict _ (fun y hy => ?_) h1
    change y.underlying ∈ (π ⁻¹ᵁ U.1).ι ''ᵁ ⊤
    rw [Scheme.Opens.ι_image_top]
    exact ((hsrc y).1 hy).1
  refine ⟨e.source ∩ Point.overOpen U.1, E',
    e.open_source.inter (Point.isOpen_overOpen _), ⟨hx, hi⟩, Set.inter_subset_left, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun j => ?_⟩
    · have hfun : (fun y : E'.source => (E' y).1 j) =
          fun y : E'.source => Fin.append (e (Point.map πc y.1)).1 (τ y.1) j :=
        funext fun y => by rw [hval y ((hsrc y).1 y.2).1]
      rw [hfun]
      induction j using Fin.addCases with
      | left k =>
        simp only [Fin.append_left]
        exact hA (fun y => (e y).1 k) (he.1 k)
      | right m =>
        simp only [Fin.append_right]
        exact hB m
    · have hfun : (fun y : E'.source => (E' y).2 j) =
          fun y : E'.source => (e (Point.map πc y.1)).2 j :=
        funext fun y => by rw [hval y ((hsrc y).1 y.2).1]
      rw [hfun]
      exact hA (fun y => (e y).2 j) (he.2 j)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hzO : z ∈ Ov := hz.2
    refine ⟨(hsrc z).2 ⟨hzO, hz.1⟩, ?_⟩
    rw [hval z hzO]
    rfl
  ·
    obtain ⟨hzO, hze⟩ := (hsrc z).1 hz
    exact ⟨hze, hzO⟩

end Chart

end HodgeLean.Adapters
