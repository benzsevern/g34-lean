module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRankFlatnessProofs
import HodgeLean.Foundations.Library.Hilbert.FittingRankWindowProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFollowups
import all HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksProofs
import HodgeLean.Foundations.Library.Hilbert.FixedHilbertZariskiSheafProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_pullback_comp)
open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningStratumFlatnessProofs

/-- The projection of the family on a closed subscheme of an open is flat when the original
section sheaves pull back to locally free sheaves from one degree on. Apply closed-immersion base
change on affine charts of the open, then test flatness on the induced cover of the subscheme.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005),
§3 Lemmas 3.1–3.2 and §4 Theorem 4.3, checked against source. -/
theorem flat_of_locallyFreeTail_on_stratum (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (V : S.left.Opens) (I : V.toScheme.IdealSheafData) (D : ℕ)
    (h : ∀ d ≥ D, IsEmpty I.subscheme ∨ ∃ r : ℕ, f5_IsLocallyFreeOfRank r
      ((Scheme.Modules.pullback (I.subschemeι ≫ V.ι)).obj (projectiveFlatteningSections n J d))) :
    let T := Over.mk (I.subschemeι ≫ V.ι ≫ S.hom)
    let g : T ⟶ S := Over.homMk (I.subschemeι ≫ V.ι) (Category.assoc _ _ _)
    Flat ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom) := by
  intro T g
  let X := degreeProjectiveSpace n
  let A := J.comap (productMap X g)
  let p := A.subschemeι ≫ pullback.snd X.hom T.hom
  let S₀ : Scheme := V.toScheme
  let i₀ : I.subscheme ⟶ S₀ := I.subschemeι
  let U : S₀.OpenCover := S₀.affineCover
  let W : I.subscheme.OpenCover := U.pullback₁ i₀
  let T' (j : W.I₀) := Over.mk (W.f j ≫ T.hom)
  let v (j : W.I₀) : T' j ⟶ T := Over.homMk (W.f j) rfl
  letI : IsZariskiLocalAtTarget (@Flat.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
  refine FixedHilbertZariskiSheafProofs.prop_of_isPullback_openCover (P := @Flat) p W
    (fun j => (A.comapIso (productMap X (v j))).hom ≫ pullback.snd _ _)
    (fun j => (A.comap (productMap X (v j))).subschemeι ≫ pullback.snd X.hom (T' j).hom)
    (fun j => ideal_parameter_square X (v j) A) ?_
  intro j
  let S' := Over.mk (U.f j ≫ V.ι ≫ S.hom)
  let i : S' ⟶ S := Over.homMk (U.f j ≫ V.ι) (Category.assoc _ _ _)
  let q := U.pullbackHom i₀ j
  have hq : q ≫ U.f j = W.f j ≫ I.subschemeι := U.pullbackHom_map i₀ j
  let g' : T' j ⟶ S' := Over.homMk q (by
    change q ≫ U.f j ≫ V.ι ≫ S.hom = W.f j ≫ I.subschemeι ≫ V.ι ≫ S.hom
    rw [← Category.assoc, hq, Category.assoc])
  letI : IsOpenImmersion (U.f j) := U.map_prop j
  letI : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (U.f j ≫ V.ι))
  letI : IsAffine S'.left := AlgebraicGeometry.isAffine_Spec _
  letI : IsLocallyNoetherian S'.left := isLocallyNoetherian_of_isOpenImmersion i.left
  letI : IsClosedImmersion g'.left := inferInstanceAs (IsClosedImmersion (pullback.snd i₀ (U.f j)))
  letI : IsAffine (T' j).left := isAffine_of_isAffineHom g'.left
  letI : IsLocallyNoetherian (T' j).left := LocallyOfFiniteType.isLocallyNoetherian g'.left
  have hcomp : g' ≫ i = v j ≫ g := by
    apply Over.OverMorphism.ext
    change q ≫ U.f j ≫ V.ι = W.f j ≫ I.subschemeι ≫ V.ι
    rw [← Category.assoc, hq, Category.assoc]
  let J' := J.comap (productMap X i)
  have he : J'.comap (productMap X g') = A.comap (productMap X (v j)) := by
    change (J.comap (productMap X i)).comap (productMap X g') =
      (J.comap (productMap X g)).comap (productMap X (v j))
    rw [← ideal_pullback_comp, ← ideal_pullback_comp, hcomp]
  rw [← he]
  rcases isEmpty_or_nonempty (T' j).left with hempty | hNonempty
  · apply Flat.of_stalkMap
    intro x
    exact (hempty.false (((J'.comap (productMap X g')).subschemeι ≫
      pullback.snd X.hom (T' j).hom) x)).elim
  obtain ⟨E, hE⟩ := projectiveFlattening_ambientBaseChangeEventually_of_stratum n J' g'
  apply ProjectiveFlatteningRankFlatnessProofs.affine_flat_of_locallyFreeTail n _ (max D E)
  intro d hd
  obtain hempty | ⟨r, hr⟩ := h d ((le_max_left D E).trans hd)
  · obtain ⟨x⟩ := hNonempty
    exact (hempty.false ((W.f j) x)).elim
  · let N := projectiveFlatteningSections n J d
    letI hIso := ProjectiveFlatteningRanksProofs.sectionComparison_isIso_of_ambient n J i d
      (ProjectiveFlatteningRanksProofs.ambientBaseChange_isIso_of_flat n d J i)
    letI hIso' := ProjectiveFlatteningRanksProofs.sectionComparison_isIso_of_ambient n J' g' d
      (hE d ((le_max_right D E).trans hd))
    let e : (Scheme.Modules.pullback (W.f j)).obj ((Scheme.Modules.pullback g.left).obj N) ≅
        projectiveFlatteningSections n (J'.comap (productMap X g')) d :=
      (pullbackComp (W.f j) g.left).app N ≪≫
        (pullbackCongr (congrArg Over.Hom.left hcomp.symm)).app N ≪≫
        (pullbackComp g'.left i.left).symm.app N ≪≫
        (Scheme.Modules.pullback g'.left).mapIso (asIso (projectiveFlatteningSectionComparison n J i d)) ≪≫
        asIso (projectiveFlatteningSectionComparison n J' g' d)
    exact ⟨r, FittingRankWindowProofs.locallyFree_of_iso e
      (FittingRankWindowProofs.locallyFree_pullback (W.f j) hr)⟩

#print axioms flat_of_locallyFreeTail_on_stratum

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningStratumFlatnessProofs
