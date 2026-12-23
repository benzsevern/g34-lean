module

public import HodgeLean.Foundations.Motives.CorrespondenceLocalSmooth
public import HodgeLean.Foundations.Motives.CorrespondenceTransposeProper

@[expose] public section

/-! # Regular quotients at points above a prime cylinder's generic base
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The cylinder quotient is Cohen–Macaulay at every point lying above its base prime.
Source: EGA IV, 17.5.1; Fulton, Intersection Theory, second edition, §20.4. -/
theorem cylinder_stalk_isCMQuotient (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (v : Y.left) (u : (ccm3_inverseIdeal (a2g_fst Y X) v).subscheme)
    (hu : a2g_fst Y X ((ccm3_inverseIdeal (a2g_fst Y X) v).subschemeι u) = v) :
    a3i_IsCMQuotient (a3i_stalkIdeal (gagam_product Y X).left
      ((ccm3_inverseIdeal (a2g_fst Y X) v).subschemeι u)
      (a2g_genPt (a2g_fst Y X) v)) := by
  let P := gagam_product Y X
  let F : P ⟶ Y := CartesianMonoidalCategory.fst Y X
  letI : Smooth F.left := by
    change Smooth (Limits.pullback.fst Y.hom X.hom)
    infer_instance
  let I := ccm3_primeIdeal Y.left v
  let J := ccm3_inverseIdeal F.left v
  letI : IsIntegral I.subscheme :=
    inferInstanceAs (IsIntegral (ccm3_primeIdeal Y.left v).subscheme)
  letI : IsIntegral J.subscheme :=
    inferInstanceAs (IsIntegral (ccm3_inverseIdeal (a2g_fst Y X) v).subscheme)
  let g := Scheme.IdealSheafData.subschemeMap J I F.left (I.le_map_comap F.left)
  have h : IsPullback J.subschemeι g F.left I.subschemeι :=
    isPullback_of_isClosedImmersion J.subschemeι I.subschemeι g F.left
      (Scheme.IdealSheafData.subschemeMap_subschemeι J I F.left (I.le_map_comap F.left)).symm
      (by rw [I.ker_subschemeι, J.ker_subschemeι]; rfl)
  letI : Smooth g := MorphismProperty.of_isPullback h (inferInstance : Smooth F.left)
  have hgeneric : g u = genericPoint I.subscheme := by
    apply I.subschemeι.isClosedEmbedding.injective
    have he := congrArg (fun k : J.subscheme ⟶ Y.left => k u) h.w
    change F.left (J.subschemeι u) = I.subschemeι (g u) at he
    rw [a2g_primeIdeal_genericPoint]
    exact he.symm.trans hu
  letI : IsRegularLocalRing (J.subscheme.presheaf.stalk u) :=
    regular_stalk_smooth_over_generic (I.subschemeι ≫ Y.hom) g u hgeneric
  have hker : RingHom.ker (J.subschemeι.stalkMap u).hom =
      a3i_stalkIdeal P.left (J.subschemeι u) (a2g_genPt F.left v) := by
    have hk := a3y_comap_stalkIdeal J.subschemeι
      ((genericPoint_spec J.subscheme).specializes (Set.mem_univ u))
    rw [a3c_stalkIdeal_genericPoint] at hk
    exact hk
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (J.subschemeι.stalkMap_surjective u))
  letI : IsRegularLocalRing
      (P.left.presheaf.stalk (J.subschemeι u) ⧸
        a3i_stalkIdeal P.left (J.subschemeι u) (a2g_genPt F.left v)) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  change a3i_IsCMQuotient
    (a3i_stalkIdeal P.left (J.subschemeι u) (a2g_genPt F.left v))
  exact a3c_isCMQuotient_of_isRegularLocalRing _

end HodgeLean.Foundations.Motives
