module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatIntersectionLocal
public import HodgeLean.Foundations.Motives.CorrespondenceFlatStalks

@[expose] public section

/-! # Stalk ideals for integral inverse images
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- At a point of an integral inverse image, its generic prime is the extended base prime. -/
theorem integral_inverse_stalkIdeal_map {X Y : Scheme} [IsNoetherian Y]
    (f : X ⟶ Y) (v : Y) [IsIntegral (ccm3_inverseIdeal f v).subscheme]
    (x : X) (hx : x ∈ (ccm3_inverseIdeal f v).support) :
    (a3i_stalkIdeal Y (f x) v).map (f.stalkMap x).hom =
      a3i_stalkIdeal X x (a2g_genPt f v) := by
  let I := ccm3_inverseIdeal f v
  let u : I.subscheme := ⟨x, hx⟩
  have hk := a3y_comap_stalkIdeal I.subschemeι
    ((genericPoint_spec I.subscheme).specializes (Set.mem_univ u))
  rw [a3c_stalkIdeal_genericPoint] at hk
  exact (a3sv_inverseStalk_kernel f v u).symm.trans hk

set_option backward.isDefEq.respectTransparency false in
/-- At the generic point of an integral inverse image, flat pullback preserves Serre multiplicity. -/
theorem integral_inverse_serreMult (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (hf : Function.Surjective f.left)
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (z v w : Y.left) (hv : v ⤳ z) (hw : w ⤳ z) :
    a3i_serreMult X.left (a2g_genPt f.left z)
        (a2g_genPt f.left v) (a2g_genPt f.left w) =
      a3i_serreMult Y.left z v w := by
  classical
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  letI : IsNoetherian Y.left := ⟨⟩
  let x := a2g_genPt f.left z
  have hfx : f.left x = z := a2g_genPt_spec f.left hf z
  have hmem (u : Y.left) (hu : u ⤳ z) : x ∈ (ccm3_inverseIdeal f.left u).support := by
    change x ∈ ((ccm3_inverseIdeal f.left u).support : Set X.left)
    rw [a2g_support_inverseIdeal]
    change f.left x ∈ closure {u}
    rw [hfx]
    exact specializes_iff_mem_closure.mp hu
  letI := (f.left.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap (Y.left.presheaf.stalk (f.left x))
      (X.left.presheaf.stalk x)) := inferInstanceAs (IsLocalHom (f.left.stalkMap x).hom)
  letI : Module.Flat (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x) :=
    Flat.stalkMap f.left x
  have hmax := generic_inverse_maximalIdeal_map f.left hf z
  have hleft := integral_inverse_stalkIdeal_map f.left v x (hmem v hv)
  have hright := integral_inverse_stalkIdeal_map f.left w x (hmem w hw)
  change (a3i_stalkIdeal Y.left (f.left x) v).map
    (algebraMap (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x)) = _ at hleft
  change (a3i_stalkIdeal Y.left (f.left x) w).map
    (algebraMap (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x)) = _ at hright
  have hlen := flat_quotient_chi_of_maximalIdeal
    (A := Y.left.presheaf.stalk (f.left x)) (B := X.left.presheaf.stalk x) hmax
    (a3i_stalkIdeal Y.left (f.left x) v) (a3i_stalkIdeal Y.left (f.left x) w)
    (Order.coheight x).toNat
  change a3s_chi _ (ModuleCat.of _ (_ ⧸ _)) (ModuleCat.of _ (_ ⧸ _)) = _ at hlen
  rw [hleft, hright] at hlen
  have hz : Order.coheight z = ((Order.coheight z).toNat : ℕ∞) :=
    (ENat.coe_toNat (a3c_coheight_ne_top Y.left z)).symm
  have hnonzero : ccm3_flatPullbackPrime f.left z x ≠ 0 := by
    change a2g_fundCycle (ccm3_inverseIdeal f.left z).subschemeι
      ((ccm3_inverseIdeal f.left z).subschemeι (genericPoint _)) ≠ 0
    rw [a2g_fundCycle_of_isIntegral]
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  have hcodim : Order.coheight x = Order.coheight (f.left x) := by
    rw [hfx, hz]
    exact ccm3_flatPullbackPrime_codimension f _ z hz x hnonzero
  have ht : a3i_serreMult X.left x (a2g_genPt f.left v) (a2g_genPt f.left w) =
      a3i_serreMult Y.left (f.left x) v w := by
    simpa only [a3s_chi, a3i_serreMult, a3i_torModule, hcodim] using hlen
  simpa only [hfx] using ht

end HodgeLean.Foundations.Motives
