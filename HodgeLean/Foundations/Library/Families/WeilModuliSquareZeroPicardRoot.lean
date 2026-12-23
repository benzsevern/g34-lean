module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroFrames
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrames

/-! # Lifting the transition functions of a line from its tensor square -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardRoot

private theorem eq_of_map_eq_of_sq_eq {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (hq : ∀ x, q x = 0 → x ^ 2 = 0) (h₂ : IsUnit (2 : R))
    {a b : R} (hb : IsUnit (b ^ 2)) (hm : q a = q b) (hs : a ^ 2 = b ^ 2) : a = b := by
  have hd : (a - b) ^ 2 = 0 := hq _ (by rw [map_sub, hm, sub_self])
  have h : (2 * b) * (a - b) = 0 := by linear_combination hs - hd
  have hunit := h₂.mul ((isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hb)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hunit
  apply sub_eq_zero.mp
  linear_combination v * h - (a - b) * hv

private theorem exists_sq_eq_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (hq : ∀ x, q x = 0 → x ^ 2 = 0) (hsurj : Function.Surjective q)
    (h₂ : IsUnit (2 : R)) {a : S} {b : R} (hb : IsUnit b) (h : a ^ 2 = q b) :
    ∃ r : R, q r = a ∧ r ^ 2 = b := by
  obtain ⟨s, hs⟩ := hsurj a
  let d := b - s ^ 2
  have hd : q d = 0 := by rw [show d = b - s ^ 2 from rfl, map_sub, map_pow, hs, h, sub_self]
  have hnil : IsNilpotent (-d) := ⟨2, by rw [show (-d) ^ 2 = d ^ 2 by ring, hq d hd]⟩
  have hsunit : IsUnit (s ^ 2) := by
    rw [show s ^ 2 = b + -d by dsimp [d]; ring]
    exact hnil.isUnit_add_left_of_commute hb (Commute.all _ _)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
    (h₂.mul ((isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hsunit))
  have hδ : q (v * d) = 0 := by rw [map_mul, hd, mul_zero]
  refine ⟨s + v * d, by rw [map_add, hs, hδ, add_zero], ?_⟩
  have hδsq := hq (v * d) hδ
  have hdiff : d = b - s ^ 2 := rfl
  linear_combination hδsq + d * hv + hdiff

variable {X Y : Scheme.{0}}

private theorem isUnit_two (f : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.Opens) :
    IsUnit (2 : Γ(Y, U)) := by
  let q := (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map q

private theorem existsUnique_app_sq_eq (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥) {U : Y.Opens}
    {a : Γ(X, c ⁻¹ᵁ U)} {b : Γ(Y, U)} (hb : IsUnit b)
    (h : a ^ 2 = (c.app U).hom b) :
    ∃! r : Γ(Y, U), (c.app U).hom r = a ∧ r ^ 2 = b := by
  classical
  let I := {V : Y.affineOpens // V.1 ≤ U}
  let V (i : I) : Y.Opens := i.1.1
  have hV (i : I) : V i ≤ U := i.2
  have hpre (i : I) : c ⁻¹ᵁ V i ≤ c ⁻¹ᵁ U := fun _ hx => hV i hx
  have hlocal (i : I) : ∃ r : Γ(Y, V i),
      (c.app (V i)).hom r = rO (hpre i) a ∧ r ^ 2 = rO (hV i) b := by
    apply exists_sq_eq_of_surjective (c.app (V i)).hom
      (fun _ => WeilModuliSquareZeroFrames.app_sq_eq_zero c hc) (c.app_surjective _ i.1.2)
      (isUnit_two f _) (hb.map (rO (hV i)))
    rw [← map_pow, h, ← WeilModuliSquareZeroFrames.app_naturality]
  choose root hroot using hlocal
  have hcompatible : TopCat.Presheaf.IsCompatible Y.sheaf.obj V root := by
    intro i j
    change rO inf_le_left (root i) = rO inf_le_right (root j)
    apply eq_of_map_eq_of_sq_eq (c.app (V i ⊓ V j)).hom
      (fun _ => WeilModuliSquareZeroFrames.app_sq_eq_zero c hc) (isUnit_two f _)
    · rw [← map_pow, (hroot j).2]
      exact (hb.map (rO (hV j))).map (rO inf_le_right)
    · rw [WeilModuliSquareZeroFrames.app_naturality, WeilModuliSquareZeroFrames.app_naturality,
        (hroot i).1, (hroot j).1, rO_rO, rO_rO]
    · rw [← map_pow, ← map_pow, (hroot i).2, (hroot j).2, rO_rO, rO_rO]
  obtain ⟨r, hr, _⟩ := Y.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hV i))
    (WeilModuliSquareZeroFrames.affineCover_le_iSup U) root hcompatible
  change ∀ i, rO (hV i) r = root i at hr
  have hrapp : (c.app U).hom r = a := by
    have hcov : c ⁻¹ᵁ U ≤ ⨆ i, c ⁻¹ᵁ V i := by
      intro x hx
      obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (show c x ∈ U from hx)
      exact (le_iSup (fun i => c ⁻¹ᵁ V i) ⟨⟨W, hW⟩, hWU⟩) hxW
    apply X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE (hpre i)) hcov
    intro i
    change rO (hpre i) ((c.app U).hom r) = rO (hpre i) a
    rw [← WeilModuliSquareZeroFrames.app_naturality c (hV i), hr i, (hroot i).1]
  have hrsq : r ^ 2 = b := by
    apply Y.sheaf.eq_of_locally_eq' V U (fun i => homOfLE (hV i))
      (WeilModuliSquareZeroFrames.affineCover_le_iSup U)
    intro i
    change rO (hV i) (r ^ 2) = rO (hV i) b
    rw [map_pow, hr i, (hroot i).2]
  refine ⟨r, ⟨hrapp, hrsq⟩, fun s hs => ?_⟩
  exact eq_of_map_eq_of_sq_eq (c.app U).hom
    (fun _ => WeilModuliSquareZeroFrames.app_sq_eq_zero c hc)
    (isUnit_two f U) (hrsq.symm ▸ hb) (hs.1.trans hrapp.symm) (hs.2.trans hrsq.symm)

private theorem resM_resM {S : Scheme.{0}} {M : S.Modules} {U V W : S.Opens}
    (h : V ≤ U) (k : W ≤ V) (s : Γ(M, U)) :
    WeilModuliSquareZeroFrames.resM k (WeilModuliSquareZeroFrames.resM h s) =
      WeilModuliSquareZeroFrames.resM (k.trans h) s := by
  change M.presheaf.map (homOfLE k).op (M.presheaf.map (homOfLE h).op s) = _
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

private theorem resM_smul {S : Scheme.{0}} {M : S.Modules} {U V : S.Opens}
    (h : V ≤ U) (a : Γ(S, U)) (s : Γ(M, U)) :
    WeilModuliSquareZeroFrames.resM h (a • s) = rO h a • WeilModuliSquareZeroFrames.resM h s :=
  Scheme.Modules.map_smul M _ a s

private theorem exists_cocycle_of_frames {S : Scheme.{0}} {ι : Type} {U : ι → S.Opens}
    {M : S.Modules} (s : ∀ i, Γ(M, U i)) (hs : ∀ i, IsFrameOn (s i) (U i)) :
    ∃ g : UnitCocycle U, ∀ i j, WeilModuliSquareZeroFrames.resM inf_le_right (s j) =
      g.u i j • WeilModuliSquareZeroFrames.resM inf_le_left (s i) := by
  classical
  have h (i j : ι) : ∃ a : Γ(S, U i ⊓ U j),
      a • WeilModuliSquareZeroFrames.resM inf_le_left (s i) =
        WeilModuliSquareZeroFrames.resM inf_le_right (s j) :=
    ((hs i).bijective inf_le_left inf_le_left).2 _
  choose g hg using h
  refine ⟨⟨g, ?_, ?_⟩, fun i j => (hg i j).symm⟩
  · intro i
    apply ((hs i).bijective inf_le_left inf_le_left).1
    exact (hg i i).trans (one_smul _ _).symm
  · intro i j k
    let W := U i ⊓ U j ⊓ U k
    have hi : W ≤ U i := inf_le_left.trans inf_le_left
    have hj : W ≤ U j := inf_le_left.trans inf_le_right
    have hk : W ≤ U k := inf_le_right
    have htrans (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
        rO (le_inf hi hj) (g i j) • WeilModuliSquareZeroFrames.resM hi (s i) =
          WeilModuliSquareZeroFrames.resM hj (s j) := by
      have hh := congrArg (WeilModuliSquareZeroFrames.resM (le_inf hi hj)) (hg i j)
      simpa only [resM_smul, resM_resM] using hh
    apply ((hs i).bijective hi hi).1
    change (rO (le_inf hi hj) (g i j) * rO (le_inf hj hk) (g j k)) •
        WeilModuliSquareZeroFrames.resM hi (s i) =
      rO (le_inf hi hk) (g i k) • WeilModuliSquareZeroFrames.resM hi (s i)
    rw [mul_comm, mul_smul, htrans i j hi hj, htrans j k hj hk, htrans i k hi hk]

/-- Lift a cocycle by taking the unique square roots of the upstairs transitions
with the prescribed reductions. -/
private theorem exists_cocycle_with_prescribed_square {X Y : Scheme.{0}} {I : Type} {U : I → Y.Opens}
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (g : UnitCocycle (fun i => c ⁻¹ᵁ U i)) (k : UnitCocycle U)
    (hcompat : ∀ i j, g.u i j ^ 2 = (c.app (U i ⊓ U j)).hom (k.u i j)) :
    ∃ p : UnitCocycle U, (∀ i j, (p.comap c).u i j = g.u i j) ∧
      (∀ i j, p.u i j ^ 2 = k.u i j) := by
  classical
  have hroot (i j : I) := existsUnique_app_sq_eq f c hc (k.isUnit i j) (hcompat i j)
  choose r hr huniq using hroot
  let p : UnitCocycle U := {
    u := r
    refl := fun i => (huniq i i 1
      ⟨(map_one (c.app (U i ⊓ U i)).hom).trans (g.refl i).symm,
        (one_pow 2).trans (k.refl i).symm⟩).symm
    cocycle := fun i j l => by
      let W := U i ⊓ U j ⊓ U l
      have hij : W ≤ U i ⊓ U j := inf_le_left
      have hjl : W ≤ U j ⊓ U l := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have hil : W ≤ U i ⊓ U l := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      change rO hij (r i j) * rO hjl (r j l) = rO hil (r i l)
      apply eq_of_map_eq_of_sq_eq (c.app W).hom
        (fun _ => WeilModuliSquareZeroFrames.app_sq_eq_zero c hc) (isUnit_two f _)
      · rw [← map_pow, (hr i l).2]
        exact (k.isUnit i l).map (rO hil)
      · rw [map_mul, WeilModuliSquareZeroFrames.app_naturality c hij,
          WeilModuliSquareZeroFrames.app_naturality c hjl,
          WeilModuliSquareZeroFrames.app_naturality c hil, (hr i j).1, (hr j l).1, (hr i l).1]
        exact g.cocycle i j l
      · rw [mul_pow, ← map_pow, ← map_pow, ← map_pow, (hr i j).2, (hr j l).2, (hr i l).2]
        exact k.cocycle i j l }
  exact ⟨p, fun i j => (hr i j).1, fun i j => (hr i j).2⟩

/-- Lift an invertible sheaf by gluing the unique roots of the transition functions of its
given square that reduce to the transition functions of the original line.
The glued line has the prescribed reduction and tensor square. -/
private theorem exists_lift_with_tensor_square {X Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (L₀ : X.Modules) (N : Y.Modules) (hL₀ : IsInvertible L₀)
    (hN : IsInvertible N) (hN₀ : Nonempty ((pullback c).obj N ≅ L₀ ⊗ L₀)) :
    ∃ L : Y.Modules, IsInvertible L ∧ Nonempty ((pullback c).obj L ≅ L₀) ∧
      Nonempty (L ⊗ L ≅ N) := by
  classical
  obtain ⟨e⟩ := hN₀
  choose U s t hU hs ht he using WeilModuliSquareZeroFrames.exists_compatible_frames c hc hL₀ hN e
  have hUY : (⨆ y, U y) = ⊤ := top_unique fun y _ => Opens.mem_iSup.mpr ⟨y, hU y⟩
  have hUX : (⨆ y, c ⁻¹ᵁ U y) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨c x, hU (c x)⟩
  obtain ⟨g, hg⟩ := exists_cocycle_of_frames s hs
  obtain ⟨k, hk⟩ := exists_cocycle_of_frames t ht
  obtain ⟨p, hcmp, hp⟩ := exists_cocycle_with_prescribed_square f c hc g k
    (WeilModuliSquareZeroFrames.sq_cocycle_of_compatible_frames c e s hs t he g k hg hk)
  obtain ⟨ep, _⟩ := exists_pullback_glueOfCocycle_iso c hUY p
  obtain ⟨eg, _⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hUX (p.comap c) s hs (fun i j => by
    rw [hcmp i j]
    exact hg i j)
  let q (i : Y) := glueFrame p i
  obtain ⟨esq, _⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hUY k
    (fun i => tensorSections (q i) (q i))
    (fun i => (isFrameOn_glueFrame p i).tensorSections_monoidalV2 (isFrameOn_glueFrame p i))
    (by
      intro i j
      simp only [q, map_tensorSections, map_glueFrame_eq_smul, tensorSections_smul_left,
        tensorSections_smul_right, smul_smul, ← pow_two, hp])
  obtain ⟨en, _⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hUY k t ht hk
  exact ⟨glueOfCocycle p, isInvertible_glueOfCocycle hUY p, ⟨ep ≪≫ eg.symm⟩,
    ⟨esq ≪≫ en.symm⟩⟩

/-- Use the pullback of an invertible reference line as the prescribed reduction. -/
private theorem exists_corrected_lift {X Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) (c : X ⟶ Y)
    [IsClosedImmersion c] (hc : c.ker * c.ker = ⊥)
    (P : Y.Modules) (hP : IsInvertible P) (N : Y.Modules) (hN : IsInvertible N)
    (e : (pullback c).obj N ≅ (pullback c).obj P ⊗ (pullback c).obj P) :
    ∃ M : Y.Modules, IsInvertible M ∧ Nonempty ((pullback c).obj M ≅ (pullback c).obj P) ∧
      Nonempty (M ⊗ M ≅ N) :=
  exists_lift_with_tensor_square f c hc _ N (hP.pullback c) hN ⟨e⟩

#print axioms exists_cocycle_with_prescribed_square
#print axioms exists_lift_with_tensor_square
#print axioms exists_corrected_lift

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicardRoot
