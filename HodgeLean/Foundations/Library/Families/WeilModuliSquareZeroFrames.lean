module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_monoidalV2

/-! # Compatible frames along a square-zero closed immersion

Shared helpers of `WeilModuliSquareZeroPicardRoot` and `WeilModuliSmallLiftPolarisedLine`:
for a closed immersion `c : X ⟶ Y` with square-zero ideal sheaf, frames of a line `L₀` on `X`
and of a line `N` on `Y` with `c^* N ≅ L₀ ⊗ L₀` can be chosen compatibly, and then the
transition functions of `L₀` square to the reductions of those of `N`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroFrames

variable {X Y : Scheme.{0}}

/-- The ring map of a scheme morphism on sections commutes with restriction. -/
theorem app_naturality (c : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (s : Γ(Y, U)) :
    (c.app V).hom (rO h s) =
      rO (show c ⁻¹ᵁ V ≤ c ⁻¹ᵁ U from fun _ hx => h hx) ((c.app U).hom s) :=
  ConcreteCategory.congr_hom (c.naturality (homOfLE h).op) s

/-- On an affine open, a section killed by a closed immersion with square-zero ideal sheaf
has square zero. -/
theorem app_sq_eq_zero_of_isAffineOpen (c : X ⟶ Y) [IsClosedImmersion c]
    (hc : c.ker * c.ker = ⊥) {U : Y.Opens} (hU : IsAffineOpen U) {s : Γ(Y, U)}
    (hs : (c.app U).hom s = 0) : s ^ 2 = 0 := by
  let V : Y.affineOpens := ⟨U, hU⟩
  have hI : s ∈ c.ker.ideal V := by rw [c.ker_apply]; exact hs
  have hm := Ideal.mul_mem_mul hI hI
  change s * s ∈ (c.ker * c.ker).ideal V at hm
  rw [hc] at hm
  exact pow_two s ▸ (Ideal.mem_bot.mp hm)

/-- An open subscheme lies in the union of the affine opens it contains. -/
theorem affineCover_le_iSup (U : Y.Opens) :
    U ≤ ⨆ V : {V : Y.affineOpens // V.1 ≤ U}, V.1.1 := by
  intro y hy
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hy
  exact (le_iSup (fun V : {V : Y.affineOpens // V.1 ≤ U} => V.1.1)
    ⟨⟨V, hV⟩, hVU⟩) hyV

/-- A section killed by a closed immersion with square-zero ideal sheaf has square zero. -/
theorem app_sq_eq_zero (c : X ⟶ Y) [IsClosedImmersion c]
    (hc : c.ker * c.ker = ⊥) {U : Y.Opens} {s : Γ(Y, U)}
    (hs : (c.app U).hom s = 0) : s ^ 2 = 0 := by
  apply Y.sheaf.eq_of_locally_eq' _ U (fun V => homOfLE V.2) (affineCover_le_iSup U)
  intro V
  change rO V.2 (s ^ 2) = rO V.2 0
  rw [map_pow, map_zero]
  apply app_sq_eq_zero_of_isAffineOpen c hc V.1.2
  rw [app_naturality, hs, map_zero]

/-- Restriction of a section of a sheaf of modules to a smaller open. -/
noncomputable abbrev resM {S : Scheme.{0}} {M : S.Modules} {U V : S.Opens} (h : V ≤ U)
    (s : Γ(M, U)) : Γ(M, V) := M.presheaf.map (homOfLE h).op s

/-- A closed immersion with square-zero ideal sheaf is surjective. -/
theorem surjective_of_square_zero (c : X ⟶ Y) [IsClosedImmersion c]
    (hc : c.ker * c.ker = ⊥) : Function.Surjective c := by
  have hs := congrArg Scheme.IdealSheafData.support hc
  rw [Scheme.IdealSheafData.support_mul, sup_idem, Scheme.IdealSheafData.support_bot] at hs
  intro y
  have hy : y ∈ c.ker.support := by rw [hs]; trivial
  rw [← SetLike.mem_coe, c.support_ker, c.isClosedEmbedding.isClosed_range.closure_eq] at hy
  exact hy

/-- Around each point of the target, a frame of `L₀` above and a frame of `N` below whose
pullback is the tensor square of the frame of `L₀`. -/
theorem exists_compatible_frames (c : X ⟶ Y) [IsClosedImmersion c]
    (hc : c.ker * c.ker = ⊥) {L₀ : X.Modules} {N : Y.Modules}
    (hL₀ : IsInvertible L₀) (hN : IsInvertible N)
    (e : (pullback c).obj N ≅ L₀ ⊗ L₀) (y : Y) :
    ∃ (U : Y.Opens) (s : Γ(L₀, c ⁻¹ᵁ U)) (t : Γ(N, U)),
      y ∈ U ∧ IsFrameOn s (c ⁻¹ᵁ U) ∧ IsFrameOn t U ∧
        e.hom.app (c ⁻¹ᵁ U) (pullbackLocalSection c t) = tensorSections s s := by
  obtain ⟨x, rfl⟩ := surjective_of_square_zero c hc y
  obtain ⟨A, a, hx, ha⟩ := hL₀.exists_isFrameOn_monoidalV2 x
  obtain ⟨B, b, hy, hb⟩ := hN.exists_isFrameOn_monoidalV2 (c x)
  have hopen : IsOpenMap c := c.isClosedEmbedding.isEmbedding.isInducing.isOpenMap
    (by rw [Set.range_eq_univ.mpr (surjective_of_square_zero c hc)]; exact isOpen_univ)
  let C : Y.Opens := ⟨c '' (A : Set X), hopen _ A.2⟩
  have hxC : c x ∈ C := ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU, hUC⟩ := exists_isAffineOpen_mem_and_subset
    (show c x ∈ C ⊓ B from ⟨hxC, hy⟩)
  have hUA : c ⁻¹ᵁ U ≤ A := by
    intro z hz
    have hzC : c z ∈ C := (hUC (show c z ∈ U from hz)).1
    obtain ⟨v, hv, heq⟩ := hzC
    exact c.isClosedEmbedding.isEmbedding.injective heq ▸ hv
  have hUB : U ≤ B := fun _ hz => (hUC hz).2
  let s := resM hUA a
  let t := resM hUB b
  have hs : IsFrameOn s (c ⁻¹ᵁ U) := (ha.map (homOfLE hUA)).mono hUA
  have ht : IsFrameOn t U := (hb.map (homOfLE hUB)).mono hUB
  let u := e.hom.app (c ⁻¹ᵁ U) (pullbackLocalSection c t)
  have hu : IsFrameOn u (c ⁻¹ᵁ U) := (ht.pullbackLocalSection c).map_iso e
  have hss : IsFrameOn (tensorSections s s) (c ⁻¹ᵁ U) :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2 hs hs
  obtain ⟨g, hg⟩ := (hu.bijective le_rfl le_rfl).2 (tensorSections s s)
  have hgs : g • u = tensorSections s s := by
    simpa only [GlueT2.map_refl] using hg
  have hg' : g • resM le_rfl u = tensorSections s s := hg
  have hgu := IsFrameOn.isUnit_of_isFrameOn_smul u hu le_rfl le_rfl g (by rw [hg']; exact hss)
  obtain ⟨v, hv⟩ := (c.app_surjective U hU) g
  obtain ⟨ginv, hginv⟩ := isUnit_iff_exists_inv.mp hgu
  obtain ⟨w, hw⟩ := (c.app_surjective U hU) ginv
  have hd : IsNilpotent (v * w - 1) := ⟨2, app_sq_eq_zero c hc
    (by rw [map_sub, map_mul, map_one, hv, hw, hginv, sub_self])⟩
  have hvu : IsUnit v := isUnit_of_mul_isUnit_left (show IsUnit (v * w) by
    rw [show v * w = 1 + (v * w - 1) by ring]
    exact hd.isUnit_one_add)
  refine ⟨U, s, v • t, hxU, hs, GlueT2.isFrameOn_unit_smul ht v hvu, ?_⟩
  rw [pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul]
  exact (congrArg (fun a => a • u) hv).trans hgs

/-- With compatible frames, the square of each transition function of `L₀` is the reduction
of the corresponding transition function of `N`. -/
theorem sq_cocycle_of_compatible_frames (c : X ⟶ Y) {ι : Type} {U : ι → Y.Opens}
    {L₀ : X.Modules} {N : Y.Modules} (e : (pullback c).obj N ≅ L₀ ⊗ L₀)
    (s : ∀ i, Γ(L₀, c ⁻¹ᵁ U i)) (hs : ∀ i, IsFrameOn (s i) (c ⁻¹ᵁ U i))
    (t : ∀ i, Γ(N, U i))
    (he : ∀ i, e.hom.app (c ⁻¹ᵁ U i) (pullbackLocalSection c (t i)) = tensorSections (s i) (s i))
    (g : UnitCocycle (fun i => c ⁻¹ᵁ U i)) (k : UnitCocycle U)
    (hg : ∀ i j, resM inf_le_right (s j) = g.u i j • resM inf_le_left (s i))
    (hk : ∀ i j, resM inf_le_right (t j) = k.u i j • resM inf_le_left (t i)) (i j : ι) :
    g.u i j ^ 2 = (c.app (U i ⊓ U j)).hom (k.u i j) := by
  let W := c ⁻¹ᵁ U i ⊓ c ⁻¹ᵁ U j
  have hleft : W ≤ c ⁻¹ᵁ U i := inf_le_left
  have hright : W ≤ c ⁻¹ᵁ U j := inf_le_right
  have hη (l : ι) (hl : U i ⊓ U j ≤ U l) :
      e.hom.app W (pullbackLocalSection c (resM hl (t l))) =
        tensorSections (resM (show W ≤ c ⁻¹ᵁ U l from fun _ hx => hl hx) (s l))
          (resM (show W ≤ c ⁻¹ᵁ U l from fun _ hx => hl hx) (s l)) := by
    let hl' : W ≤ c ⁻¹ᵁ U l := fun _ hx => hl hx
    have he' := ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE hl').op)
      (pullbackLocalSection c (t l))
    change e.hom.app W (resM hl' (pullbackLocalSection c (t l))) =
      resM hl' (e.hom.app (c ⁻¹ᵁ U l) (pullbackLocalSection c (t l))) at he'
    have hpb : resM hl' (pullbackLocalSection c (t l)) =
        pullbackLocalSection c (resM hl (t l)) :=
      map_homOfLE_pullbackLocalSection c hl (t l)
    exact (congrArg (e.hom.app W) hpb.symm).trans
      (he'.trans ((congrArg (resM hl') (he l)).trans (map_homOfLE_tensorSections hl' (s l) (s l))))
  let compare : Γ(N, U i ⊓ U j) → Γ(L₀ ⊗ L₀, W) :=
    fun z => e.hom.app W (pullbackLocalSection c z)
  let a : Γ(X, W) := (c.app (U i ⊓ U j)).hom (k.u i j)
  let ti : Γ(N, U i ⊓ U j) := resM inf_le_left (t i)
  let u : Γ((pullback c).obj N, W) := pullbackLocalSection c ti
  have hN' : tensorSections (resM hright (s j)) (resM hright (s j)) =
      a • tensorSections (resM hleft (s i)) (resM hleft (s i)) := by
    calc
      tensorSections (resM hright (s j)) (resM hright (s j)) =
          compare (resM inf_le_right (t j)) := (hη j inf_le_right).symm
      _ = compare (k.u i j • ti) := congrArg compare (hk i j)
      _ = e.hom.app W (a • u) :=
        congrArg (e.hom.app W) (pullbackLocalSection_smul c (k.u i j) ti)
      _ = a • e.hom.app W u := Scheme.Modules.Hom.app_smul e.hom a u
      _ = a • tensorSections (resM hleft (s i)) (resM hleft (s i)) :=
        congrArg (fun z : Γ(L₀ ⊗ L₀, W) => a • z) (hη i inf_le_left)
  rw [hg i j, tensorSections_smul_left, tensorSections_smul_right, smul_smul, ← pow_two] at hN'
  have hframe :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2 (hs i) (hs i)
  refine (hframe.bijective hleft hleft).1 ?_
  change (g.u i j ^ 2 : Γ(X, W)) • resM hleft (tensorSections (s i) (s i)) =
    a • resM hleft (tensorSections (s i) (s i))
  have hrestrict : resM hleft (tensorSections (s i) (s i)) =
      tensorSections (resM hleft (s i)) (resM hleft (s i)) :=
    map_homOfLE_tensorSections hleft (s i) (s i)
  rw [hrestrict]
  exact hN'

#print axioms app_naturality
#print axioms app_sq_eq_zero_of_isAffineOpen
#print axioms affineCover_le_iSup
#print axioms app_sq_eq_zero
#print axioms surjective_of_square_zero
#print axioms exists_compatible_frames
#print axioms sq_cocycle_of_compatible_frames

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroFrames
