module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigidDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.InternalHomSheaf
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction

open WeilModuliSmallLiftRosatiRigid

private theorem restrict_app {X Y : Scheme.{u}} (g : Y ⟶ X)
    {V U : X.Opens} (h : V ≤ U) (x : Γ(X, U)) :
    (g.app V).hom (restrictSection h x) =
      restrictSection (show g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U from fun _ hx => h hx) ((g.app U).hom x) :=
  ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) x

private theorem ker_app_mul_eq_zero {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) (U : X.Opens)
    {x y : Γ(X, U)} (hx : (r.app U).hom x = 0) (hy : (r.app U).hom y = 0) :
    x * y = 0 := by
  obtain ⟨S, hS, hU⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens U
  let V : S → X.Opens := Subtype.val
  have hcover : U = iSup V := hU.trans (sSup_eq_iSup' S)
  let hVU (i : S) : V i ≤ U := hcover.ge.trans' (le_iSup V i)
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf V U (fun i => homOfLE (hVU i)) hcover.le
  intro i
  change restrictSection (hVU i) (x * y) = restrictSection (hVU i) 0
  rw [map_mul, map_zero]
  let W : X.affineOpens := ⟨V i, hS i.2⟩
  have hsq : RingHom.ker (r.app (V i)).hom * RingHom.ker (r.app (V i)).hom = ⊥ := by
    have h := congrArg (fun J : X.IdealSheafData => J.ideal W) hr
    change (r.ker.ideal W) ^ 2 = (⊥ : Ideal Γ(X, V i)) at h
    rw [r.ker_apply, pow_two] at h
    exact h
  have hmem (z : Γ(X, U)) (hz : (r.app U).hom z = 0) :
      restrictSection (hVU i) z ∈ RingHom.ker (r.app (V i)).hom := by
    change (r.app (V i)).hom (restrictSection (hVU i) z) = 0
    rw [restrict_app, hz, map_zero]
  have h := Ideal.mul_mem_mul (hmem x hx) (hmem y hy)
  rw [hsq] at h
  exact Ideal.mem_bot.mp h

private theorem one_add_mul_one_add {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) (U : X.Opens)
    {x y : Γ(X, U)} (hx : (r.app U).hom x = 0) (hy : (r.app U).hom y = 0) :
    (1 + x) * (1 + y) = 1 + (x + y) := by
  rw [add_mul, one_mul, mul_add, mul_one, ker_app_mul_eq_zero r hr U hx hy, add_zero]
  abel

/-- On an affine open of a square-zero closed immersion, every reduced unit lifts.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), for the square-zero units
sequence (checked against source). -/
theorem affine_units_surjective {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (Units.map (r.app U).hom.toMonoidHom) := by
  intro v
  obtain ⟨x, hx⟩ := r.app_surjective U hU (v : Γ(X₀, r ⁻¹ᵁ U))
  obtain ⟨y, hy⟩ := r.app_surjective U hU (↑v⁻¹ : Γ(X₀, r ⁻¹ᵁ U))
  change (r.app U).hom x = ↑v at hx
  change (r.app U).hom y = ↑v⁻¹ at hy
  have hxy : (r.app U).hom (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hx, hy, Units.mul_inv, map_one, sub_self]
  have hnil : IsNilpotent (x * y - 1) :=
    ⟨2, (pow_two _).trans (ker_app_mul_eq_zero r hr U hxy hxy)⟩
  have hunit : IsUnit (x * y) := by
    simpa only [add_comm (1 : Γ(X, U)), sub_add_cancel] using hnil.isUnit_one_add
  have hxunit := (IsUnit.mul_iff.mp hunit).1
  refine ⟨hxunit.unit, Units.ext ?_⟩
  exact (congrArg (r.app U).hom hxunit.unit_spec).trans hx

private theorem restrict_ker {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    {V U : X.Opens} (h : V ≤ U) {x : Γ(X, U)} (hx : (r.app U).hom x = 0) :
    (r.app V).hom (restrictSection h x) = 0 := by
  rw [restrict_app, hx, map_zero]

/-- A multiplicative transition cocycle reducing to one gives an additive ideal cocycle.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), for the map from the ideal
to principal units (checked against source). -/
theorem isIdealCocycle_sub_one {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) {I : Type u} {U : I → X.Opens}
    (c : Scheme.Modules.UnitCocycle U)
    (hc : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1) :
    IsIdealCocycle r U (fun i j => c.u i j - 1) := by
  have hz (i j : I) : (r.app (U i ⊓ U j)).hom (c.u i j - 1) = 0 := by
    rw [map_sub, hc, map_one, sub_self]
  refine ⟨hz, ?_⟩
  intro i j k
  let W := U i ⊓ U j ⊓ U k
  let hij : W ≤ U i ⊓ U j := inf_le_left
  let hjk : W ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let hik : W ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  let x := restrictSection hij (c.u i j - 1)
  let y := restrictSection hjk (c.u j k - 1)
  let z := restrictSection hik (c.u i k - 1)
  change x + y = z
  apply add_left_cancel (a := (1 : Γ(X, W)))
  calc
    1 + (x + y) = (1 + x) * (1 + y) :=
      (one_add_mul_one_add r hr W (restrict_ker r hij (hz i j))
        (restrict_ker r hjk (hz j k))).symm
    _ = 1 + z := by
      have h (v : Γ(X, W)) : 1 + (v - 1) = v := by abel
      simpa only [x, y, z, map_sub, map_one, h] using
        (show restrictSection hij (c.u i j) * restrictSection hjk (c.u j k) =
          restrictSection hik (c.u i k) from c.cocycle i j k)

/-- Additive corrections correspond to unit corrections reducing to one.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R) and Eq. 20.9.0.1 (Tag 01ED),
for principal units and the signed Čech differential (checked against source). -/
theorem isIdealCoboundary_sub_one_iff {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) {I : Type u} {U : I → X.Opens}
    (c : Scheme.Modules.UnitCocycle U)
    (hc : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1) :
    IsIdealCoboundary r U (fun i j => c.u i j - 1) ↔
      ∃ v : ∀ i, Γ(X, U i)ˣ,
        (∀ i, (r.app (U i)).hom (v i) = 1) ∧
        ∀ i j, restrictSection inf_le_left (v i) * c.u i j =
          restrictSection inf_le_right (v j) := by
  have hz (i j : I) : (r.app (U i ⊓ U j)).hom (c.u i j - 1) = 0 := by
    rw [map_sub, hc, map_one, sub_self]
  have heq (p : ∀ i, Γ(X, U i)) (hp : ∀ i, (r.app (U i)).hom (p i) = 0)
      (i j : I) :
      restrictSection inf_le_left (1 + p i) * c.u i j =
          restrictSection inf_le_right (1 + p j) ↔
        c.u i j - 1 = restrictSection inf_le_right (p j) - restrictSection inf_le_left (p i) := by
    have hc' : 1 + (c.u i j - 1) = c.u i j := by abel
    have hm := one_add_mul_one_add r hr (U i ⊓ U j)
      (restrict_ker r inf_le_left (hp i)) (hz i j)
    rw [hc'] at hm
    rw [map_add, map_one, map_add, map_one, hm]
    rw [add_right_inj, eq_sub_iff_add_eq, add_comm (c.u i j - 1)]
  constructor
  · rintro ⟨p, hp, h⟩
    have hv (i : I) : IsUnit (1 + p i) :=
      (show IsNilpotent (p i) from
        ⟨2, (pow_two _).trans (ker_app_mul_eq_zero r hr (U i) (hp i) (hp i))⟩).isUnit_one_add
    refine ⟨fun i => (hv i).unit, ?_, ?_⟩
    · intro i
      rw [(hv i).unit_spec, map_add, map_one, hp, add_zero]
    · intro i j
      simpa only [(hv i).unit_spec, (hv j).unit_spec] using (heq p hp i j).mpr (h i j)
  · rintro ⟨v, hv, h⟩
    let p (i : I) : Γ(X, U i) := ↑(v i) - 1
    have hp (i : I) : (r.app (U i)).hom (p i) = 0 := by
      change (r.app (U i)).hom ((v i : Γ(X, U i)) - 1) = 0
      rw [map_sub, hv, map_one, sub_self]
    refine ⟨p, hp, fun i j => (heq p hp i j).mp ?_⟩
    have hv' (i : I) : 1 + p i = ↑(v i) := by
      change 1 + ((v i : Γ(X, U i)) - 1) = ↑(v i)
      abel
    rw [hv', hv']
    exact h i j

/-- A commuting square transports the ideal cocycle to the inverse-image cover.
Source: Stacks Project (2026), Eq. 20.9.0.1 (Tag 01ED), for the Čech differential
(checked against source), and Mathlib at fc4f59e5, `Scheme.Hom.app` and `Scheme.Hom.naturality`. -/
theorem isIdealCocycle_pullback {X X₀ Y Y₀ : Scheme.{u}}
    {r : X₀ ⟶ X} {s : Y₀ ⟶ Y} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (h : s ≫ a = a₀ ≫ r) {I : Type u} {U : I → X.Opens}
    {z : OneCochain U} (hz : IsIdealCocycle r U z) :
    IsIdealCocycle s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z) := by
  constructor
  · intro i j
    change ((s ≫ a).app (U i ⊓ U j)).hom (z i j) = 0
    rw [h]
    change (a₀.app (r ⁻¹ᵁ (U i ⊓ U j))).hom ((r.app (U i ⊓ U j)).hom (z i j)) = 0
    rw [hz.1, map_zero]
  · intro i j k
    have he := congrArg (a.app (U i ⊓ U j ⊓ U k)).hom (hz.2 i j k)
    rw [map_add, restrict_app, restrict_app, restrict_app] at he
    exact he

/-- Two invertible modules have frames on a common affine open cover.
Source: Stacks Project (2026), Lemmas 17.25.4 (Tag 01CR) and 26.11.2 (Tag 01IT),
for local rank-one triviality and the affine-open basis (checked against source). -/
theorem exists_affineCover_frames {X : Scheme.{u}} (M N : X.Modules)
    (hM : M.IsInvertible) (hN : N.IsInvertible) :
    ∃ (U : X → X.Opens) (m : ∀ i, Γ(M, U i)) (n : ∀ i, Γ(N, U i)),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, Scheme.Modules.IsFrameOn (m i) (U i)) ∧
      (∀ i, Scheme.Modules.IsFrameOn (n i) (U i)) := by
  have h (x : X) : ∃ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      x ∈ U ∧ IsAffineOpen U ∧ Scheme.Modules.IsFrameOn m U ∧ Scheme.Modules.IsFrameOn n U := by
    obtain ⟨V, hxV, ⟨eV⟩⟩ := hM.exists_trivialization x
    obtain ⟨W, hxW, ⟨eW⟩⟩ := hN.exists_trivialization x
    obtain ⟨m, hm⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit V eV
    obtain ⟨n, hn⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit W eW
    obtain ⟨U, hU, hxU, hUVW⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ V ⊓ W from ⟨hxV, hxW⟩)
    have hUV : U ≤ V := hUVW.trans inf_le_left
    have hUW : U ≤ W := hUVW.trans inf_le_right
    exact ⟨U, _, _, hxU, hU, (hm.map (homOfLE hUV)).mono hUV,
      (hn.map (homOfLE hUW)).mono hUW⟩
  choose U m n hmU hU hm hn using h
  exact ⟨U, m, n, eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hmU x⟩, hU, hm, hn⟩

private abbrev restrictModule {X : Scheme.{u}} {M : X.Modules} {V U : X.Opens}
    (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op x

private theorem restrictModule_comp {X : Scheme.{u}} {M : X.Modules} {W V U : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (x : Γ(M, U)) :
    restrictModule k (restrictModule h x) = restrictModule (k.trans h) x := by
  unfold restrictModule
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

private theorem restrictModule_refl {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (x : Γ(M, U)) : restrictModule le_rfl x = x := by
  change M.presheaf.map (𝟙 (op U)) x = x
  rw [M.presheaf.map_id]
  rfl

private theorem restrictModule_app {X : Scheme.{u}} {M N : X.Modules} (k : M ⟶ N)
    {V U : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    restrictModule h (k.app U x) = k.app V (restrictModule h x) :=
  (ConcreteCategory.congr_hom (k.mapPresheaf.naturality (homOfLE h).op) x).symm

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme in
/-- The section induced by the module pullback adjunction on an inverse-image open.
Source: NYLL at 21896ca9, `FramePullback.eta`, ported in `PullbackFrame.lean`. -/
abbrev pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (x : Γ(M, U)) : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  Modules.FramePullback.eta f M U x

private theorem pullbackSection_smul {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    {U : X.Opens} (g : Γ(X, U)) (x : Γ(M, U)) :
    pullbackSection f (g • x) = (f.app U).hom g • pullbackSection f x :=
  Scheme.Modules.Hom.app_smul _ g x

private theorem restrictModule_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M : X.Modules} {V U : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    restrictModule (f.preimage_mono h) (pullbackSection f x) =
      pullbackSection f (restrictModule h x) :=
  restrictModule_app ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) h x

private theorem app_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (k : M ⟶ N) {U : X.Opens} (x : Γ(M, U)) :
    ((Scheme.Modules.pullback f).map k).app (f ⁻¹ᵁ U) (pullbackSection f x) =
      pullbackSection f (k.app U x) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality k
  have hx := congrArg (fun t : M ⟶ (Scheme.Modules.pushforward f).obj
    ((Scheme.Modules.pullback f).obj N) => t.app U x) h
  exact hx.symm

private theorem pullbackSection_comp_inv {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M : X.Modules} {U : X.Opens} (x : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app (f ⁻¹ᵁ g ⁻¹ᵁ U)
      (pullbackSection (f ≫ g) x) = pullbackSection f (pullbackSection g x) := by
  let c := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let d := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  have h := unit_conjugateEquiv c d (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have hx := congrArg (fun k => Scheme.Modules.Hom.app k U x) h
  have hc : c.unit.app M = (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
      (Scheme.Modules.pushforward g).map ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)) :=
    Adjunction.comp_unit_app _ _ M
  simp only [hc, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_map_app] at hx
  exact hx.symm

private theorem pullbackSection_comp_hom {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M : X.Modules} {U : X.Opens} (x : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app (f ⁻¹ᵁ g ⁻¹ᵁ U)
      (pullbackSection f (pullbackSection g x)) = pullbackSection (f ≫ g) x := by
  let e := (Scheme.Modules.pullbackComp f g).app M
  let V := (f ≫ g) ⁻¹ᵁ U
  let t := pullbackSection (f ≫ g) x
  have h : e.inv.app V t = pullbackSection f (pullbackSection g x) :=
    pullbackSection_comp_inv f g x
  calc
    e.hom.app V (pullbackSection f (pullbackSection g x)) = e.hom.app V (e.inv.app V t) :=
      congrArg (fun y => e.hom.app V y) h.symm
    _ = (e.inv ≫ e.hom).app V t := rfl
    _ = t := by rw [e.inv_hom_id]; rfl

private theorem pullbackSection_congr {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g)
    {M : X.Modules} {U : X.Opens} (x : Γ(M, U)) (hU : f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app (f ⁻¹ᵁ U) (pullbackSection f x) =
      restrictModule hU (pullbackSection g x) := by
  subst g
  simpa only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
      (restrictModule_refl (pullbackSection f x)).symm

private theorem pullbackSection_square {X X₀ Y Y₀ : Scheme.{u}}
    {r : X₀ ⟶ X} {s : Y₀ ⟶ Y} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (h : s ≫ a = a₀ ≫ r) {M : X.Modules} {U : X.Opens} (x : Γ(M, U))
    (hU : s ⁻¹ᵁ a ⁻¹ᵁ U ≤ a₀ ⁻¹ᵁ r ⁻¹ᵁ U) :
    let e := (Scheme.Modules.pullbackComp s a).app M ≪≫
      (Scheme.Modules.pullbackCongr h).app M ≪≫ ((Scheme.Modules.pullbackComp a₀ r).app M).symm
    e.hom.app (s ⁻¹ᵁ a ⁻¹ᵁ U) (pullbackSection s (pullbackSection a x)) =
      restrictModule hU (pullbackSection a₀ (pullbackSection r x)) := by
  let V := s ⁻¹ᵁ a ⁻¹ᵁ U
  let W := a₀ ⁻¹ᵁ r ⁻¹ᵁ U
  let t := (Scheme.Modules.pullbackComp a₀ r).inv.app M
  let b := (Scheme.Modules.pullbackCongr h).hom.app M
  let k := (Scheme.Modules.pullbackComp s a).hom.app M
  change t.app V (b.app V (k.app V (pullbackSection s (pullbackSection a x)))) = _
  calc
    _ = t.app V (b.app V (pullbackSection (s ≫ a) x)) :=
      congrArg (fun y => t.app V (b.app V y)) (pullbackSection_comp_hom s a x)
    _ = t.app V (restrictModule hU (pullbackSection (a₀ ≫ r) x)) :=
      congrArg (fun y => t.app V y) (pullbackSection_congr h x hU)
    _ = restrictModule hU (t.app W (pullbackSection (a₀ ≫ r) x)) :=
      (restrictModule_app t hU _).symm
    _ = _ := congrArg (restrictModule hU) (pullbackSection_comp_inv a₀ r x)

private theorem trans_iso_app {X : Scheme.{u}} {A B C D : X.Modules}
    (p : A ≅ C) (q : B ≅ D) (j : C ≅ D) (V : X.Opens) (x : Γ(A, V)) (y : Γ(B, V))
    (h : j.hom.app V (p.hom.app V x) = q.hom.app V y) :
    (p ≪≫ j ≪≫ q.symm).hom.app V x = y := by
  calc
    _ = q.inv.app V (j.hom.app V (p.hom.app V x)) := rfl
    _ = q.inv.app V (q.hom.app V y) := congrArg (fun z => q.inv.app V z) h
    _ = (q.hom ≫ q.inv).app V y := rfl
    _ = y := by rw [q.hom_inv_id]; rfl

/-- Matching sections on the reduction still match under the transported isomorphism.
Source: Mathlib at fc4f59e5, `Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr`,
with naturality of the pullback adjunction unit. -/
theorem pullbackReducedLineIso_app_pullbackSection {X X₀ Y Y₀ : Scheme.{u}}
    {r : X₀ ⟶ X} {s : Y₀ ⟶ Y} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (h : s ≫ a = a₀ ≫ r) {M N : X.Modules} {U : X.Opens}
    (e : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)
    {m : Γ(M, U)} {n : Γ(N, U)}
    (he : e.hom.app (r ⁻¹ᵁ U) (pullbackSection r m) = pullbackSection r n) :
    (pullbackReducedLineIso h e).hom.app (s ⁻¹ᵁ a ⁻¹ᵁ U)
        (pullbackSection s (pullbackSection a m)) =
      pullbackSection s (pullbackSection a n) := by
  let comparison (L : X.Modules) :=
    (Scheme.Modules.pullbackComp s a).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L ≪≫
      ((Scheme.Modules.pullbackComp a₀ r).app L).symm
  have hU : s ⁻¹ᵁ a ⁻¹ᵁ U ≤ a₀ ⁻¹ᵁ r ⁻¹ᵁ U :=
    le_of_eq (congrArg (fun f : Y₀ ⟶ X => f ⁻¹ᵁ U) h)
  let V := s ⁻¹ᵁ a ⁻¹ᵁ U
  let W := a₀ ⁻¹ᵁ r ⁻¹ᵁ U
  let j := (Scheme.Modules.pullback a₀).mapIso e
  let m' := pullbackSection s (pullbackSection a m)
  let n' := pullbackSection s (pullbackSection a n)
  have hj : j.hom.app V ((comparison M).hom.app V m') = (comparison N).hom.app V n' := by
    calc
      _ = j.hom.app V (restrictModule hU (pullbackSection a₀ (pullbackSection r m))) :=
        congrArg (fun z => j.hom.app V z) (pullbackSection_square h m hU)
      _ = restrictModule hU (j.hom.app W (pullbackSection a₀ (pullbackSection r m))) :=
        (restrictModule_app j.hom hU _).symm
      _ = restrictModule hU (pullbackSection a₀ (pullbackSection r n)) :=
        congrArg (restrictModule hU) ((app_pullbackSection a₀ e.hom _).trans
          (congrArg (pullbackSection a₀) he))
      _ = _ := (pullbackSection_square h n hU).symm
  unfold pullbackReducedLineIso
  exact trans_iso_app (comparison M) (comparison N) j V m' n' hj

private theorem isFrameOn_map_iso_iff {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) {U : X.Opens} (m : Γ(M, U)) :
    Scheme.Modules.IsFrameOn (e.hom.app U m) U ↔ Scheme.Modules.IsFrameOn m U := by
  refine ⟨fun h => ?_, fun h => h.map_iso e⟩
  have h' := h.map_iso e.symm
  change Scheme.Modules.IsFrameOn (e.inv.app U (e.hom.app U m)) U at h'
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
    Scheme.Modules.Hom.id_app] at h'
  exact h'

private theorem isFrameOn_pullbackSection_openImmersion {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {M : X.Modules} {U : X.Opens} (m : Γ(M, U))
    (hU : U ≤ f.opensRange) :
    Scheme.Modules.IsFrameOn (pullbackSection f m) (f ⁻¹ᵁ U) ↔
      Scheme.Modules.IsFrameOn m U := by
  let V := f ⁻¹ᵁ U
  let m' : Γ(M.restrict f, V) := ((Scheme.Modules.restrictAdjunction f).unit.app M).app U m
  let e := (Scheme.Modules.restrictFunctorIsoPullback f).app M
  have he : e.hom.app V m' = pullbackSection f m := by
    have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction f) M
    exact congrArg (fun k => Scheme.Modules.Hom.app k U m) h
  rw [← he, isFrameOn_map_iso_iff]
  have hV : f ''ᵁ V = U :=
    (f.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hU)
  have hb (W : Y.Opens) (hWV : W ≤ V) :
      Function.Bijective (fun g : Γ(Y, W) => g • restrictModule hWV m') ↔
        Function.Bijective (fun g : Γ(X, f ''ᵁ W) =>
          g • restrictModule ((f.image_mono hWV).trans (f.image_preimage_le U)) m) := by
    have hbij := ConcreteCategory.bijective_of_isIso (f.appIso W).inv
    have hcomp : (fun g : Γ(Y, W) => g • restrictModule hWV m') =
        (fun g : Γ(X, f ''ᵁ W) =>
          g • restrictModule ((f.image_mono hWV).trans (f.image_preimage_le U)) m) ∘
          (f.appIso W).inv := by
      funext g
      change (f.appIso W).inv g • restrictModule (M := M) (f.image_mono hWV)
          (restrictModule (f.image_preimage_le U) m) =
        (f.appIso W).inv g • restrictModule ((f.image_mono hWV).trans
          (f.image_preimage_le U)) m
      rw [restrictModule_comp]
    rw [hcomp]
    exact Function.Bijective.of_comp_iff _ hbij
  constructor
  · intro hm W hWU _
    have hW : f ''ᵁ (f ⁻¹ᵁ W) = W :=
      (f.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr (hWU.trans hU))
    obtain ⟨W', rfl⟩ : ∃ W', f ''ᵁ W' = W := ⟨_, hW⟩
    have hWV : W' ≤ V := (f.image_le_image_iff W' V).mp (hWU.trans hV.ge)
    exact (hb W' hWV).mp (hm hWV hWV)
  · intro hm W hWV _
    exact (hb W hWV).mpr (hm ((f.image_mono hWV).trans (f.image_preimage_le U))
      ((f.image_mono hWV).trans (f.image_preimage_le U)))

/-- The induced section of the pullback of a framed module is a frame on the inverse image.
Source: NYLL at 21896ca9, `Scheme.Modules.bijective_smul_unit_app_of_bijective_smul`,
ported in `PullbackFrame.lean`. -/
theorem isFrameOn_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M : X.Modules} {U : X.Opens} {m : Γ(M, U)}
    (hm : Scheme.Modules.IsFrameOn m U) :
    Scheme.Modules.IsFrameOn (pullbackSection f m) (f ⁻¹ᵁ U) := by
  let V := f ⁻¹ᵁ U
  let f' := f ∣_ U
  have hmU : Scheme.Modules.IsFrameOn (pullbackSection U.ι m) (U.ι ⁻¹ᵁ U) :=
    (isFrameOn_pullbackSection_openImmersion U.ι m (le_of_eq U.opensRange_ι.symm)).mpr hm
  have frame_top {T Z : Scheme.{u}} (p : Z ⟶ T) {L : T.Modules}
      {W : T.Opens} (hW : W = ⊤) {z : Γ(L, W)} (hz : Scheme.Modules.IsFrameOn z W) :
      Scheme.Modules.IsFrameOn (pullbackSection p z) (p ⁻¹ᵁ W) := by
    subst W
    intro O hO _
    exact Scheme.Modules.bijective_smul_unit_app_of_bijective_smul p L z
      (fun W' hW' => hz hW' hW') O hO
  have hn := frame_top f' U.ι_preimage_self hmU
  have hV : V.ι ⁻¹ᵁ V = f' ⁻¹ᵁ U.ι ⁻¹ᵁ U :=
    congrArg (fun k : V.toScheme ⟶ X => k ⁻¹ᵁ U) (morphismRestrict_ι f U).symm
  let e := (Scheme.Modules.pullbackComp V.ι f).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp f' U.ι).app M).symm
  have hframe :
      Scheme.Modules.IsFrameOn (restrictModule hV.le
        (pullbackSection f' (pullbackSection U.ι m))) (V.ι ⁻¹ᵁ V) :=
    (hn.map (homOfLE hV.le)).mono hV.le
  have he : e.hom.app (V.ι ⁻¹ᵁ V) (pullbackSection V.ι (pullbackSection f m)) =
      restrictModule hV.le (pullbackSection f' (pullbackSection U.ι m)) :=
    pullbackSection_square (morphismRestrict_ι f U).symm m hV.le
  rw [← he, isFrameOn_map_iso_iff] at hframe
  exact (isFrameOn_pullbackSection_openImmersion V.ι _ (le_of_eq V.opensRange_ι.symm)).mp hframe

private theorem restrictModule_smul {X : Scheme.{u}} {M : X.Modules} {V U : X.Opens}
    (h : V ≤ U) (g : Γ(X, U)) (m : Γ(M, U)) :
    restrictModule h (g • m) = restrictSection h g • restrictModule h m :=
  M.map_smul (homOfLE h) g m

private theorem isFrameOn_unit_smul {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {m : Γ(M, U)} (hm : Scheme.Modules.IsFrameOn m U) (v : Γ(X, U)ˣ) :
    Scheme.Modules.IsFrameOn ((v : Γ(X, U)) • m) U := by
  intro W hW _
  let w := Units.map (restrictSection hW).toMonoidHom v
  have hcomp : (fun g : Γ(X, W) => g • restrictModule hW ((v : Γ(X, U)) • m)) =
      (fun g : Γ(X, W) => g • restrictModule hW m) ∘ (fun g => g * (w : Γ(X, W))) := by
    funext g
    change g • restrictModule hW ((v : Γ(X, U)) • m) = (g * ↑w) • restrictModule hW m
    rw [restrictModule_smul, mul_smul]
    rfl
  rw [hcomp]
  exact (hm hW hW).comp (Units.mulRight_bijective w)

private theorem exists_unit_smul_eq {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {m n : Γ(M, U)} (hm : Scheme.Modules.IsFrameOn m U) (hn : Scheme.Modules.IsFrameOn n U) :
    ∃ v : Γ(X, U)ˣ, (v : Γ(X, U)) • m = n := by
  have hbij (z : Γ(M, U)) (hz : Scheme.Modules.IsFrameOn z U) :
      Function.Bijective (fun g : Γ(X, U) => g • z) := by
    have h := hz le_rfl le_rfl
    change Function.Bijective (fun g : Γ(X, U) => g • restrictModule le_rfl z) at h
    rw [restrictModule_refl] at h
    exact h
  obtain ⟨a, ha⟩ := (hbij m hm).2 n
  obtain ⟨b, hb⟩ := (hbij n hn).2 m
  change a • m = n at ha
  change b • n = m at hb
  have hab : a * b = 1 := (hbij m hm).1 (by
    change (a * b) • m = (1 : Γ(X, U)) • m
    rw [mul_comm, mul_smul, ha, hb, one_smul])
  have hunit := IsUnit.of_mul_eq_one b hab
  exact ⟨hunit.unit, by rw [hunit.unit_spec, ha]⟩

/-- An isomorphism on the reduction identifies the frames of some common open cover.
Source: Stacks Project (2026), Lemmas 17.25.4 (Tag 01CR), 26.11.2 (Tag 01IT), and
37.4.1 (Tag 0C6R), for local frames, affine refinement, and lifting the change of frame
(checked against source). -/
theorem exists_affineCover_matchingFrames {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥)
    (M N : X.Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (e : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N) :
    ∃ (U : X → X.Opens) (m : ∀ i, Γ(M, U i)) (n : ∀ i, Γ(N, U i)),
      iSup U = ⊤ ∧
      (∀ i, Scheme.Modules.IsFrameOn (m i) (U i)) ∧
      (∀ i, Scheme.Modules.IsFrameOn (n i) (U i)) ∧
      (∀ i, e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) = pullbackSection r (n i)) := by
  obtain ⟨U, m, n, hU, hAff, hm, hn⟩ := exists_affineCover_frames M N hM hN
  have lifts (i : X) : ∃ v : Γ(X, U i)ˣ,
      e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) =
        pullbackSection r ((v : Γ(X, U i)) • n i) := by
    have hm₀ := (isFrameOn_pullbackSection r (hm i)).map_iso e
    have hn₀ := isFrameOn_pullbackSection r (hn i)
    obtain ⟨v₀, hv₀⟩ := exists_unit_smul_eq hn₀ hm₀
    obtain ⟨v, hv⟩ := affine_units_surjective r hr (U i) (hAff i) v₀
    have hval : (r.app (U i)).hom (v : Γ(X, U i)) = (v₀ : Γ(X₀, r ⁻¹ᵁ U i)) :=
      congrArg Units.val hv
    exact ⟨v, by rw [pullbackSection_smul, hval, hv₀]⟩
  choose v hv using lifts
  exact ⟨U, m, fun i => (v i : Γ(X, U i)) • n i, hU, hm,
    fun i => isFrameOn_unit_smul (hn i) (v i), hv⟩

/-- The transition functions that relate a family of sections on overlapping opens.
Source: Stacks Project (2026), proof of Lemma 20.6.1 (Tag 09NT), for the change-of-frame
equation on an overlap (checked against source). -/
def FrameTransitions {X : Scheme.{u}} {M : X.Modules} {I : Type u}
    {U : I → X.Opens} (m : ∀ i, Γ(M, U i)) (c : Scheme.Modules.UnitCocycle U) : Prop :=
  ∀ i j, M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (m j) =
    c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (m i)

/-- Pulling back a family of sections pulls back all its transition functions.
Source: NYLL at 21896ca9, `Scheme.Modules.UnitCocycle.comap` in `GlueOfCocycle.lean`
and `FramePullback.eta` in `PullbackFrame.lean`. -/
theorem pullback_frameTransitions {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    {I : Type u} {U : I → X.Opens} {m : ∀ i, Γ(M, U i)} {c : Scheme.Modules.UnitCocycle U}
    (h : FrameTransitions m c) :
    FrameTransitions (fun i => pullbackSection f (m i)) (c.comap f) := by
  intro i j
  let h₁ : U i ⊓ U j ≤ U i := inf_le_left
  let h₂ : U i ⊓ U j ≤ U j := inf_le_right
  have hij : restrictModule h₂ (m j) = c.u i j • restrictModule h₁ (m i) := h i j
  have ht := congrArg (fun x : Γ(M, U i ⊓ U j) => pullbackSection f x) hij
  rw [pullbackSection_smul, ← restrictModule_pullbackSection f h₂ (m j),
    ← restrictModule_pullbackSection f h₁ (m i)] at ht
  exact ht

/-- Matching frames give equal transition functions on the reduction.
Source: Stacks Project (2026), proof of Lemma 20.6.1 (Tag 09NT), for uniqueness of a
change of frame (checked against source). -/
theorem app_eq_of_matchingFrames {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    {M N : X.Modules} {I : Type u} {U : I → X.Opens}
    {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)} (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {cM cN : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m cM) (hN : FrameTransitions n cN)
    (e : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)
    (he : ∀ i, e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) = pullbackSection r (n i))
    (i j : I) :
    (r.app (U i ⊓ U j)).hom (cM.u i j) = (r.app (U i ⊓ U j)).hom (cN.u i j) := by
  let V := r ⁻¹ᵁ (U i ⊓ U j)
  let hi : V ≤ r ⁻¹ᵁ U i := r.preimage_mono inf_le_left
  let hj : V ≤ r ⁻¹ᵁ U j := r.preimage_mono inf_le_right
  have hm' : restrictModule hj (pullbackSection r (m j)) =
      (r.app (U i ⊓ U j)).hom (cM.u i j) • restrictModule hi (pullbackSection r (m i)) :=
    pullback_frameTransitions r hM i j
  have hn' : restrictModule hj (pullbackSection r (n j)) =
      (r.app (U i ⊓ U j)).hom (cN.u i j) • restrictModule hi (pullbackSection r (n i)) :=
    pullback_frameTransitions r hN i j
  have he' := congrArg (fun z => e.hom.app V z) hm'
  rw [Scheme.Modules.Hom.app_smul, ← restrictModule_app, he j, ← restrictModule_app, he i] at he'
  exact ((isFrameOn_pullbackSection r (hn i)) hi hi).1 (he'.symm.trans hn')

/-- The ratio of two transition cocycles multiplies the second back to the first.
Source: NYLL at 21896ca9, `Scheme.Modules.UnitCocycle.mul` and `Scheme.Modules.UnitCocycle.mul_symm`,
ported in `GlueOfCocycle.lean`. -/
theorem exists_ratioUnitCocycle {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
    (cM cN : Scheme.Modules.UnitCocycle U) :
    ∃ c : Scheme.Modules.UnitCocycle U, ∀ i j, c.u i j * cN.u i j = cM.u i j := by
  let cInv : Scheme.Modules.UnitCocycle U :=
    { u := fun i j => restrictSection (le_of_eq (inf_comm (U i) (U j))) (cN.u j i)
      refl := fun i => by rw [cN.refl, map_one]
      cocycle := fun i j k => by
        let V := U i ⊓ U j ⊓ U k
        let hi : V ≤ U i := inf_le_left.trans inf_le_left
        let hj : V ≤ U j := inf_le_left.trans inf_le_right
        let hk : V ≤ U k := inf_le_right
        change
          Scheme.Modules.GlueOfCocycle.rO (le_inf hi hj)
            (Scheme.Modules.GlueOfCocycle.rO (le_of_eq (inf_comm (U i) (U j))) (cN.u j i)) *
          Scheme.Modules.GlueOfCocycle.rO (le_inf hj hk)
            (Scheme.Modules.GlueOfCocycle.rO (le_of_eq (inf_comm (U j) (U k))) (cN.u k j)) =
          Scheme.Modules.GlueOfCocycle.rO (le_inf hi hk)
            (Scheme.Modules.GlueOfCocycle.rO (le_of_eq (inf_comm (U i) (U k))) (cN.u k i))
        rw [Scheme.Modules.GlueOfCocycle.rO_rO, Scheme.Modules.GlueOfCocycle.rO_rO,
          Scheme.Modules.GlueOfCocycle.rO_rO, mul_comm]
        exact cN.cocycle_le k j i (le_inf hk hj) (le_inf hj hi) (le_inf hk hi) }
  refine ⟨cM.mul cInv, fun i j => ?_⟩
  change (cM.u i j * cInv.u i j) * cN.u i j = cM.u i j
  have h : cN.u i j * cInv.u i j = 1 := cN.mul_symm i j
  rw [mul_assoc, mul_comm (cInv.u i j), h, mul_one]

/-- A family of local frames gives multiplicative transition coefficients on the overlaps.
Source: Stacks Project (2026), proof of Lemma 20.6.1 (Tag 09NT), for the torsor of
local frames and uniqueness of the transition coefficients (checked against source). -/
theorem exists_frameUnitCocycle {X : Scheme.{u}} {M : X.Modules} {I : Type u}
    {U : I → X.Opens} (m : ∀ i, Γ(M, U i))
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i)) :
    ∃ c : Scheme.Modules.UnitCocycle U, ∀ i j,
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (m j) =
        c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (m i) := by
  have h (i j : I) : ∃ v : Γ(X, U i ⊓ U j),
      restrictModule inf_le_right (m j) = v • restrictModule inf_le_left (m i) := by
    obtain ⟨v, hv⟩ := (hm i inf_le_left inf_le_left).2
      (restrictModule (inf_le_right : U i ⊓ U j ≤ U j) (m j))
    exact ⟨v, hv.symm⟩
  choose v hv using h
  have hrestrict (i j : I) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) :
      restrictModule hj (m j) = restrictSection (le_inf hi hj) (v i j) •
        restrictModule hi (m i) := by
    have h' := congrArg (restrictModule (le_inf hi hj)) (hv i j)
    change restrictModule (le_inf hi hj) (restrictModule inf_le_right (m j)) =
      restrictModule (le_inf hi hj) (v i j • restrictModule inf_le_left (m i)) at h'
    rw [show restrictModule (le_inf hi hj) (v i j • restrictModule inf_le_left (m i)) =
        restrictSection (le_inf hi hj) (v i j) •
          restrictModule (le_inf hi hj) (restrictModule inf_le_left (m i)) from
      M.map_smul (homOfLE (le_inf hi hj)) _ _, restrictModule_comp, restrictModule_comp] at h'
    exact h'
  refine ⟨⟨v, ?_, ?_⟩, hv⟩
  · intro i
    apply (hm i (inf_le_left : U i ⊓ U i ≤ U i) inf_le_left).1
    change v i i • restrictModule inf_le_left (m i) = 1 • restrictModule inf_le_left (m i)
    rw [one_smul]
    exact (hv i i).symm
  · intro i j k
    let V := U i ⊓ U j ⊓ U k
    let hi : V ≤ U i := inf_le_left.trans inf_le_left
    let hj : V ≤ U j := inf_le_left.trans inf_le_right
    let hk : V ≤ U k := inf_le_right
    apply (hm i hi hi).1
    change (restrictSection (le_inf hi hj) (v i j) * restrictSection (le_inf hj hk) (v j k)) •
        restrictModule hi (m i) =
      restrictSection (le_inf hi hk) (v i k) • restrictModule hi (m i)
    rw [mul_comm, mul_smul, ← hrestrict i j V hi hj, ← hrestrict j k V hj hk,
      ← hrestrict i k V hi hk]

private def frameLinearEquiv {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens}
    {m : Γ(M, U)} (hm : Scheme.Modules.IsFrameOn m U) (h : V ≤ U) :
    Γ(X, V) ≃ₗ[Γ(X, V)] Γ(M, V) :=
  LinearEquiv.ofBijective
    { toFun := fun g => g • restrictModule h m
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
    (hm h h)

private def frameComparison {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
    {m : Γ(M, U)} {n : Γ(N, U)}
    (hm : Scheme.Modules.IsFrameOn m U) (hn : Scheme.Modules.IsFrameOn n U) (h : V ≤ U) :
    Γ(M, V) ≃ₗ[Γ(X, V)] Γ(N, V) :=
  (frameLinearEquiv hm h).symm.trans (frameLinearEquiv hn h)

private theorem frameComparison_smul {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
    {m : Γ(M, U)} {n : Γ(N, U)}
    (hm : Scheme.Modules.IsFrameOn m U) (hn : Scheme.Modules.IsFrameOn n U)
    (h : V ≤ U) (g : Γ(X, V)) :
    frameComparison hm hn h (g • restrictModule h m) = g • restrictModule h n := by
  change frameLinearEquiv hn h ((frameLinearEquiv hm h).symm (frameLinearEquiv hm h g)) =
    frameLinearEquiv hn h g
  rw [LinearEquiv.symm_apply_apply]

private theorem frameComparison_restrict {X : Scheme.{u}} {M N : X.Modules} {U V W : X.Opens}
    {m : Γ(M, U)} {n : Γ(N, U)}
    (hm : Scheme.Modules.IsFrameOn m U) (hn : Scheme.Modules.IsFrameOn n U)
    (h : V ≤ U) (k : W ≤ V) (x : Γ(M, V)) :
    restrictModule k (frameComparison hm hn h x) =
      frameComparison hm hn (k.trans h) (restrictModule k x) := by
  obtain ⟨g, hg⟩ := (hm h h).2 x
  change g • restrictModule h m = x at hg
  rw [← hg, frameComparison_smul, restrictModule_smul, restrictModule_smul,
    restrictModule_comp, restrictModule_comp, frameComparison_smul]

private theorem FrameTransitions.restrict {X : Scheme.{u}} {M : X.Modules}
    {I : Type u} {U : I → X.Opens} {m : ∀ i, Γ(M, U i)} {c : Scheme.Modules.UnitCocycle U}
    (h : FrameTransitions m c) (i j : I) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) :
    restrictModule hj (m j) = restrictSection (le_inf hi hj) (c.u i j) • restrictModule hi (m i) := by
  have h' := congrArg (restrictModule (le_inf hi hj)) (h i j)
  change restrictModule (le_inf hi hj) (restrictModule inf_le_right (m j)) =
    restrictModule (le_inf hi hj) (c.u i j • restrictModule inf_le_left (m i)) at h'
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at h'
  exact h'

private theorem frameComparison_agree {X : Scheme.{u}} {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m c) (hN : FrameTransitions n c)
    (i j : I) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (x : Γ(M, V)) :
    frameComparison (hm i) (hn i) hi x = frameComparison (hm j) (hn j) hj x := by
  obtain ⟨g, hg⟩ := (hm j hj hj).2 x
  change g • restrictModule hj (m j) = x at hg
  have hm' := hM.restrict i j hi hj
  have hn' := hN.restrict i j hi hj
  rw [← hg, frameComparison_smul]
  calc
    _ = frameComparison (hm i) (hn i) hi ((g * restrictSection (le_inf hi hj) (c.u i j)) •
          restrictModule hi (m i)) := by rw [hm', mul_smul]
    _ = _ := by rw [frameComparison_smul, mul_smul, ← hn']

private abbrev HomFamily {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :=
  PresheafOfModules.InternalHom.naturalFamilies (R := X.presheaf) M.val N.val (op U)

private def frameHomFamily {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {m : Γ(M, U)} {n : Γ(N, U)}
    (hm : Scheme.Modules.IsFrameOn m U) (hn : Scheme.Modules.IsFrameOn n U) :
    HomFamily M N U :=
  ⟨fun _ i => (frameComparison hm hn i.unop.le).toLinearMap,
    fun _ _ i j x => frameComparison_restrict hm hn i.unop.le j.unop.le x⟩

private def globalHomOfFamily {X : Scheme.{u}} {M N : X.Modules}
    (t : HomFamily M N ⊤) : M ⟶ N :=
  ⟨{ app := fun V => ModuleCat.ofHom (t.1 (homOfLE (le_top : V.unop ≤ ⊤)).op)
     naturality := fun {V W} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       exact (t.2 (homOfLE (le_top : V.unop ≤ ⊤)).op f x).symm }⟩

/-- If the transition functions agree, the comparisons between the local frames glue.
Source: NYLL at 21896ca9, `PresheafOfModules.isSheaf_ihomObj` in `InternalHomSheaf.lean`,
and Mathlib at fc4f59e5, `TopCat.Sheaf.existsUnique_gluing'`. -/
theorem exists_iso_of_matching_frameTransitions {X : Scheme.{u}} {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m c) (hN : FrameTransitions n c) :
    ∃ e : M ≅ N, ∀ i, e.hom.app (U i) (m i) = n i := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
    ⟨(PresheafOfModules.ihomObj (R := X.presheaf) M.val N.val).presheaf,
      PresheafOfModules.isSheaf_ihomObj M.val N.val N.isSheaf⟩
  let t (i : I) : F.1.obj (op (U i)) := frameHomFamily (hm i) (hn i)
  have hcompat : TopCat.Presheaf.IsCompatible F.1 U t := by
    intro i j
    apply PresheafOfModules.InternalHom.naturalFamilies_ext
    intro V f x
    exact frameComparison_agree hm hn hM hN i j
      (f.unop.le.trans inf_le_left) (f.unop.le.trans inf_le_right) x
  obtain ⟨z, hz, _⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU.ge t hcompat
  let j := globalHomOfFamily (show HomFamily M N ⊤ from z)
  have hj (i : I) (V : X.Opens) (hV : V ≤ U i) (x : Γ(M, V)) :
      j.app V x = frameComparison (hm i) (hn i) hV x := by
    have h : (F.1.map (homOfLE (le_top : U i ≤ ⊤)).op z : HomFamily M N (U i)) =
        frameHomFamily (hm i) (hn i) := hz i
    exact congrArg (fun a : HomFamily M N (U i) => a.1 (homOfLE hV).op x) h
  have : IsIso j := j.isIso_of_isIso_app_of_iSup_eq_top U hU fun i V hV =>
    (ConcreteCategory.isIso_iff_bijective (j.app V)).mpr
      (show Function.Bijective (fun x => j.app V x) from
        (funext (hj i V hV)) ▸ (frameComparison (hm i) (hn i) hV).bijective)
  refine ⟨asIso j, fun i => ?_⟩
  have h := frameComparison_smul (hm i) (hn i) le_rfl (1 : Γ(X, U i))
  rw [one_smul, one_smul, restrictModule_refl, restrictModule_refl] at h
  exact (hj i (U i) le_rfl (m i)).trans h

/-- A morphism of modules with a frame cover is determined by its values on the frames.
Source: Mathlib at fc4f59e5, `TopCat.Sheaf.eq_of_locally_eq'`, applied after determining
each local morphism by a generator. -/
theorem hom_ext_of_frameCover {X : Scheme.{u}} {M N : X.Modules} {I : Type u}
    {U : I → X.Opens} (hU : iSup U = ⊤) {m : ∀ i, Γ(M, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i)) {j k : M ⟶ N}
    (h : ∀ i, j.app (U i) (m i) = k.app (U i) (m i)) : j = k := by
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  let W (i : I) := V ⊓ U i
  have hV : V ≤ iSup W := by
    change V ≤ ⨆ i, V ⊓ U i
    rw [← inf_iSup_eq, hU, inf_top_eq]
  apply TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ :
    TopCat.Sheaf AddCommGrpCat (TopCat.of X)) W V (fun _ => homOfLE inf_le_left) hV
  intro i
  let hi : W i ≤ U i := inf_le_right
  let hW : W i ≤ V := inf_le_left
  obtain ⟨g, hg⟩ := (hm i hi hi).2 (restrictModule hW x)
  change g • restrictModule hi (m i) = restrictModule hW x at hg
  change restrictModule hW (j.app V x) = restrictModule hW (k.app V x)
  rw [restrictModule_app, restrictModule_app, ← hg, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul, ← restrictModule_app j hi, ← restrictModule_app k hi, h i]

private theorem exists_frameUnits_of_iso {X : Scheme.{u}} {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c cM cN : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m cM)
    (hN : FrameTransitions n cN) (hRatio : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (e : M ≅ N) :
    ∃ v : ∀ i, Γ(X, U i)ˣ,
      (∀ i, e.hom.app (U i) (m i) = (v i : Γ(X, U i)) • n i) ∧
      ∀ i j, restrictSection inf_le_left (v i) * c.u i j =
        restrictSection inf_le_right (v j) := by
  have h (i : I) : ∃ v : Γ(X, U i)ˣ, (v : Γ(X, U i)) • n i = e.hom.app (U i) (m i) :=
    exists_unit_smul_eq (hn i) ((hm i).map_iso e)
  choose v hv using h
  refine ⟨v, fun i => (hv i).symm, ?_⟩
  intro i j
  let V := U i ⊓ U j
  let hi : V ≤ U i := inf_le_left
  let hj : V ≤ U j := inf_le_right
  have hm' : restrictModule hj (m j) = cM.u i j • restrictModule hi (m i) := hM i j
  have hn' : restrictModule hj (n j) = cN.u i j • restrictModule hi (n i) := hN i j
  have he := congrArg (fun x => e.hom.app V x) hm'
  rw [Scheme.Modules.Hom.app_smul, ← restrictModule_app e.hom hj,
    ← restrictModule_app e.hom hi, ← hv j, ← hv i, restrictModule_smul,
    restrictModule_smul, hn', smul_smul, smul_smul] at he
  have hcoef : restrictSection hj (v j) * cN.u i j =
      cM.u i j * restrictSection hi (v i) := (hn i hi hi).1 he
  apply (cN.isUnit i j).mul_right_cancel
  change (restrictSection hi (v i) * c.u i j) * cN.u i j = _
  rw [mul_assoc, hRatio, mul_comm (restrictSection hi (v i)), hcoef]

private theorem exists_iso_of_frameUnits {X : Scheme.{u}} {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c cM cN : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m cM)
    (hN : FrameTransitions n cN) (hRatio : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (v : ∀ i, Γ(X, U i)ˣ)
    (hv : ∀ i j, restrictSection inf_le_left (v i) * c.u i j = restrictSection inf_le_right (v j)) :
    ∃ e : M ≅ N, ∀ i, e.hom.app (U i) (m i) = (v i : Γ(X, U i)) • n i := by
  let t (i : I) := (v i : Γ(X, U i)) • n i
  have htr : FrameTransitions t cM := by
    intro i j
    let hi : U i ⊓ U j ≤ U i := inf_le_left
    let hj : U i ⊓ U j ≤ U j := inf_le_right
    have hn' : restrictModule hj (n j) = cN.u i j • restrictModule hi (n i) := hN i j
    change restrictModule hj ((v j : Γ(X, U j)) • n j) =
      cM.u i j • restrictModule hi ((v i : Γ(X, U i)) • n i)
    rw [restrictModule_smul, restrictModule_smul, hn', smul_smul, smul_smul, ← hv i j,
      mul_assoc, hRatio, mul_comm (restrictSection hi (v i))]
  exact exists_iso_of_matching_frameTransitions hU hm
    (fun i => isFrameOn_unit_smul (hn i) (v i)) hM htr

/-- For matching frames, the additive ratio obstruction detects lifts of the given isomorphism.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R) and Eq. 20.9.0.1 (Tag 01ED),
for the units sequence in signed Čech coordinates (checked against source). -/
theorem isIdealCoboundary_iff_lift_of_matchingFrames {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c cM cN : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m cM)
    (hN : FrameTransitions n cN) (hRatio : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (hc : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1)
    (e : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)
    (he : ∀ i, e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) = pullbackSection r (n i)) :
    IsIdealCoboundary r U (fun i j => c.u i j - 1) ↔
      ∃ j : M ≅ N, (Scheme.Modules.pullback r).mapIso j = e := by
  rw [isIdealCoboundary_sub_one_iff r hr c hc]
  constructor
  · rintro ⟨v, hred, hv⟩
    obtain ⟨j, hj⟩ := exists_iso_of_frameUnits hU hm hn hM hN hRatio v hv
    refine ⟨j, Iso.ext ?_⟩
    apply hom_ext_of_frameCover (r.iSup_preimage_eq_top hU)
      (fun i => isFrameOn_pullbackSection r (hm i))
    intro i
    change ((Scheme.Modules.pullback r).map j.hom).app (r ⁻¹ᵁ U i)
      (pullbackSection r (m i)) = e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i))
    rw [app_pullbackSection, hj i, pullbackSection_smul, hred i, one_smul, he i]
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv, hcorr⟩ := exists_frameUnits_of_iso hm hn hM hN hRatio j
    refine ⟨v, fun i => ?_, hcorr⟩
    have h := congrArg (fun k => k.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i))) hj
    change ((Scheme.Modules.pullback r).map j.hom).app (r ⁻¹ᵁ U i)
      (pullbackSection r (m i)) = e.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) at h
    rw [app_pullbackSection, hv i, pullbackSection_smul, he i] at h
    apply ((isFrameOn_pullbackSection r (hn i)) le_rfl le_rfl).1
    change (r.app (U i)).hom (v i) • restrictModule le_rfl (pullbackSection r (n i)) =
      (1 : Γ(X₀, r ⁻¹ᵁ U i)) • restrictModule le_rfl (pullbackSection r (n i))
    rw [restrictModule_refl, one_smul]
    exact h

private theorem exists_global_unit_of_matching {X : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} (hU : iSup U = ⊤) (v : ∀ i, Γ(X, U i)ˣ)
    (hv : ∀ i j, restrictSection (V := U i ⊓ U j) inf_le_left (v i : Γ(X, U i)) =
      restrictSection inf_le_right (v j : Γ(X, U j))) :
    ∃ q : Γ(X, ⊤)ˣ, ∀ i, restrictSection le_top (q : Γ(X, ⊤)) = (v i : Γ(X, U i)) := by
  let t (i : I) : Γ(X, U i) := v i
  let tInv (i : I) : Γ(X, U i) := ↑(v i)⁻¹
  have hvInv : TopCat.Presheaf.IsCompatible X.sheaf.1 U tInv := by
    intro i j
    have h : Units.map (restrictSection (inf_le_left : U i ⊓ U j ≤ U i)).toMonoidHom (v i) =
        Units.map (restrictSection (inf_le_right : U i ⊓ U j ≤ U j)).toMonoidHom (v j) :=
      Units.ext (hv i j)
    exact congrArg (fun k : Γ(X, U i ⊓ U j)ˣ => (↑k⁻¹ : Γ(X, U i ⊓ U j))) h
  obtain ⟨f, hf, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU.ge t hv
  obtain ⟨g, hg, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU.ge tInv hvInv
  have hfg : (f : Γ(X, ⊤)) * g = 1 := by
    apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf U ⊤ (fun _ => homOfLE le_top) hU.ge
    intro i
    change restrictSection (le_top : U i ≤ ⊤) (f * g) = restrictSection le_top 1
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) (hf i) (hg i)).trans ((v i).mul_inv)
  have hunit := IsUnit.of_mul_eq_one g hfg
  exact ⟨hunit.unit, fun i => (congrArg (restrictSection le_top) hunit.unit_spec).trans (hf i)⟩

/-- Surjectivity on global units makes the ratio obstruction of isomorphic modules a coboundary.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), for exactness at the reduced
global units and the degree-one ideal term (checked against source). -/
theorem isIdealCoboundary_of_unitSurj_of_frameTransitions {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) {M N : X.Modules}
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    {c cM cN : Scheme.Modules.UnitCocycle U} (hM : FrameTransitions m cM)
    (hN : FrameTransitions n cN) (hRatio : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (hc : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1)
    (hsurj : Function.Surjective (Units.map r.appTop.hom.toMonoidHom))
    (j : M ≅ N) : IsIdealCoboundary r U (fun i j => c.u i j - 1) := by
  obtain ⟨v, _, hv⟩ := exists_frameUnits_of_iso hm hn hM hN hRatio j
  let v₀ (i : I) := Units.map (r.app (U i)).hom.toMonoidHom (v i)
  have hv₀ (i j : I) :
      restrictSection (V := r ⁻¹ᵁ U i ⊓ r ⁻¹ᵁ U j) inf_le_left (v₀ i) =
        restrictSection inf_le_right (v₀ j) := by
    have h := congrArg (r.app (U i ⊓ U j)).hom (hv i j)
    rw [map_mul, hc i j, mul_one, restrict_app, restrict_app] at h
    exact h
  obtain ⟨q₀, hq₀⟩ := exists_global_unit_of_matching (r.iSup_preimage_eq_top hU) v₀ hv₀
  obtain ⟨q, hq⟩ := hsurj q₀
  let w (i : I) := Units.map (restrictSection (le_top : U i ≤ ⊤)).toMonoidHom q⁻¹
  have hqInv : (r.app ⊤).hom (↑q⁻¹ : Γ(X, ⊤)) = (↑q₀⁻¹ : Γ(X₀, ⊤)) :=
    congrArg (fun k : Γ(X₀, ⊤)ˣ => (↑k⁻¹ : Γ(X₀, ⊤))) hq
  have hw (i : I) : (r.app (U i)).hom (w i) = (↑(v₀ i)⁻¹ : Γ(X₀, r ⁻¹ᵁ U i)) := by
    change (r.app (U i)).hom (restrictSection le_top (↑q⁻¹ : Γ(X, ⊤))) = _
    rw [restrict_app, hqInv]
    have h : Units.map (restrictSection (le_top : r ⁻¹ᵁ U i ≤ ⊤)).toMonoidHom q₀ = v₀ i :=
      Units.ext (hq₀ i)
    exact congrArg (fun k : Γ(X₀, r ⁻¹ᵁ U i)ˣ => (↑k⁻¹ : Γ(X₀, r ⁻¹ᵁ U i))) h
  refine (isIdealCoboundary_sub_one_iff r hr c hc).mpr ⟨fun i => v i * w i, ?_, ?_⟩
  · intro i
    change (r.app (U i)).hom ((v i : Γ(X, U i)) * (w i : Γ(X, U i))) = 1
    rw [map_mul, hw i]
    exact (v₀ i).mul_inv
  · intro i j
    have hmatch : restrictSection (V := U i ⊓ U j) inf_le_left (w i) =
        restrictSection inf_le_right (w j) := by
      change Scheme.Modules.GlueOfCocycle.rO inf_le_left
          (Scheme.Modules.GlueOfCocycle.rO le_top (↑q⁻¹ : Γ(X, ⊤))) =
        Scheme.Modules.GlueOfCocycle.rO inf_le_right
          (Scheme.Modules.GlueOfCocycle.rO le_top (↑q⁻¹ : Γ(X, ⊤)))
      rw [Scheme.Modules.GlueOfCocycle.rO_rO, Scheme.Modules.GlueOfCocycle.rO_rO]
    simp only [Units.val_mul, map_mul]
    rw [mul_right_comm, hv i j, hmatch]

#print axioms isIdealCoboundary_iff_lift_of_matchingFrames
#print axioms isIdealCoboundary_of_unitSurj_of_frameTransitions
#print axioms exists_iso_of_matching_frameTransitions
#print axioms hom_ext_of_frameCover
#print axioms exists_affineCover_matchingFrames
#print axioms pullback_frameTransitions
#print axioms app_eq_of_matchingFrames
#print axioms exists_ratioUnitCocycle
#print axioms isFrameOn_pullbackSection
#print axioms pullbackReducedLineIso_app_pullbackSection
#print axioms exists_affineCover_frames
#print axioms exists_frameUnitCocycle
#print axioms affine_units_surjective
#print axioms isIdealCocycle_sub_one
#print axioms isIdealCoboundary_sub_one_iff
#print axioms isIdealCocycle_pullback

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
