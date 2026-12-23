module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicLocalSystemDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
public import HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstant
public import HodgeLean.Foundations.Library.SheafLocalSystem.UniquelyDivisibleSheaf
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections

@[expose] public section

/-!
# The fibre of a parabolic chart: `j_*𝒱` restricted to `π⁻¹(s)` is `j_*𝒱_Z` (unit C11)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474.
Paper silent; standard source: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7
(the trivialization `X ≅ X_0 × S` carrying `D` to `D_0 × S` identifies the fibres; checked against source).

For a chart `C : ParabolicChart π D 𝒱 s` over a locally path-connected base, with `ι : π⁻¹(s) → X` the inclusion
of the fibre and `e : π⁻¹(s) ≅ Z` the homeomorphism given by the chart (`fiberIso`):

* `extNat`: a flat section of `𝒱_Z` over `W' ∖ D_Z` extends, through the flat isomorphism of the chart, to a flat
  section of `𝒱` over `φ⁻¹(V × W') ∖ D`;
* `fiberMor : e⁻¹(j_*𝒱_Z) ⟶ ι⁻¹(j_*𝒱)`, adjoint to extension followed by restriction to the fibre;
* `isIso_fiberMor`: it is an isomorphism; on stalks, injectivity restricts to the slice `φ⁻¹({s} × Z)`
  (`germ_eq_zero_of_germ_extNat`), and surjectivity compares a section near a point of the fibre with the
  extension of its slice over a path-connected neighbourhood of `s` (`exists_extNat_germ`,
  `modelSection_eq_of_preconnected`), which is where local path-connectedness of the base enters;
* `fiberRestrictionSheafHEquiv`: `Hq(π⁻¹(s), ι⁻¹(j_*𝒱)) ≃+ Hq(Z, j_*𝒱_Z)`, with the homeomorphism invariance of
  sheaf cohomology (`HomeomorphCohomology.sheafHEquivOfPullbackIso`);
* `fiberRestriction_sheafH_equiv_model`: the same for a parabolic family at any point of the base (the public
  statement of the fibre step of unit C11);
* `ParabolicLocalSystemProofs.locallyConstantHigherDirectImage_fiber_aux`: the fibre at `b` of the local system of
  a locally constant rational form of `R^q π_*(j_*𝒱)` is `Hq(Z_b, j_*𝒱_{Z_b})`, from the fibre step, the stalk
  comparison `ParabolicLocalSystemProofs.stalk_forget₂_addEquiv` (in `UniquelyDivisibleSheaf`) and F1's proper base
  change at a point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
open HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- A set cut out by a condition on an open subset through a continuous map is open.
Source: Mathlib `IsOpen.isOpenMap_subtype_val`, `Continuous.isOpen_preimage`. -/
theorem isOpen_setOf_exists_mem {T Q : Type} [TopologicalSpace T] [TopologicalSpace Q] {O : Set T}
    (hO : IsOpen O) {g : O → Q} (hg : Continuous g) {W : Set Q} (hW : IsOpen W) :
    IsOpen {p : T | ∃ h : p ∈ O, g ⟨p, h⟩ ∈ W} := by
  have : {p : T | ∃ h : p ∈ O, g ⟨p, h⟩ ∈ W} = Subtype.val '' (g ⁻¹' W) := by
    ext p
    exact ⟨fun ⟨h, hp⟩ ↦ ⟨⟨p, h⟩, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.2, hq⟩⟩
  rw [this]
  exact hO.isOpenMap_subtype_val _ (hg.isOpen_preimage _ hW)

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X}
  {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}

namespace ParabolicChart

variable (C : ParabolicChart π D 𝒱 s)

/-- The open `φ⁻¹(V × W')` of `X`.
Source: `ParabolicChartData`; Mathlib `IsOpen.isOpenMap_subtype_val`. -/
def chartOpen (W' : Opens C.Z) : Opens X :=
  ⟨{x | ∃ h : π x ∈ C.V, (C.φ ⟨x, h⟩).2 ∈ W'},
    isOpen_setOf_exists_mem (C.V.isOpen.preimage π.continuous)
      (continuous_snd.comp C.φ.continuous) W'.isOpen⟩

/-- The open part of `Dᶜ` over `V` whose model coordinate lies in `W₀`.
Source: `ParabolicChartData.toModelComplement`; `isOpen_setOf_exists_mem`. -/
def offOpen (W₀ : Opens ↥(C.DZᶜ : Set C.Z)) : Opens ↥(Dᶜ : Set X) :=
  ⟨{p | ∃ h : π p.1 ∈ C.V, C.toModelComplement ⟨⟨p.1, h⟩, p.2⟩ ∈ W₀},
    isOpen_setOf_exists_mem (O := {p : ↥(Dᶜ : Set X) | π p.1 ∈ C.V})
      ((C.V.isOpen.preimage π.continuous).preimage continuous_subtype_val)
      (C.toModelComplement.continuous.comp (g := C.toModelComplement)
        (f := fun p : {p : ↥(Dᶜ : Set X) | π p.1 ∈ C.V} ↦
          (⟨⟨p.1.1, p.2⟩, p.1.2⟩ : C.Off))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _))
        W₀.isOpen⟩

/-- The point of `Off` over a point of `Dᶜ` lying over `V`.
Source: `ParabolicChartData.Off`. -/
abbrev offPt (p : ↥(Dᶜ : Set X)) (h : π p.1 ∈ C.V) : C.Off := ⟨⟨p.1, h⟩, p.2⟩

/-- Lift of a path of `Dᶜ` staying over `V` to `Off`.
Source: Mathlib `Continuous.subtype_mk`. -/
def liftPath {p q : ↥(Dᶜ : Set X)} (γ : Path p q) (hγ : ∀ t, π (γ t).1 ∈ C.V) :
    Path (C.offPt p (by simpa using hγ 0)) (C.offPt q (by simpa using hγ 1)) where
  toFun t := C.offPt (γ t) (hγ t)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp γ.continuous
  source' := Subtype.ext (Subtype.ext (by simp))
  target' := Subtype.ext (Subtype.ext (by simp))

/-- `liftPath` evaluated.
Source: `liftPath` (definition). -/
@[simp] theorem liftPath_apply {p q : ↥(Dᶜ : Set X)} (γ : Path p q) (hγ : ∀ t, π (γ t).1 ∈ C.V)
    (τ : unitInterval) : C.liftPath γ hγ τ = C.offPt (γ τ) (hγ τ) := rfl

/-- The lift of a path to `Off`, pushed back to `Dᶜ`, is the path.
Source: Mathlib `Path.map_coe`. -/
theorem liftPath_map {p q : ↥(Dᶜ : Set X)} (γ : Path p q) (hγ : ∀ t, π (γ t).1 ∈ C.V) :
    (C.liftPath γ hγ).map C.toComplement.continuous = γ := by
  ext t
  exact congrArg Subtype.val (congrFun (Path.map_coe (C.liftPath γ hγ) C.toComplement.continuous) t)

/-- The inclusion `Dᶜ → X`.
Source: Mathlib `continuous_subtype_val`. -/
abbrev jX : C(↥(Dᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `D_Zᶜ → Z`.
Source: Mathlib `continuous_subtype_val`. -/
abbrev jZ : C(↥(C.DZᶜ : Set C.Z), C.Z) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The flat isomorphism read backwards transports along paths of `Off`.
Source: `d1_LocalSystem.FlatIso.flat`. -/
theorem flatIso_symm_transport {p q : C.Off} (γ : Path.Homotopic.Quotient p q)
    (v : (C.𝒱Z.pullback C.toModelComplement).fiber p) :
    (𝒱.pullback C.toComplement).transport γ ((C.flatIso.equiv p).symm v) =
      (C.flatIso.equiv q).symm ((C.𝒱Z.pullback C.toModelComplement).transport γ v) := by
  apply (C.flatIso.equiv q).injective
  rw [LinearEquiv.apply_symm_apply, ← C.flatIso.flat, LinearEquiv.apply_symm_apply]

/-- Extension of a flat section of `𝒱_Z` over `W' ∖ D_Z` to a flat section of `𝒱` over
`φ⁻¹(V × W') ∖ D`, through the flat isomorphism of the chart.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source); `ParabolicChart.flatIso`. -/
noncomputable def extFun (W' : Opens C.Z) (t : C.𝒱Z.flatSections ((Opens.map (TopCat.ofHom (jZ C))).obj W')) :
    ∀ p : ↥((Opens.map (TopCat.ofHom (jX (D := D)))).obj (C.chartOpen W')), 𝒱.fiber p :=
  fun p ↦ (C.flatIso.equiv (C.offPt p.1 p.2.fst)).symm
    (t.1 ⟨C.toModelComplement (C.offPt p.1 p.2.fst), p.2.snd⟩)

/-- The extension `extFun` of a flat section is flat.
Source: `flatIso_symm_transport`, `liftPath_map`, `d1_LocalSystem.pullback_transport`. -/
theorem extFun_isFlat (W' : Opens C.Z)
    (t : C.𝒱Z.flatSections ((Opens.map (TopCat.ofHom (jZ C))).obj W')) :
    𝒱.IsFlatSection _ (C.extFun W' t) := by
  intro p
  obtain ⟨W₀, hW₀, hpW₀, ht⟩ := t.2 ⟨C.toModelComplement (C.offPt p.1 p.2.fst), p.2.snd⟩
  refine ⟨C.offOpen W₀, fun q hq ↦ ⟨hq.fst, hW₀ hq.snd⟩, ⟨p.2.fst, hpW₀⟩, ?_⟩
  intro y z hy hz γ hγ
  have hV : ∀ τ, π (γ τ).1 ∈ C.V := fun τ ↦ (hγ τ).fst
  have hmap := C.liftPath_map γ hV
  have key : 𝒱.transport (Path.Homotopic.Quotient.mk γ) =
      (𝒱.pullback C.toComplement).transport (Path.Homotopic.Quotient.mk (C.liftPath γ hV)) := by
    rw [d1_LocalSystem.pullback_transport, ← Path.Homotopic.Quotient.mk_map, hmap]
    rfl
  rw [key]
  refine (C.flatIso_symm_transport (Path.Homotopic.Quotient.mk (C.liftPath γ hV)) _).trans ?_
  refine congrArg (C.flatIso.equiv _).symm ?_
  rw [d1_LocalSystem.pullback_transport, ← Path.Homotopic.Quotient.mk_map]
  refine ht _ _ hy.snd hz.snd _ (fun τ ↦ ?_)
  have h1 := (hγ τ).snd
  simpa only [Path.map_coe, Function.comp_apply, liftPath_apply] using h1

/-- `chartOpen` is monotone.
Source: `chartOpen` (definition). -/
theorem chartOpen_mono {W' W'' : Opens C.Z} (h : W'' ≤ W') : C.chartOpen W'' ≤ C.chartOpen W' :=
  fun _ ⟨hx, hx'⟩ ↦ ⟨hx, h hx'⟩

/-- `W' ↦ φ⁻¹(V × W')` as a functor.
Source: Mathlib `Monotone.functor`. -/
def chartOpenFunctor : Opens C.Z ⥤ Opens X := Monotone.functor fun _ _ h ↦ C.chartOpen_mono h

/-- `extFun` as a linear map of flat sections.
Source: `extFun_isFlat`; Mathlib `LinearEquiv.map_add`, `LinearEquiv.map_smul`. -/
noncomputable def extLin (W' : Opens C.Z) :
    C.𝒱Z.flatSections ((Opens.map (TopCat.ofHom (jZ C))).obj W') →ₗ[ℚ]
      𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj (C.chartOpen W')) where
  toFun t := ⟨C.extFun W' t, C.extFun_isFlat W' t⟩
  map_add' t t' := by
    apply Subtype.ext
    funext p
    exact map_add _ _ _
  map_smul' c t := by
    apply Subtype.ext
    funext p
    exact map_smul _ _ _

/-- The extension of sections, natural in `W'`: a morphism from `j_*𝒱_Z` to the composite of
`W' ↦ φ⁻¹(V × W')` with `j_*𝒱`.
Source: `extLin`; the restriction maps of `d1_LocalSystem.toSheaf` are restriction of functions. -/
noncomputable def extNat :
    (complementPushforward C.DZ C.𝒱Z).obj ⟶ C.chartOpenFunctor.op ⋙ (complementPushforward D 𝒱).obj where
  app W' := AddCommGrpCat.ofHom (C.extLin W'.unop).toAddMonoidHom
  naturality W' W'' i := by
    ext t
    apply Subtype.ext
    funext p
    rfl

/-! ### The fibre over the chart's centre -/

/-- Points of the fibre over the centre lie over `V`.
Source: `ParabolicChartData.mem`. -/
theorem mem_V_of_mem_fiber (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) : π y.1 ∈ C.V := by
  have hy : π y.1 = s := y.2
  rw [hy]
  exact C.mem

/-- The fibre `π⁻¹(s)` is in bijection with the model fibre, through the chart.
Source: `ParabolicChartData.fst_φ`; Mathlib `Homeomorph.apply_symm_apply`. -/
noncomputable def fiberEquiv : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s) ≃ C.Z where
  toFun y := (C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩).2
  invFun z := ⟨(C.φ.symm (⟨s, C.mem⟩, z)).1, by
    have h := C.fst_φ (C.φ.symm (⟨s, C.mem⟩, z))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm⟩
  left_inv y := by
    apply Subtype.ext
    have h : C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩ =
        (⟨s, C.mem⟩, (C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩).2) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact (C.fst_φ _).trans y.2
    change (C.φ.symm (⟨s, C.mem⟩, (C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩).2)).1 = y.1
    rw [← h, Homeomorph.symm_apply_apply]
  right_inv z := congrArg Prod.snd (C.φ.apply_symm_apply (⟨s, C.mem⟩, z))

/-- The fibre `π⁻¹(s)` is homeomorphic to the model fibre, through the chart.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source). -/
noncomputable def fiberHomeo : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s) ≃ₜ C.Z :=
  { C.fiberEquiv with
    continuous_toFun := continuous_snd.comp (C.φ.continuous.comp
      (continuous_subtype_val.subtype_mk _))
    continuous_invFun := (continuous_subtype_val.comp (C.φ.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _ }

/-- The inclusion of the fibre.
Source: Ported Stacks `Stacks.subsetInclusion`. -/
abbrev fiberι (π : C(X, S)) (s : S) :
    TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) s) ⟶ TopCat.of X :=
  Stacks.subsetInclusion (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) s)

/-- The chart's homeomorphism of the fibre with the model fibre, in `TopCat`.
Source: Mathlib `TopCat.isoOfHomeo`. -/
noncomputable abbrev fiberIso : TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom π) s) ≅ TopCat.of C.Z :=
  TopCat.isoOfHomeo C.fiberHomeo

/-- `fiberIso` evaluated.
Source: `fiberHomeo` (definition). -/
theorem fiberIso_hom_apply (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) :
    C.fiberIso.hom y = (C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩).2 := rfl

/-- `fiberι` evaluated.
Source: `Stacks.subsetInclusion` (definition). -/
theorem fiberι_apply (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) : (fiberι π s) y = y.1 := rfl

/-- The preimage of `W'` in the fibre under `fiberIso` is the trace of `chartOpen W'`.
Source: `fiberIso_hom_apply`. -/
theorem map_chartOpen_eq (W' : Opens C.Z) :
    (Opens.map C.fiberIso.hom).obj W' = (Opens.map (fiberι π s)).obj (C.chartOpen W') := by
  ext y
  change C.fiberIso.hom y ∈ W' ↔ ∃ h : π ((fiberι π s) y) ∈ C.V, (C.φ ⟨(fiberι π s) y, h⟩).2 ∈ W'
  rw [fiberIso_hom_apply]
  exact ⟨fun h ↦ ⟨C.mem_V_of_mem_fiber y, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The comparison of the two functors `Opens Z ⥤ Opens π⁻¹(s)`, `W' ↦ e⁻¹W'` and
`W' ↦ ι⁻¹φ⁻¹(V × W')`, which agree.
Source: `map_chartOpen_eq`. -/
noncomputable def fiberOpensNat :
    (C.chartOpenFunctor ⋙ Opens.map (fiberι π s)).op ⟶ (Opens.map C.fiberIso.hom).op where
  app W' := (homOfLE (le_of_eq (C.map_chartOpen_eq W'.unop))).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The morphism `j_*𝒱_Z ⟶ e_*(ι⁻¹ j_*𝒱)` on the model fibre: extend a section through the chart,
then restrict it to the fibre.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (unit); `extNat`. -/
noncomputable def fiberNat :
    (complementPushforward C.DZ C.𝒱Z).obj ⟶
      ((TopCat.SheafCohomology.sheafPushforward C.fiberIso.hom).obj
        ((sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱))).obj :=
  C.extNat ≫ Functor.whiskerLeft C.chartOpenFunctor.op
    ((TopCat.SheafCohomology.pullbackAdjunction (fiberι π s)).unit.app
      (complementPushforward D 𝒱)).hom ≫
    Functor.whiskerRight C.fiberOpensNat
      ((sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱)).obj

/-- A point of the fibre in `e⁻¹W'` lies in `chartOpen W'`.
Source: `map_chartOpen_eq`. -/
theorem mem_chartOpen_of_mem (W' : Opens C.Z) (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s))
    (hy : y ∈ (Opens.map C.fiberIso.hom).obj W') : y.1 ∈ C.chartOpen W' := by
  rw [C.map_chartOpen_eq] at hy
  exact hy

/-- The germ of `fiberNat` of a section is the stalk comparison of the germ of its extension.
Source: Ported Stacks `Stacks.Topology.ambientSection_eq_unit`, `Stacks.Topology.germ_ambientSection` (The Stacks
Project, Tag 008H). -/
theorem germ_fiberNat (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W')))
    (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) (hy : y ∈ (Opens.map C.fiberIso.hom).obj W') :
    TopCat.Presheaf.germ ((sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱)).obj
        ((Opens.map C.fiberIso.hom).obj W') y hy (C.fiberNat.app (op W') t) =
      Stacks.Topology.ambientStalkHom (fiberι π s) (complementPushforward D 𝒱) y
        (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') y.1
          (C.mem_chartOpen_of_mem W' y hy) (C.extNat.app (op W') t)) := by
  have hu := Stacks.Topology.ambientSection_eq_unit (fiberι π s) (complementPushforward D 𝒱)
    (C.chartOpen W')
  have h1 : C.fiberNat.app (op W') t =
      ((sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱)).obj.map
        (C.fiberOpensNat.app (op W'))
        (Stacks.Topology.ambientSection (fiberι π s) (complementPushforward D 𝒱)
          (le_refl _) (C.extNat.app (op W') t)) :=
    (congrArg (fun g ↦ ((sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱)).obj.map
        (C.fiberOpensNat.app (op W')) (g (C.extNat.app (op W') t))) hu).symm
  refine (congrArg _ h1).trans ((TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans ?_)
  exact Stacks.Topology.germ_ambientSection (fiberι π s) (complementPushforward D 𝒱)
    (U := C.chartOpen W') (le_refl _) y (by rw [← C.map_chartOpen_eq]; exact hy) _

/-- The comparison morphism `e⁻¹(j_*𝒱_Z) ⟶ ι⁻¹(j_*𝒱)` of sheaves on the fibre.
Source: F1 `TopCat.SheafCohomology.pullbackAdjunction` (adjoint of `fiberNat`). -/
noncomputable def fiberMor :
    (sheafPullback C.fiberIso.hom).obj (complementPushforward C.DZ C.𝒱Z) ⟶
      (sheafPullback (fiberι π s)).obj (complementPushforward D 𝒱) :=
  ((TopCat.SheafCohomology.pullbackAdjunction C.fiberIso.hom).homEquiv _ _).symm
    (ObjectProperty.homMk C.fiberNat)

/-- `fiberMor` on the section of `e⁻¹(j_*𝒱_Z)` induced by a section is `fiberNat`.
Source: Mathlib `CategoryTheory.Adjunction.homEquiv_unit`; ported Stacks `Stacks.Topology.ambientSection_eq_unit`. -/
theorem fiberMor_ambientSection (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W'))) :
    C.fiberMor.hom.app (op ((Opens.map C.fiberIso.hom).obj W'))
        (Stacks.Topology.ambientSection C.fiberIso.hom (complementPushforward C.DZ C.𝒱Z)
          (le_refl _) t) = C.fiberNat.app (op W') t := by
  have hu := Stacks.Topology.ambientSection_eq_unit C.fiberIso.hom
    (complementPushforward C.DZ C.𝒱Z) W'
  have h := (TopCat.SheafCohomology.pullbackAdjunction C.fiberIso.hom).homEquiv_unit
    (complementPushforward C.DZ C.𝒱Z) _ C.fiberMor
  rw [fiberMor, Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun φ ↦ φ.hom.app (op W') t) h
  simp only at h2
  rw [hu]
  exact h2.symm

/-- `fiberMor` on stalks, through the stalk comparisons of the two inverse images.
Source: `germ_fiberNat`, `fiberMor_ambientSection`; ported Stacks `Stacks.Topology.germ_ambientSection`. -/
theorem stalk_fiberMor (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W')))
    (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) (hy : y ∈ (Opens.map C.fiberIso.hom).obj W') :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map C.fiberMor.hom
        (Stacks.Topology.ambientStalkHom C.fiberIso.hom (complementPushforward C.DZ C.𝒱Z) y
          (TopCat.Presheaf.germ (complementPushforward C.DZ C.𝒱Z).obj W' (C.fiberIso.hom y) hy t)) =
      Stacks.Topology.ambientStalkHom (fiberι π s) (complementPushforward D 𝒱) y
        (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') y.1
          (C.mem_chartOpen_of_mem W' y hy) (C.extNat.app (op W') t)) := by
  rw [← Stacks.Topology.germ_ambientSection C.fiberIso.hom (complementPushforward C.DZ C.𝒱Z)
    (U := W') (le_refl _) y hy t]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ y hy C.fiberMor.hom _).trans ?_
  rw [C.fiberMor_ambientSection]
  exact C.germ_fiberNat W' t y hy

/-- The slice `z ↦ φ⁻¹(s, z)` of the chart through the centre.
Source: `ParabolicChartData.φ`. -/
noncomputable def slice : C(C.Z, X) :=
  ⟨fun z ↦ (C.φ.symm (⟨s, C.mem⟩, z)).1,
    continuous_subtype_val.comp (C.φ.symm.continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- The slice lies over `V`.
Source: `slice` (definition). -/
theorem slice_mem_V (z : C.Z) : π (C.slice z) ∈ C.V := (C.φ.symm (⟨s, C.mem⟩, z)).2

/-- The chart coordinates of the slice.
Source: Mathlib `Homeomorph.apply_symm_apply`. -/
theorem φ_slice (z : C.Z) : C.φ ⟨C.slice z, C.slice_mem_V z⟩ = (⟨s, C.mem⟩, z) :=
  C.φ.apply_symm_apply _

/-- The slice inverts `fiberIso`.
Source: `fiberEquiv`. -/
theorem slice_fiberIso (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) :
    C.slice (C.fiberIso.hom y) = y.1 :=
  congrArg Subtype.val (C.fiberEquiv.left_inv y)

/-- The slice avoids `D` off `D_Z`.
Source: `ParabolicChartData.mem_D_iff`, `φ_slice`. -/
theorem slice_notMem {z : C.Z} (hz : z ∉ C.DZ) : C.slice z ∉ D := fun h ↦ by
  have h' := (C.mem_D_iff ⟨C.slice z, C.slice_mem_V z⟩).1 h
  rw [C.φ_slice] at h'
  exact hz h'

/-- A section vanishing at a point vanishes at an equal point.
Source: substitution. -/
theorem eq_zero_of_eq {Y : Type} [TopologicalSpace Y] {L : d1_LocalSystem Y} {U : Opens Y}
    (σ : ∀ y : U, L.fiber y) {a b : U} (hab : a = b) (h : σ a = 0) : σ b = 0 := by
  subst hab
  exact h

/-- **Injectivity on stalks.** If the extension of a section of `j_*𝒱_Z` has zero germ at a point of the fibre, the
section has zero germ at the model point.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source); Mathlib `TopCat.Presheaf.germ_eq`. -/
theorem germ_eq_zero_of_germ_extNat (W' : Opens C.Z)
    (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W')))
    (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) (hy : y ∈ (Opens.map C.fiberIso.hom).obj W')
    (h0 : TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') y.1
      (C.mem_chartOpen_of_mem W' y hy) (C.extNat.app (op W') t) = 0) :
    TopCat.Presheaf.germ (complementPushforward C.DZ C.𝒱Z).obj W' (C.fiberIso.hom y) hy t = 0 := by
  obtain ⟨U₁, hyU₁, iU, iV, hU₁⟩ := TopCat.Presheaf.germ_eq (complementPushforward D 𝒱).obj y.1
    (C.mem_chartOpen_of_mem W' y hy) (C.mem_chartOpen_of_mem W' y hy) (C.extNat.app (op W') t) 0
    (h0.trans (map_zero _).symm)
  let W₁ : Opens C.Z := W' ⊓ ⟨C.slice ⁻¹' U₁, U₁.isOpen.preimage C.slice.continuous⟩
  have hyW₁ : C.fiberIso.hom y ∈ W₁ := ⟨hy, by
    change C.slice (C.fiberIso.hom y) ∈ U₁
    rw [C.slice_fiberIso]
    exact hyU₁⟩
  have hres : (complementPushforward C.DZ C.𝒱Z).obj.map (homOfLE (inf_le_left : W₁ ≤ W')).op t = 0 := by
    apply Subtype.ext
    funext q
    have hq : C.slice q.1.1 ∈ U₁ := q.2.2
    let p : ↥((Opens.map (TopCat.ofHom (jX (D := D)))).obj U₁) :=
      ⟨⟨C.slice q.1.1, C.slice_notMem q.1.2⟩, hq⟩
    have hp := congrArg (fun σ : ToType ((complementPushforward D 𝒱).obj.obj (op U₁)) ↦
      (σ : 𝒱.flatSections _).1 p) hU₁
    simp only [map_zero] at hp
    have hmem : ∃ h : π p.1.1 ∈ C.V, (C.φ ⟨p.1.1, h⟩).2 ∈ W' := (leOfHom iU) hq
    have hp' : (C.flatIso.equiv (C.offPt p.1 hmem.fst)).symm
        (t.1 ⟨C.toModelComplement (C.offPt p.1 hmem.fst), hmem.snd⟩) = 0 := hp
    have hp'' := ((C.flatIso.equiv _).symm.map_eq_zero_iff).1 hp'
    have hab : (⟨C.toModelComplement (C.offPt p.1 hmem.fst), hmem.snd⟩ :
        ↥((Opens.map (TopCat.ofHom (jZ C))).obj W')) = ⟨q.1, q.2.1⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg Prod.snd (C.φ_slice q.1.1)
    have key : t.1 ⟨q.1, q.2.1⟩ = 0 := eq_zero_of_eq t.1 hab hp''
    exact key
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : W₁ ≤ W')) _ hyW₁, hres, map_zero]

/-- The point of `Off` with base coordinate `w` and model coordinate `z`.
Source: `ParabolicChartData.mem_D_iff`. -/
noncomputable def ptOff (w : S) (hw : w ∈ C.V) (z : ↥(C.DZᶜ : Set C.Z)) : C.Off :=
  ⟨C.φ.symm (⟨w, hw⟩, z.1), fun h ↦ z.2 (by
    have h' := (C.mem_D_iff (C.φ.symm (⟨w, hw⟩, z.1))).1 h
    rwa [Homeomorph.apply_symm_apply] at h')⟩

/-- The model coordinate of `ptOff`.
Source: Mathlib `Homeomorph.apply_symm_apply`. -/
theorem toModelComplement_ptOff (w : S) (hw : w ∈ C.V) (z : ↥(C.DZᶜ : Set C.Z)) :
    C.toModelComplement (C.ptOff w hw z) = z :=
  Subtype.ext (congrArg Prod.snd (C.φ.apply_symm_apply _))

/-- `ptOff` is continuous in the base coordinate.
Source: Mathlib `Continuous.subtype_mk`. -/
theorem continuous_ptOff_base (z : ↥(C.DZᶜ : Set C.Z)) :
    Continuous (fun w : ↥(C.V : Set S) ↦ C.ptOff w.1 w.2 z) :=
  (C.φ.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- `ptOff` is continuous in the model coordinate.
Source: Mathlib `Continuous.subtype_mk`. -/
theorem continuous_ptOff_model (w : S) (hw : w ∈ C.V) :
    Continuous (fun z : ↥(C.DZᶜ : Set C.Z) ↦ C.ptOff w hw z) :=
  (C.φ.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The open of `Off` lying over `U`.
Source: `ParabolicChartData.toComplement`. -/
abbrev offU (U : Opens X) : Opens C.Off :=
  (Opens.map (TopCat.ofHom C.toComplement)).obj ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)

/-- A section of `j_*𝒱` over `U`, read through the flat isomorphism on `Off ∩ U`.
Source: `ParabolicChart.flatIso`. -/
noncomputable def modelSection (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)) :
    ∀ p : C.offU U, (C.𝒱Z.pullback C.toModelComplement).fiber p :=
  fun p ↦ C.flatIso.equiv p (σ.1 ⟨C.toComplement p, p.2⟩)

/-- `modelSection` is flat for the pullback of `𝒱_Z`.
Source: `d1_LocalSystem.isFlatSection_comap`, `FlatSectionPaths.isFlatSection_flatIso`. -/
theorem modelSection_isFlat (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)) :
    (C.𝒱Z.pullback C.toModelComplement).IsFlatSection (C.offU U) (C.modelSection U σ) :=
  isFlatSection_flatIso C.flatIso (𝒱.isFlatSection_comap C.toComplement _ σ.2)

/-- Unpacked flatness of `modelSection` along a path of `Off` inside a flatness neighbourhood.
Source: `d1_LocalSystem.pullback_transport`; Mathlib `Path.Homotopic.Quotient.mk_map`. -/
theorem modelSection_transport (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U))
    {N : Opens C.Off} (hNU : N ≤ C.offU U)
    (hN : ∀ (a b : C.Off) (ha : a ∈ N) (hb : b ∈ N) (γ : Path a b), (∀ τ, γ τ ∈ N) →
      (C.𝒱Z.pullback C.toModelComplement).transport (Path.Homotopic.Quotient.mk γ)
        (C.modelSection U σ ⟨a, hNU ha⟩) = C.modelSection U σ ⟨b, hNU hb⟩)
    (a b : C.Off) (ha : a ∈ N) (hb : b ∈ N) (γ : Path a b) (hγ : ∀ τ, γ τ ∈ N) :
    C.𝒱Z.transport (Path.Homotopic.Quotient.mk (γ.map C.toModelComplement.continuous))
      (C.modelSection U σ ⟨a, hNU ha⟩) = C.modelSection U σ ⟨b, hNU hb⟩ := by
  rw [Path.Homotopic.Quotient.mk_map, ← d1_LocalSystem.pullback_transport]
  exact hN a b ha hb γ hγ

/-- The restriction of a section of `j_*𝒱` over `U` to the slice through the centre, read in the
model fibre (moved to the model point along a constant path).
Source: `modelSection`, `FlatSectionPaths.constPath`. -/
noncomputable def sliceSection (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)) (W' : Opens C.Z)
    (hW' : ∀ q : ↥(C.DZᶜ : Set C.Z), q.1 ∈ W' → C.ptOff s C.mem q ∈ C.offU U) :
    ∀ q : ↥((Opens.map (TopCat.ofHom (jZ C))).obj W'), C.𝒱Z.fiber q :=
  fun q ↦ C.𝒱Z.transport
    (Path.Homotopic.Quotient.mk (constPath (C.toModelComplement_ptOff s C.mem q.1)))
    (C.modelSection U σ ⟨C.ptOff s C.mem q.1, hW' q.1 q.2⟩)

/-- `sliceSection` is flat.
Source: `modelSection_transport`, `FlatSectionPaths.mk_constPath_trans`. -/
theorem sliceSection_isFlat (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)) (W' : Opens C.Z)
    (hW' : ∀ q : ↥(C.DZᶜ : Set C.Z), q.1 ∈ W' → C.ptOff s C.mem q ∈ C.offU U) :
    C.𝒱Z.IsFlatSection _ (C.sliceSection U σ W' hW') := by
  intro q₀
  obtain ⟨N, hNU, hq₀N, hN⟩ := C.modelSection_isFlat U σ ⟨C.ptOff s C.mem q₀.1, hW' q₀.1 q₀.2⟩
  let Wq : Opens ↥(C.DZᶜ : Set C.Z) :=
    ⟨{q | C.ptOff s C.mem q ∈ N}, N.isOpen.preimage (C.continuous_ptOff_model s C.mem)⟩ ⊓
      (Opens.map (TopCat.ofHom (jZ C))).obj W'
  refine ⟨Wq, inf_le_right, ⟨hq₀N, q₀.2⟩, ?_⟩
  intro a b ha hb γ hγ
  let δ := γ.map (C.continuous_ptOff_model s C.mem)
  have hδ : ∀ τ, δ τ ∈ N := fun τ ↦ by
    have h1 : C.ptOff s C.mem (γ τ) ∈ N := (hγ τ).1
    simp only [δ, Path.map_coe, Function.comp_apply]
    exact h1
  have hflat := C.modelSection_transport U σ hNU hN _ _ ha.1 hb.1 δ hδ
  dsimp only [sliceSection]
  rw [← hflat]
  refine (transport_trans_mk _ _ _ _).trans ((congrArg (fun c ↦ C.𝒱Z.transport c _)
    (mk_constPath_trans _ _ γ (δ.map C.toModelComplement.continuous) (fun τ ↦ ?_))).trans
    (transport_trans_mk _ _ _ _).symm)
  simp only [δ, Path.map_coe, Function.comp_apply]
  exact C.toModelComplement_ptOff s C.mem (γ τ)

/-- Along a preconnected open `W ⊆ V` of the base, the value of a section of `j_*𝒱` at the point `φ⁻¹(w, z)`, read in
the model fibre at `z`, does not depend on `w`. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292
(1990), §2.7 (sections of a locally constant sheaf are locally constant along connected sets; citation not checked
against the text); Mathlib `IsLocallyConstant.apply_eq_of_preconnectedSpace`, `IsOpen.pathComponentIn`. -/
theorem modelSection_eq_of_preconnected [LocallyPathConnectedSpace S] (U : Opens X)
    (σ : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U)) {W : Set S}
    (hWc : IsPreconnected W) (hWV : W ⊆ C.V) (z : ↥(C.DZᶜ : Set C.Z))
    (hmem : ∀ w (hw : w ∈ W), C.ptOff w (hWV hw) z ∈ C.offU U) {w₁ w₂ : S} (h₁ : w₁ ∈ W)
    (h₂ : w₂ ∈ W) :
    C.𝒱Z.transport (Path.Homotopic.Quotient.mk (constPath (C.toModelComplement_ptOff w₁ (hWV h₁) z)))
        (C.modelSection U σ ⟨C.ptOff w₁ (hWV h₁) z, hmem w₁ h₁⟩) =
      C.𝒱Z.transport (Path.Homotopic.Quotient.mk (constPath (C.toModelComplement_ptOff w₂ (hWV h₂) z)))
        (C.modelSection U σ ⟨C.ptOff w₂ (hWV h₂) z, hmem w₂ h₂⟩) := by
  have : PreconnectedSpace W := Subtype.preconnectedSpace hWc
  let f : W → C.𝒱Z.fiber z := fun w ↦ C.𝒱Z.transport
    (Path.Homotopic.Quotient.mk (constPath (C.toModelComplement_ptOff w.1 (hWV w.2) z)))
    (C.modelSection U σ ⟨C.ptOff w.1 (hWV w.2) z, hmem w.1 w.2⟩)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_exists_open f).2 fun w₀ ↦ ?_
    obtain ⟨N, hNU, hw₀N, hN⟩ := C.modelSection_isFlat U σ ⟨C.ptOff w₀.1 (hWV w₀.2) z, hmem _ w₀.2⟩
    let M : Set S := {w | ∃ hw : w ∈ C.V, C.ptOff w hw z ∈ N}
    have hM : IsOpen M := isOpen_setOf_exists_mem C.V.isOpen (C.continuous_ptOff_base z) N.isOpen
    refine ⟨Subtype.val ⁻¹' pathComponentIn M w₀.1,
      (hM.pathComponentIn _).preimage continuous_subtype_val,
      mem_pathComponentIn_self ⟨hWV w₀.2, hw₀N⟩, fun w hw ↦ ?_⟩
    have hj : JoinedIn M w₀.1 w.1 := hw
    let γ := hj.somePath
    have hγ : ∀ τ, γ τ ∈ M := hj.somePath_mem
    let γV : Path (⟨w₀.1, hWV w₀.2⟩ : ↥(C.V : Set S)) ⟨w.1, hWV w.2⟩ :=
      { toFun := fun τ ↦ ⟨γ τ, (hγ τ).fst⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    let δ := γV.map (C.continuous_ptOff_base z)
    have hδ : ∀ τ, δ τ ∈ N := fun τ ↦ by
      simp only [δ, Path.map_coe, Function.comp_apply]
      exact (hγ τ).snd
    have hwN : C.ptOff w.1 (hWV w.2) z ∈ N := by simpa only [Path.target] using hδ 1
    have hflat := C.modelSection_transport U σ hNU hN _ _ hw₀N hwN δ hδ
    change C.𝒱Z.transport _ (C.modelSection U σ ⟨C.ptOff w.1 (hWV w.2) z, hmem w.1 w.2⟩) =
      C.𝒱Z.transport _ (C.modelSection U σ ⟨C.ptOff w₀.1 (hWV w₀.2) z, hmem w₀.1 w₀.2⟩)
    rw [← hflat]
    refine (transport_trans_mk _ _ _ _).trans (DFunLike.congr_fun (transport_congr_path _ _ _
      (fun τ ↦ (trans_apply_eq _ _ (fun τ' ↦ ?_) (fun τ' ↦ constPath_apply _ τ') τ).trans
        (constPath_apply _ τ).symm)) _)
    simp only [δ, Path.map_coe, Function.comp_apply]
    exact C.toModelComplement_ptOff _ _ z
  exact hf.apply_eq_of_preconnectedSpace ⟨w₁, h₁⟩ ⟨w₂, h₂⟩

/-- The chart coordinates of a point of the fibre.
Source: `ParabolicChartData.fst_φ`. -/
theorem φ_fiber (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) :
    C.φ ⟨y.1, C.mem_V_of_mem_fiber y⟩ = (⟨s, C.mem⟩, C.fiberIso.hom y) :=
  Prod.ext (Subtype.ext ((C.fst_φ _).trans y.2)) rfl

/-- Every germ of `j_*𝒱` at a point of the fibre is the germ of the extension of a section of
`j_*𝒱_Z` (local path-connectedness of the base enters here).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source); Mathlib `isOpen_prod_iff`, `isPathConnected_pathComponentIn`;
`modelSection_eq_of_preconnected`. -/
theorem exists_extNat_germ [LocallyPathConnectedSpace S]
    (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) (U : Opens X) (hyU : y.1 ∈ U)
    (σ : ToType ((complementPushforward D 𝒱).obj.obj (op U))) :
    ∃ (W' : Opens C.Z) (hy : y ∈ (Opens.map C.fiberIso.hom).obj W')
      (t : ToType ((complementPushforward C.DZ C.𝒱Z).obj.obj (op W'))),
      TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') y.1
        (C.mem_chartOpen_of_mem W' y hy) (C.extNat.app (op W') t) =
      TopCat.Presheaf.germ (complementPushforward D 𝒱).obj U y.1 hyU σ := by
  let σf : 𝒱.flatSections ((Opens.map (TopCat.ofHom (jX (D := D)))).obj U) := σ
  let A : Set (↥(C.V : Set S) × C.Z) := {r | (C.φ.symm r).1 ∈ U}
  have hA : IsOpen A := U.isOpen.preimage (continuous_subtype_val.comp C.φ.symm.continuous)
  have hyA : (⟨s, C.mem⟩, C.fiberIso.hom y) ∈ A := by
    change C.slice (C.fiberIso.hom y) ∈ U
    rw [C.slice_fiberIso]
    exact hyU
  obtain ⟨u, v, hu, hv, hsu, hzv, huv⟩ := isOpen_prod_iff.1 hA _ _ hyA
  let uS : Set S := Subtype.val '' u
  have huS : IsOpen uS := C.V.isOpen.isOpenMap_subtype_val _ hu
  have hsuS : s ∈ uS := ⟨_, hsu, rfl⟩
  let W : Set S := pathComponentIn uS s
  have hWo : IsOpen W := huS.pathComponentIn s
  have hsW : s ∈ W := mem_pathComponentIn_self hsuS
  have hWc : IsPreconnected W := (isPathConnected_pathComponentIn hsuS).isConnected.isPreconnected
  have hWu : ∀ w (hw : w ∈ W), ∃ hwV : w ∈ C.V, (⟨w, hwV⟩ : ↥(C.V : Set S)) ∈ u := by
    intro w hw
    obtain ⟨w', hw'u, rfl⟩ := pathComponentIn_subset hw
    exact ⟨w'.2, hw'u⟩
  have hWV : W ⊆ C.V := fun w hw ↦ (hWu w hw).fst
  have hmemU : ∀ w (hwV : w ∈ C.V), (⟨w, hwV⟩ : ↥(C.V : Set S)) ∈ u → ∀ z : ↥(C.DZᶜ : Set C.Z),
      z.1 ∈ v → C.ptOff w hwV z ∈ C.offU U :=
    fun w hwV hwu z hz ↦ huv ⟨hwu, hz⟩
  let W' : Opens C.Z := ⟨v, hv⟩
  have hW' : ∀ q : ↥(C.DZᶜ : Set C.Z), q.1 ∈ W' → C.ptOff s C.mem q ∈ C.offU U :=
    fun q hq ↦ hmemU s C.mem hsu q hq
  have hy : y ∈ (Opens.map C.fiberIso.hom).obj W' := hzv
  let tf : C.𝒱Z.flatSections ((Opens.map (TopCat.ofHom (jZ C))).obj W') :=
    ⟨C.sliceSection U σf W' hW', C.sliceSection_isFlat U σf W' hW'⟩
  refine ⟨W', hy, tf, ?_⟩
  let R : Opens X := ⟨{x | ∃ h : π x ∈ C.V, C.φ ⟨x, h⟩ ∈ (Subtype.val ⁻¹' W) ×ˢ v},
    isOpen_setOf_exists_mem (C.V.isOpen.preimage π.continuous) C.φ.continuous
      ((hWo.preimage continuous_subtype_val).prod hv)⟩
  have hRchart : R ≤ C.chartOpen W' := fun x ⟨h, hx⟩ ↦ ⟨h, hx.2⟩
  have hRU : R ≤ U := by
    rintro x ⟨h, hx1, hx2⟩
    obtain ⟨hwV, hwu⟩ := hWu _ hx1
    have hmem : C.φ ⟨x, h⟩ ∈ A := huv ⟨hwu, hx2⟩
    change (C.φ.symm (C.φ ⟨x, h⟩)).1 ∈ U at hmem
    rwa [Homeomorph.symm_apply_apply] at hmem
  have hyR : y.1 ∈ R := ⟨C.mem_V_of_mem_fiber y, by
    rw [C.φ_fiber]
    exact ⟨hsW, hzv⟩⟩
  have hres : (complementPushforward D 𝒱).obj.map (homOfLE hRchart).op (C.extNat.app (op W') tf) =
      (complementPushforward D 𝒱).obj.map (homOfLE hRU).op σ := by
    apply Subtype.ext
    funext p
    obtain ⟨hpV, hp1, hp2⟩ := p.2
    apply (C.flatIso.equiv (C.offPt p.1 hpV)).injective
    change C.flatIso.equiv (C.offPt p.1 hpV) ((C.flatIso.equiv (C.offPt p.1 hpV)).symm
      (C.sliceSection U σf W' hW' ⟨C.toModelComplement (C.offPt p.1 hpV), hp2⟩)) =
        C.modelSection U σf ⟨C.offPt p.1 hpV, hRU ⟨hpV, hp1, hp2⟩⟩
    refine ((C.flatIso.equiv _).apply_symm_apply _).trans ?_
    let z := C.toModelComplement (C.offPt p.1 hpV)
    have hz : z.1 ∈ v := hp2
    have hmem : ∀ w (hw : w ∈ W), C.ptOff w (hWV hw) z ∈ C.offU U :=
      fun w hw ↦ hmemU w (hWV hw) (hWu w hw).snd z hz
    have hc := C.modelSection_eq_of_preconnected U σf hWc hWV z hmem hsW hp1
    refine hc.trans ?_
    have hpt : (⟨C.ptOff _ (hWV hp1) z, hmem _ hp1⟩ : C.offU U) =
        ⟨C.offPt p.1 hpV, hRU ⟨hpV, hp1, hp2⟩⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact C.φ.symm_apply_apply _
    have key := transport_eq_of_eq (L := C.𝒱Z) (fun q : C.offU U ↦ C.toModelComplement q.1)
      (C.modelSection U σf : ∀ q : C.offU U, C.𝒱Z.fiber (C.toModelComplement q.1)) hpt
      (constPath (C.toModelComplement_ptOff _ (hWV hp1) z)) (Path.refl z) (constPath_apply _)
      (fun _ ↦ rfl)
    exact key.trans (C.𝒱Z.d1per_transport_refl _ _)
  refine ((TopCat.Presheaf.germ_res_apply _ (homOfLE hRchart) _ hyR _).symm.trans ?_)
  rw [hres]
  exact TopCat.Presheaf.germ_res_apply _ (homOfLE hRU) _ hyR _

/-- **`fiberMor` is bijective on stalks.**
Source: `stalk_fiberMor`, `germ_eq_zero_of_germ_extNat`, `exists_extNat_germ`; ported Stacks
`Stacks.Topology.exists_ambientSection_germ`, `Stacks.Topology.isIso_ambientStalkHom` (The Stacks Project, Tag 008H).
-/
theorem stalk_fiberMor_bijective [LocallyPathConnectedSpace S]
    (y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s)) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map C.fiberMor.hom) := by
  constructor
  · refine (injective_iff_map_eq_zero
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map C.fiberMor.hom).hom).2 fun a ha ↦ ?_
    obtain ⟨W', hW', t, rfl⟩ := Stacks.Topology.exists_ambientSection_germ C.fiberIso.hom
      (complementPushforward C.DZ C.𝒱Z) y a
    have h1 := C.stalk_fiberMor W' t y hW'
    have h2 : Stacks.Topology.ambientStalkHom (fiberι π s) (complementPushforward D 𝒱) y
        (TopCat.Presheaf.germ (complementPushforward D 𝒱).obj (C.chartOpen W') y.1
          (C.mem_chartOpen_of_mem W' y hW') (C.extNat.app (op W') t)) = 0 := h1.symm.trans ha
    have h3 := (injective_iff_map_eq_zero (Stacks.Topology.ambientStalkHom (fiberι π s)
      (complementPushforward D 𝒱) y).hom).1
      (ConcreteCategory.bijective_of_isIso _).1 _ h2
    rw [C.germ_eq_zero_of_germ_extNat W' t y hW' h3, map_zero]
    rfl
  · intro c
    obtain ⟨U, hU, σ, rfl⟩ := Stacks.Topology.exists_ambientSection_germ (fiberι π s)
      (complementPushforward D 𝒱) y c
    obtain ⟨W', hy, t, ht⟩ := C.exists_extNat_germ y U hU σ
    refine ⟨Stacks.Topology.ambientStalkHom C.fiberIso.hom (complementPushforward C.DZ C.𝒱Z) y
      (TopCat.Presheaf.germ (complementPushforward C.DZ C.𝒱Z).obj W' (C.fiberIso.hom y) hy t), ?_⟩
    rw [C.stalk_fiberMor W' t y hy, ht]
    rfl

/-- **`e⁻¹(j_*𝒱_Z) ≅ ι⁻¹(j_*𝒱)` on the fibre.**
Source: `stalk_fiberMor_bijective`; Mathlib `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. -/
instance isIso_fiberMor [LocallyPathConnectedSpace S] : IsIso C.fiberMor := by
  have : ∀ y : ↥(ProperBaseChange.fiber (TopCat.ofHom π) s),
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map C.fiberMor.hom) :=
    fun y ↦ (ConcreteCategory.isIso_iff_bijective _).2 (C.stalk_fiberMor_bijective y)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    (F := ((sheafPullback C.fiberIso.hom).obj (complementPushforward C.DZ C.𝒱Z) :
      TopCat.Sheaf AddCommGrpCat.{0} _)) C.fiberMor

/-- **The cohomology of `j_*𝒱` restricted to the fibre over the centre is the cohomology of
`j_*𝒱_Z` on the model fibre.**
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source); `HomeomorphCohomology.sheafHEquivOfPullbackIso`; F1
`TopCat.SheafCohomology.cohomologyPullback` (The Stacks Project, Tag 01FF). -/
noncomputable def fiberRestrictionSheafHEquiv [LocallyPathConnectedSpace S] (q : ℕ) :
    Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of X)
        (ProperBaseChange.fiber (TopCat.ofHom π) s)).obj (complementPushforward D 𝒱)) q ≃+
      Sheaf.H.{0} (complementPushforward C.DZ C.𝒱Z) q :=
  sheafHEquivOfPullbackIso C.fiberIso _ _ (asIso C.fiberMor) q

end ParabolicChart

/-- **The fibre of `j_*𝒱` is the model `j_*𝒱_Z`.** The `q`-th cohomology of the restriction of `j_*𝒱` to the fibre
`π⁻¹(b)` is the `q`-th cohomology of `j_*𝒱_Z` on the model fibre of the chart at `b`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
`X ≅ X_0 × S` carrying `D` to `D_0 × S` identifies the fibres; checked against source);
`ParabolicChart.fiberRestrictionSheafHEquiv`.
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-474. -/
theorem fiberRestriction_sheafH_equiv_model {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) (q : ℕ) (b : S) :
    Nonempty (Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of P.X)
        (ProperBaseChange.fiber (TopCat.ofHom P.π) b)).obj (complementPushforward P.D P.𝒱)) q ≃+
      Sheaf.H.{0} (complementPushforward (P.chart b).DZ (P.chart b).𝒱Z) q) :=
  ⟨(P.chart b).fiberRestrictionSheafHEquiv q⟩

namespace ParabolicLocalSystemProofs

/-- The fibre at `b` of the local system of a locally constant rational form of `R^q π_*(j_*𝒱)` is the `q`-th
cohomology of `j_*𝒱_Z` on the model fibre at `b`.
Source: `fiberRestriction_sheafH_equiv_model`; `stalk_forget₂_addEquiv`; proper base change at a point, The Stacks
Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIsoSheafH`). -/
theorem locallyConstantHigherDirectImage_fiber_aux {S : Type} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] (P : ParabolicFamily S) (q : ℕ)
    (H : LocallyConstantHigherDirectImage P q) (b : S) :
    Nonempty ((d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber b ≃+
      Sheaf.H.{0} (complementPushforward (P.chart b).DZ (P.chart b).𝒱Z) q) := by
  obtain ⟨e₃⟩ := fiberRestriction_sheafH_equiv_model P q b
  have e₂ := (ProperBaseChange.higherDirectImageStalkIsoSheafH (f := TopCat.ofHom P.π)
    P.isProperMap P.isSeparatedMap b q (complementPushforward P.D P.𝒱))
  have e₁ := (Stacks.Topology.sheafStalkFunctor b).mapIso H.iso
  exact ⟨(stalk_forget₂_addEquiv H.sheaf b).trans
    ((e₁ ≪≫ e₂).addCommGroupIsoToAddEquiv.trans e₃)⟩

end ParabolicLocalSystemProofs

end HodgeLean.Foundations.Library.SheafLocalSystem
