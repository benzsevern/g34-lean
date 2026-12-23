module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreVertical
public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit

import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
public import HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs
import HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizer
import all HodgeLean.Foundations.Library.Hurwitz.LocalPowerStabilizerDefs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreStabilizer
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import HodgeLean.Foundations.Program.RadialTransportSquare
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
import HodgeLean.Foundations.Program.RelativeFrameFamilyTentRoot
import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
import HodgeLean.Foundations.Program.HurwitzPrymRexCoverLocal
public import Mathlib.Topology.Homotopy.Product

public section

noncomputable section

open scoped unitInterval

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (sheetSubgroup)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (CentredParameters)
open MarkedMovingDiscFill (DiscSheets discSheetProjection discModelPoint discModelPoint_projects)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreProofs

open FundamentalGroup Path.Homotopic.Quotient in
/-- The range for the based component of a pullback is the stabilizer of its marked sheet.
Source: uniqueness of path lifting for `IsCoveringMap`. -/
theorem pullback_component_range_iff {U X E : Type*}
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (hp : IsCoveringMap p) (f : C(U, X))
    (x : {v : U × E // p v.2 = f v.1}) {u : U} (hu : x.val.1 = u)
    (l : FundamentalGroup U u) :
    l ∈ (mapOfEq (⟨fun y : pathComponent x ↦ y.val.val.1,
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩ :
        C(pathComponent x, U)) (x := ⟨x, Joined.refl x⟩) hu).range ↔
      (hp.monodromy (l.toPath.map f) ⟨x.val.2, x.property.trans (congrArg f hu)⟩).val =
        x.val.2 := by
  subst u
  let x₀ : pathComponent x := ⟨x, Joined.refl x⟩
  let q : C(pathComponent x, U) :=
    ⟨fun y ↦ y.val.val.1, continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let v : C(pathComponent x, E) :=
    ⟨fun y ↦ y.val.val.2, continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let w : p ⁻¹' {f (q x₀)} := ⟨x.val.2, x.property⟩
  have hmap : mapOfEq q (rfl : q x₀ = q x₀) = map q x₀ := by
    apply MonoidHom.ext
    intro k
    rw [mapOfEq_apply, cast_rfl_rfl] <;> rfl
  change l ∈ (mapOfEq q (rfl : q x₀ = q x₀)).range ↔
    (hp.monodromy (l.toPath.map f) w).val = w.val
  rw [hmap]
  constructor
  · rintro ⟨k, rfl⟩
    have he : (k.toPath.map v).map ⟨p, hp.continuous⟩ =
        ((k.toPath.map q).map f).cast w.property w.property := by
      obtain ⟨γ, hγ⟩ := mk_surjective k.toPath
      rw [← hγ]
      change mk ((γ.map v.continuous).map hp.continuous) =
        mk (((γ.map q.continuous).map f.continuous).cast w.property w.property)
      apply congrArg mk
      exact Path.ext (funext fun t ↦ (γ t).val.property)
    exact congrArg Subtype.val (hp.monodromy_eq_of_map_eq (k.toPath.map v) he)
  · intro h
    obtain ⟨γ, hγ⟩ := mk_surjective l.toPath
    let δ := γ.map f.continuous
    have hstart : δ 0 = p w.val := δ.source.trans w.property.symm
    let Γ := hp.liftPath δ w.val hstart
    have hΓ (t : unitInterval) : p (Γ t) = f (γ t) :=
      congrFun (hp.liftPath_lifts δ w.val hstart) t
    have h₀ : Γ 0 = w.val := hp.liftPath_zero δ w.val hstart
    have h₁ : Γ 1 = w.val := by
      rw [← hγ, ← mk_map, hp.coe_monodromy_mk] at h
      exact h
    let g (t : unitInterval) : {v : U × E // p v.2 = f v.1} := ⟨(γ t, Γ t), hΓ t⟩
    have hg : Continuous g := (γ.continuous.prodMk Γ.continuous).subtype_mk _
    let η : Path x x :=
      ⟨⟨g, hg⟩, Subtype.ext (Prod.ext γ.source h₀), Subtype.ext (Prod.ext γ.target h₁)⟩
    have hcomp (t : unitInterval) : g t ∈ pathComponent x :=
      ⟨(η.subpath 0 t).cast η.source.symm rfl⟩
    let η' : Path x₀ x₀ :=
      ⟨⟨fun t ↦ ⟨g t, hcomp t⟩, hg.subtype_mk _⟩,
        Subtype.ext η.source, Subtype.ext η.target⟩
    refine ⟨fromPath (mk η'), ?_⟩
    apply CategoryTheory.End.ext
    change mk (η'.map q.continuous) = l.toPath
    rw [← hγ]
    exact congrArg mk (Path.ext (funext fun _ ↦ rfl))

open FundamentalGroup Path.Homotopic.Quotient in
/-- A based loop lies in the range of a covering exactly when it fixes the marked point.
Source: uniqueness of path lifting for `IsCoveringMap`. -/
theorem covering_range_iff {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : C(E, X)) (hp : IsCoveringMap p) (e : E) (l : FundamentalGroup X (p e)) :
    l ∈ (map p e).range ↔ (hp.monodromy l.toPath ⟨e, rfl⟩).val = e := by
  constructor
  · rintro ⟨k, rfl⟩
    exact congrArg Subtype.val (hp.monodromy_map k.toPath)
  · intro h
    obtain ⟨γ, hγ⟩ := mk_surjective l.toPath
    let Γ := hp.liftPath γ e γ.source
    have h₁ : Γ 1 = e := by
      rw [← hγ, hp.coe_monodromy_mk] at h
      exact h
    let η : Path e e := ⟨Γ, hp.liftPath_zero γ e γ.source, h₁⟩
    refine ⟨fromPath (mk η), ?_⟩
    apply CategoryTheory.End.ext
    change mk (η.map p.continuous) = l.toPath
    rw [← hγ]
    exact congrArg mk (Path.ext (hp.liftPath_lifts γ e γ.source))

#print axioms covering_range_iff

#print axioms pullback_component_range_iff

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup (pathComponent b × PowerDisc.Punctured)
      (PowerDisc.puncturedProjection (pathComponent b) (Nat.zero_lt_succ 1) (discModelPoint x))) :
    l ∈ (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range ↔
      (hcover.monodromy (l.toPath.map (MarkedMovingDiscFill.movingDiscChart c hR hsep b j))
        ⟨x.val.2, x.property.trans (congrArg _ (discModelPoint_projects x))⟩).val = x.val.2 :=
  pullback_component_range_iff hcover _ x (discModelPoint_projects x) l

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j) :
    let p := PowerDisc.puncturedProjection (pathComponent b) (k := 2) (by decide)
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap
      (pathComponent b) (k := 2) (by decide)
    (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map p (discModelPoint x)).range ↔
    ∀ l : FundamentalGroup _ (p (discModelPoint x)),
      (hcover.monodromy (l.toPath.map (MarkedMovingDiscFill.movingDiscChart c hR hsep b j))
        ⟨x.val.2, x.property.trans (congrArg _ (discModelPoint_projects x))⟩).val = x.val.2 ↔
      (hp.monodromy l.toPath ⟨discModelPoint x, rfl⟩).val = discModelPoint x := by
  dsimp only
  constructor
  · intro hr l
    exact (pullback_component_range_iff hcover _ x (discModelPoint_projects x) l).symm.trans
      ((Iff.of_eq (congrArg (fun S : Subgroup _ ↦ l ∈ S) hr)).trans
        (covering_range_iff _ _ (discModelPoint x) l))
  · intro hfix
    ext l
    exact (pullback_component_range_iff hcover _ x (discModelPoint_projects x) l).trans
      ((hfix l).trans (covering_range_iff _ _ (discModelPoint x) l).symm)

end MarkedCompactFibreProofs

namespace MarkedCompactFibreProofs

open Path.Homotopic.Quotient in
private theorem map_path_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  obtain ⟨p, rfl⟩ := mk_surjective p
  obtain ⟨q, rfl⟩ := mk_surjective q
  exact congrArg mk (Path.map_trans p q f.continuous)

open Path.Homotopic.Quotient MarkedFullBaseDescent in
open MarkedFullBaseGlobalSheet (referenceParameter referenceConfiguration) in
private theorem infinity_loop_fixes
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a : B)
    (q : Path.Homotopic.Quotient a a)
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {infinitySection a}) :
    hcover.monodromy (q.map infinitySection) w = w := by
  obtain ⟨w, hw⟩ := w
  induction w using Quot.ind with
  | mk w =>
    obtain ⟨y, r⟩ := w
    change y = infinitySection a at hw
    subst y
    apply Subtype.ext
    change (hcover.monodromy (q.map infinitySection)
      ⟨PathSubgroupCover.sheet sheetSubgroup r, rfl⟩).val = PathSubgroupCover.sheet sheetSubgroup r
    refine (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover r _).trans ?_
    symm
    apply (PathSubgroupCover.sheet_eq_iff sheetSubgroup r _).2
    let d := infinityPath a
    let v := q.map infinitySection
    let k := FundamentalGroup.fromPath ((d.trans v).trans d.symm)
    have hk : k ∈ sheetSubgroup := by
      let p := MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath a
      let t := mk p
      have hd : d = t.map infinitySection := rfl
      rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
      apply Subgroup.subset_normalClosure
      right
      refine ⟨FundamentalGroup.fromPath ((t.trans q).trans t.symm), ?_⟩
      change FundamentalGroup.fromPath (((t.trans q).trans t.symm).map infinitySection) = k
      have hs : t.symm.map infinitySection = (t.map infinitySection).symm := by
        dsimp only [t]
        rfl
      rw [map_path_trans, map_path_trans, hs, ← hd]
    let g := FundamentalGroup.fromPath (r.trans d.symm)
    have he : FundamentalGroup.fromPath ((r.trans v).trans r.symm) = g⁻¹ * k * g := by
      change FundamentalGroup.fromPath ((r.trans v).trans r.symm) =
        FundamentalGroup.fromPath
          ((r.trans d.symm).trans (((d.trans v).trans d.symm).trans (r.trans d.symm).symm))
      have hrs (p q : Path.Homotopic.Quotient referenceConfiguration (infinitySection a)) :
          (p.trans q.symm).symm = q.trans p.symm := by
        obtain ⟨p, rfl⟩ := mk_surjective p
        obtain ⟨q, rfl⟩ := mk_surjective q
        exact congrArg mk ((Path.trans_symm p q.symm).trans
          (congrArg (fun z ↦ z.trans p.symm) q.symm_symm))
      rw [hrs r d]
      apply congrArg FundamentalGroup.fromPath
      simp only [trans_assoc]
      rw [← trans_assoc d.symm d, symm_trans, refl_trans,
        ← trans_assoc d.symm d, symm_trans, refl_trans]
    rw [he]
    letI : sheetSubgroup.Normal := by
      rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
      infer_instance
    simpa only [inv_inv] using (inferInstance : sheetSubgroup.Normal).conj_mem k hk g⁻¹

-- The actual zero-labelled parameter meridian fixes every sheet at infinity.
open MarkedFullBaseGlobalSheet (referenceParameter referenceConfiguration) in
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {referenceConfiguration}) :
    hcover.monodromy (Path.Homotopic.Quotient.mk
      (MarkedFullBaseDescent.parameterMeridian 0)) w = w :=
  infinity_loop_fixes hcover referenceParameter
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ markedRootPlumbingReference) 0)) w

/-- Horizontal loops at the two ends of a vertical path form a transport square.
Source: product composition of path homotopy classes. -/
theorem product_path_transport_square_aux {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {a : X} {i s : Y}
    (q : Path.Homotopic.Quotient a a) (t : Path.Homotopic.Quotient i s) :
    (Path.Homotopic.prod (.refl a) t).trans (Path.Homotopic.prod q (.refl s)) =
      (Path.Homotopic.prod q (.refl i)).trans (Path.Homotopic.prod (.refl a) t) := by
  simp only [Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

/-- A transport square carries a fixed sheet to a fixed sheet.
Source: `IsCoveringMap.monodromy_trans_apply`. -/
theorem covering_monodromy_fixed_by_transport_square_aux
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {a b : X}
    (d : Path.Homotopic.Quotient a b)
    (qa : Path.Homotopic.Quotient a a) (qb : Path.Homotopic.Quotient b b)
    (hsquare : d.trans qb = qa.trans d) (w : p ⁻¹' {a})
    (hw : hp.monodromy qa w = w) :
    hp.monodromy qb (hp.monodromy d w) = hp.monodromy d w := by
  rw [← hp.monodromy_trans_apply, hsquare, hp.monodromy_trans_apply, hw]

open Path.Homotopic.Quotient MarkedFullBaseCentredChart MarkedFullBaseDescent in
/-- Global monodromy in the moving chart depends only on the disc coordinate.
Source: the centred sphere chart and the infinity-section generators of `sheetSubgroup`. -/
theorem moving_disc_stabilizer_ignores_parameter_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let u := PowerDisc.puncturedProjection _ (k := 2) (by decide) (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy (l.toPath.map f) w).val = w.val ↔
      (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val := by
  dsimp only
  let u := PowerDisc.puncturedProjection _ (k := 2) (by decide) (discModelPoint x)
  let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
  let vertical : C(pathComponent b × PowerDisc.Punctured, pathComponent b × PowerDisc.Punctured) :=
    ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
  let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
    ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
  change (hcover.monodromy (l.toPath.map f) w).val = w.val ↔
    (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val
  let q := Path.Homotopic.projLeft l.toPath
  let v := Path.Homotopic.projRight l.toPath
  let qh := Path.Homotopic.prod q (.refl u.2)
  let qv := Path.Homotopic.prod (.refl u.1) v
  have hv : l.toPath.map vertical = qv := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective l.toPath
    dsimp only [qv, v]
    rw [← hγ]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  have hsplit : l.toPath = qh.trans qv := by
    dsimp only [qh, qv]
    rw [Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.prod_projLeft_projRight l.toPath).symm
  let F : C(pathComponent b × MarkedFullBaseCentredChart.CentreComplement c, Configuration) :=
    ⟨fun z ↦ (MarkedFullBaseCentredChart.centredChart c hR hsep (z.1.val, z.2)).val,
      continuous_subtype_val.comp
        ((MarkedFullBaseCentredChart.centredChart_isHomeomorph c hR hsep).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
  let i : MarkedFullBaseCentredChart.CentreComplement c :=
    ⟨OnePoint.infty, MarkedFullBaseDescent.infinity_avoids_powered_branches c⟩
  let s := MarkedMovingDiscFill.centreDisc c hR hsep j u.2
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : PathConnectedSpace (MarkedFullBaseCentredChart.CentreComplement c) :=
    HurwitzPrymRexCover.pathConnectedSpace_compl ℂ (Module.finrank_self ℂ)
      (Set.finite_range _) i
  let t := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath i s)
  let access := (Path.Homotopic.prod (.refl u.1) t).map F
  let qInf := (Path.Homotopic.prod q (.refl i)).map F
  let qb := q.map (⟨fun z : pathComponent b ↦ z.val.val,
    continuous_subtype_val.comp continuous_subtype_val⟩ : C(pathComponent b, B))
  have hinf : qInf = qb.map MarkedFullBaseDescent.infinitySection := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective q
    dsimp only [qInf, qb]
    rw [← hγ]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ Subtype.ext rfl))
  have hqh : qh.map f = (Path.Homotopic.prod q (.refl s)).map F := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective q
    dsimp only [qh]
    rw [← hγ]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  let hAtDisc := Path.Homotopic.prod q (.refl s)
  let hAtInfinity := Path.Homotopic.prod q (.refl i)
  let vAccess := Path.Homotopic.prod (.refl u.1) t
  have hcomm : vAccess.trans hAtDisc = hAtInfinity.trans vAccess :=
    MarkedCompactFibreProofs.product_path_transport_square_aux q t
  have hsquare : access.trans (qh.map f) = qInf.trans access :=
    (congrArg (fun p : Path.Homotopic.Quotient (f u) (f u) ↦ access.trans p) hqh).trans
      ((map_path_trans F vAccess hAtDisc).symm.trans
        ((congrArg (fun p ↦ p.map F) hcomm).trans (map_path_trans F hAtInfinity vAccess)))
  obtain ⟨wInf, hwInf⟩ := (hcover.monodromy_bijective access).2 w
  have hfixInf : hcover.monodromy qInf wInf = wInf :=
    (congrArg (fun p ↦ hcover.monodromy p wInf) hinf).trans
      (infinity_loop_fixes hcover _ qb wInf)
  have hfix : hcover.monodromy (qh.map f) w = w := by
    rw [← hwInf]
    exact MarkedCompactFibreProofs.covering_monodromy_fixed_by_transport_square_aux
      hcover access qInf (qh.map f) hsquare wInf hfixInf
  have hm : l.toPath.map f = (qh.map f).trans (qv.map f) :=
    (congrArg (fun p ↦ p.map f) hsplit).trans (map_path_trans f qh qv)
  rw [hv, hm, hcover.monodromy_trans_apply, hfix]

#print axioms product_path_transport_square_aux
#print axioms covering_monodromy_fixed_by_transport_square_aux
#print axioms moving_disc_stabilizer_ignores_parameter_aux

end MarkedCompactFibreProofs

namespace MarkedCompactFibrePatchProofs

open MarkedFullBaseGlobalSheet (centreCover) in
/-- Read the regular printed base point at a fixed moving-disc parameter.
Source: `MarkedMovingDiscFill.movingDiscChart` and `centre_branch`. -/
def moving_disc_printed_base
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b) :
    C(PowerDisc.Punctured, (centreCover u.val.val).puncturedBase) := by
  let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
  let g : C(PowerDisc.Punctured, pathComponent b × PowerDisc.Punctured) :=
    ⟨fun z ↦ (u, z), continuous_const.prodMk continuous_id⟩
  refine ⟨fun z ↦ ⟨(f (g z)).val.2, ?_⟩, ?_⟩
  · change (f (g z)).val.2 ∉ Set.range (centreCover u.val.val).branch
    rw [MarkedFullBaseGlobalSheet.centre_branch]
    exact (f (g z)).property
  · exact (continuous_snd.comp
      (continuous_subtype_val.comp (f.continuous.comp g.continuous))).subtype_mk _

end MarkedCompactFibrePatchProofs

namespace MarkedCompactFibrePatchProofs

private theorem separated_round_square {n : ℕ} (p v : Fin n → ℂ) {R : ℝ}
    (hR : 0 < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (p i) (p j))
    (j : Fin n) (hv : ‖v j‖ < R) (w : ℂ) (hw : ‖w‖ ^ 2 < R) :
    b65x_round p v R (p j + w ^ 2) = p j + v j + rf7_tentRoot 2 R (v j) w ^ 2 := by
  let z := p j + w ^ 2
  let y := b65x_tent (p j) (v j) R z
  have hz : dist z (p j) = ‖w‖ ^ 2 := by
    change dist (p j + w ^ 2) (p j) = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
  have hc : 0 ≤ 1 - ‖w‖ ^ 2 / R :=
    sub_nonneg.mpr ((div_le_one hR).mpr hw.le)
  have hy : y = z + (1 - ‖w‖ ^ 2 / R) • v j := by
    change z + max 0 (1 - dist z (p j) / R) • v j = _
    rw [hz, max_eq_right hc]
  have hyz : dist y z ≤ ‖v j‖ := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    linarith [div_nonneg (sq_nonneg ‖w‖) hR.le]
  have hbefore (i : Fin n) (hi : i ≠ j) : R ≤ dist z (p i) := by
    linarith [hsep j i hi.symm, dist_triangle (p j) z (p i), dist_comm (p j) z]
  have hafter (i : Fin n) (hi : i ≠ j) : R ≤ dist y (p i) := by
    linarith [hsep j i hi.symm, dist_triangle (p j) y (p i), dist_comm (p j) y,
      dist_triangle y z (p j)]
  have hlist (l : List (Fin n)) (hl : l.Nodup) :
      b65x_pushList p v R l z = if j ∈ l then y else z := by
    induction l with
    | nil => simp only [b65x_pushList, List.not_mem_nil, if_false, id_eq]
    | cons i l ih =>
      change b65x_pushList p v R l (b65x_tent (p i) (v i) R z) =
        if j ∈ i :: l then y else z
      obtain rfl | hi := eq_or_ne i j
      · rw [if_pos List.mem_cons_self]
        exact b65x_pushList_of_far p v hR l
          (fun k hk ↦ hafter k (fun he ↦ (List.nodup_cons.mp hl).1 (he ▸ hk)))
      · rw [b65x_tent_of_le hR (hbefore i hi), ih (List.nodup_cons.mp hl).2]
        simp only [List.mem_cons, Ne.symm hi, false_or]
  rw [b65x_round, hlist _ (List.nodup_finRange n), if_pos (List.mem_finRange _), hy,
    rf7_tentRoot_pow 2 (by decide), rf7_tentCoeff, min_eq_right (sub_nonneg.mp hc),
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only [z]
  ring

open Filter Manifold in
open MarkedFullBaseCentredChart (centredSphereMove) in
open MarkedFullBaseGlobalSheet (centreCover) in
/-- Construct one square chart in the fixed-parameter moving coordinate.
Source: `centre_branch_affine_square_coordinate` and the centred sphere homeomorphism.
Consumer: `moving_disc_printed_power_chart_aux`. -/
theorem moving_disc_unbased_square_chart_aux
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b) :
    let D := centreCover u.val.val
    let f := moving_disc_printed_base c hR hsep b j u
    ∃ (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
      (chart : C(PowerDisc.Punctured, D.puncturedSurface)),
      Function.Injective chart ∧
      ∀ t, D.puncturedMap (chart t) =
        f (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t) := by
  intro D f
  obtain ⟨x, hx⟩ := D.surjective (D.branch j)
  let φ := extChartAt 𝓘(ℂ, ℂ) x
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  let A : ℂ → ℂ := fun t ↦ φ x + L t
  have hA : Continuous A := continuous_const.add L.continuous
  have hA₀ : A 0 = φ x := by simp only [A, map_zero, add_zero]
  have hAt : Tendsto A (𝓝 0) (𝓝 (φ x)) := hA₀ ▸ hA.continuousAt
  obtain ⟨e, hes, he₀, he⟩ :=
    MarkedCompactFibreProofs.centre_branch_affine_square_coordinate u.val.val j x hx
      (a := 1) one_ne_zero
  let v : Fin 20 → ℂ := fun i ↦ position u.val.val i - position c i
  let k : ℂ → ℂ := rf7_tentRoot 2 R (v j)
  let displacement : {ε : ℂ // ‖ε‖ < R} := ⟨v j, u.val.property j⟩
  have hk : Continuous k :=
    (rf7_tentRoot_continuous 2 (by decide) R hR).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun w : ℂ ↦ (displacement, w)))
  have hk₀ : k 0 = 0 := by simp only [k, rf7_tentRoot, zero_mul]
  have htarget : e 0 ∈ e.target := e.map_source hes
  have ht₀ : e.symm 0 = 0 := calc
    e.symm 0 = e.symm (e 0) := congrArg e.symm he₀.symm
    _ = 0 := e.left_inv hes
  have htmem : 0 ∈ e.target := he₀ ▸ htarget
  have htcont : ContinuousAt e.symm (0 : ℂ) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds htmem)
  have hkt : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [hk₀] using (show ContinuousAt k (0 : ℂ) from hk.continuousAt).tendsto
  have hEt : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [ht₀] using htcont.tendsto
  have ht : Tendsto (e.symm ∘ k) (𝓝 0) (𝓝 0) := hEt.comp hkt
  have hchart : ∀ᶠ w in 𝓝 (0 : ℂ), A (e.symm (k w)) ∈ φ.target :=
    (hAt.comp ht).eventually (extChartAt_target_mem_nhds x)
  have hlocal : ∀ᶠ w in 𝓝 (0 : ℂ), k w ∈ e.target ∧
      A (e.symm (k w)) ∈ φ.target ∧
      D.map (φ.symm (A (e.symm (k w)))) =
        ((position u.val.val j + 1 * e (e.symm (k w)) ^ 2 : ℂ) : OnePoint ℂ) :=
    (hkt.eventually (e.open_target.mem_nhds htmem)).and (hchart.and (ht.eventually he))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let ρ : ℝ := min δ (min 1 R)
  have hρ : 0 < ρ := lt_min hδ (lt_min zero_lt_one hR)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  let a := ρ ^ 2 / R
  have ha : 0 < a := div_pos (sq_pos_of_pos hρ) hR
  have hρsq : ρ ^ 2 ≤ R := by
    rw [pow_two]
    exact (mul_le_of_le_one_left hρ.le hρ₁).trans hρR
  have ha₁ : a ≤ 1 := (div_le_one hR).mpr hρsq
  let w : PowerDisc.Punctured → ℂ := fun t ↦ (ρ : ℂ) * t.val
  have hw : Continuous w := continuous_const.mul continuous_subtype_val
  have hwbound (t : PowerDisc.Punctured) : ‖w t‖ < ρ := by
    change ‖(ρ : ℂ) * t.val‖ < ρ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ t.property.2
  have hdata (t : PowerDisc.Punctured) := hball
    (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (hwbound t).trans_le hρδ))
  let F : PowerDisc.Punctured → D.C := fun t ↦ φ.symm (A (e.symm (k (w t))))
  have hF : Continuous F :=
    (continuousOn_extChartAt_symm x).comp_continuous
      (hA.comp (e.symm.continuousOn.comp_continuous (hk.comp hw) (fun t ↦ (hdata t).1)))
      (fun t ↦ (hdata t).2.1)
  let q := LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide)
  have hscale (t : PowerDisc.Punctured) : (R : ℂ) * (q t).val = w t ^ 2 := by
    change (R : ℂ) * ((↑(ρ ^ 2 / R) : ℂ) * t.val ^ 2) = ((ρ : ℂ) * t.val) ^ 2
    rw [Complex.ofReal_div, Complex.ofReal_pow]
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
    <;> ring
  have hproj (t : PowerDisc.Punctured) : D.map (F t) = (f (q t)).val := by
    have hnorm : ‖w t‖ ^ 2 < R :=
      (pow_lt_pow_left₀ (hwbound t) (norm_nonneg _) (by decide : 2 ≠ 0)).trans_le hρsq
    have hr := separated_round_square (position c) v hR hsep j (u.val.property j) (w t) hnorm
    have h := (hdata t).2.2
    rw [e.right_inv (hdata t).1, one_mul] at h
    change D.map (F t) = OnePoint.some (b65x_round (position c) v R
      (position c j + (R : ℂ) * (q t).val))
    rw [hscale, hr, h]
    apply congrArg OnePoint.some
    change position u.val.val j + k (w t) ^ 2 = position c j + v j + k (w t) ^ 2
    dsimp only [v]
    ring
  have hreg (t : PowerDisc.Punctured) : F t ∈ D.puncturedSurface := by
    change D.map (F t) ∈ D.puncturedBase
    rw [hproj]
    exact (f (q t)).property
  refine ⟨a, ha, ha₁, ⟨fun t ↦ ⟨F t, hreg t⟩, hF.subtype_mk _⟩, ?_,
    fun t ↦ Subtype.ext (hproj t)⟩
  intro t t' htt
  have hFF : F t = F t' := congrArg Subtype.val htt
  have hbase : (f (q t)).val = (f (q t')).val :=
    (hproj t).symm.trans ((congrArg D.map hFF).trans (hproj t'))
  change OnePoint.some (b65x_round (position c) v R (position c j + (R : ℂ) * (q t).val)) =
    OnePoint.some (b65x_round (position c) v R (position c j + (R : ℂ) * (q t').val)) at hbase
  rw [hscale t, hscale t'] at hbase
  have hp := add_left_cancel ((b65x_pushList_bijective (position c) v hR
    u.val.property _).injective (OnePoint.coe_injective hbase))
  have hcoord : k (w t) = k (w t') := by
    have h' := congrArg φ hFF
    change φ (φ.symm (A (e.symm (k (w t))))) =
      φ (φ.symm (A (e.symm (k (w t'))))) at h'
    rw [φ.right_inv (hdata t).2.1, φ.right_inv (hdata t').2.1] at h'
    exact e.symm.injOn (hdata t).1 (hdata t').1 (L.injective (add_left_cancel h'))
  have heq := rf7_tentRoot_injective_on_power_fibre 2 (by decide) R hR (v j)
    (u.val.property j) (w t) (w t') hp hcoord
  exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hρ.ne') heq)

/-- Transport an injective chart to a specified point over the same base value.
Source: the continuous deck action and the fibre-orbit property of `GaloisCurveCover`.
Consumer: `moving_disc_printed_power_chart_aux`. -/
theorem deck_translate_punctured_chart_aux
    {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r)
    {U : Type*} [TopologicalSpace U] (chart : C(U, D.puncturedSurface))
    (hinj : Function.Injective chart) (t : U) (v : D.puncturedSurface)
    (hv : D.puncturedMap v = D.puncturedMap (chart t)) :
    ∃ chart' : C(U, D.puncturedSurface), Function.Injective chart' ∧
      (∀ u, D.puncturedMap (chart' u) = D.puncturedMap (chart u)) ∧ chart' t = v := by
  obtain ⟨g, hg⟩ := D.galois.2 (chart t : D.C) (v : D.C)
    (congrArg Subtype.val hv.symm)
  let chart' : C(U, D.puncturedSurface) :=
    ⟨fun u ↦ g • chart u, ((D.holomorphic_action g).continuous.comp
      (continuous_subtype_val.comp chart.continuous)).subtype_mk _⟩
  refine ⟨chart', ?_, fun u ↦ Subtype.ext (D.galois.1 g (chart u)), Subtype.ext hg⟩
  intro u u' huu
  apply hinj
  simpa only [chart', ContinuousMap.coe_mk, inv_smul_smul] using
    congrArg (fun x : D.puncturedSurface ↦ g⁻¹ • x) huu

private theorem powerDisc_pathConnected : PathConnectedSpace PowerDisc.Punctured := by
  let W := Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}
  let : PathConnectedSpace W := rf7_puncturedDisc_pathConnected 0 0 1 (by norm_num)
  let g : W → PowerDisc.Punctured := fun z ↦
    ⟨z.val, z.property.2, by
      simpa only [Metric.mem_ball, dist_zero_right] using z.property.1⟩
  have hg : Function.Surjective g := by
    intro z
    exact ⟨⟨z.val, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact z.property.2),
      z.property.1⟩, rfl⟩
  exact hg.pathConnectedSpace (continuous_subtype_val.subtype_mk _)

open MarkedFullBaseCentredChart (centredSphereMove) in
-- Evaluate the printed base of the square chart at the nonzero half point and label 12.
example (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    let b : CentredParameters c R := ⟨c, fun j ↦ by
      simpa only [sub_self, norm_zero] using hR⟩
    let t : PowerDisc.Punctured := ⟨1 / 2, by norm_num, by norm_num [norm_div, Complex.norm_two]⟩
    (moving_disc_printed_base c hR hsep b 12 ⟨b, Joined.refl b⟩
      (LocalPowerStabilizer.scaledPower (1 / 2) (by norm_num) (by norm_num) 2
        (by decide) t)).val =
      ((position c 12 + (R : ℂ) * (1 / 8 : ℂ) : ℂ) : OnePoint ℂ) := by
  intro b t
  change centredSphereMove c b
    ((position c 12 + (R : ℂ) * (((1 / 2 : ℝ) : ℂ) * t.val ^ 2) : ℂ) :
      OnePoint ℂ) = _
  change OnePoint.some (b65x_round _ _ _ _) = _
  have hzero :
      (fun j ↦ position b.val j - position c j) = (0 : Fin 20 → ℂ) := by
    funext j
    exact sub_self _
  rw [b65x_round, hzero, b65x_pushList_zero]
  apply congrArg OnePoint.some
  change position c 12 + (R : ℂ) * (((1 / 2 : ℝ) : ℂ) * (1 / 2 : ℂ) ^ 2) = _
  norm_num [Complex.ofReal_div]

end MarkedCompactFibrePatchProofs

namespace MarkedCompactFibreProofs

open MarkedFullBaseGlobalSheet (centreCover) in
/-- Supply a based square chart in the actual fixed-parameter moving coordinate.
Source: `centre_branch_affine_square_coordinate` and the local inverse of the centred sphere move.
Consumer: `moving_disc_vertical_stabilizer_aux`. -/
theorem moving_disc_printed_power_chart_aux
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b)
    (z : PowerDisc.Punctured)
    (v : (centreCover u.val.val).puncturedMap ⁻¹'
      {MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u z}) :
    let D := centreCover u.val.val
    let C := D.puncturedMap_isQuotientCoveringMap.isCoveringMap
    let f := MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u
    ∃ (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
      (chart : C(PowerDisc.Punctured, D.puncturedSurface)),
      Function.Injective chart ∧
      (∀ t, D.puncturedMap (chart t) =
        f (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t)) ∧
      ∃ (t : PowerDisc.Punctured)
        (access : Path.Homotopic.Quotient z
          (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t)),
        (C.monodromy (access.map f) v).val = chart t := by
  intro D C f
  obtain ⟨a, ha, ha₁, chart, hinj, hchart⟩ :=
    MarkedCompactFibrePatchProofs.moving_disc_unbased_square_chart_aux c hR hsep b j u
  let t : PowerDisc.Punctured := ⟨1 / 2, by norm_num, by norm_num [norm_div, Complex.norm_two]⟩
  let q := LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide)
  let : PathConnectedSpace PowerDisc.Punctured :=
    MarkedCompactFibrePatchProofs.powerDisc_pathConnected
  let access : Path.Homotopic.Quotient z (q t) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z (q t))
  let endSheet := C.monodromy (access.map f) v
  have hend : D.puncturedMap endSheet.val = D.puncturedMap (chart t) :=
    endSheet.property.trans (hchart t).symm
  obtain ⟨chart', hinj', hchart', he⟩ :=
    MarkedCompactFibrePatchProofs.deck_translate_punctured_chart_aux D chart hinj t endSheet.val hend
  exact ⟨a, ha, ha₁, chart', hinj', fun w ↦ (hchart' w).trans (hchart w), t, access, he.symm⟩

open Path.Homotopic.Quotient in
/-- A loop in the product square model fixes the sheet exactly at even vertical winding.
Source: `LocalPowerStabilizer.based_local_power_stabilizer` and product path lifting.
Consumer: `moving_disc_vertical_stabilizer_aux`. -/
theorem product_square_stabilizer_winding_aux
    {P : Type*} [TopologicalSpace P] (e : P × PowerDisc.Punctured)
    (l : Path.Homotopic.Quotient
      (PowerDisc.puncturedProjection P (k := 2) (by decide) e)
      (PowerDisc.puncturedProjection P (k := 2) (by decide) e)) :
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap P (k := 2) (by decide)
    (hp.monodromy l ⟨e, rfl⟩).val = e ↔
      (2 : ℤ) ∣ LocalPowerStabilizer.winding (Path.Homotopic.projRight l) := by
  let p := PowerDisc.puncturedProjection P (k := 2) (by decide)
  let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap P (k := 2) (by decide)
  let f : C(PowerDisc.Punctured, P × PowerDisc.Punctured) :=
    ⟨fun z ↦ (e.1, z), continuous_const.prodMk continuous_id⟩
  let q := LocalPowerStabilizer.scaledPower 1 one_pos le_rfl 2 (by decide)
  have hq (t : PowerDisc.Punctured) : p (f t) = f (q t) := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change t.val ^ 2 = ((1 : ℝ) : ℂ) * t.val ^ 2
      rw [Complex.ofReal_one, one_mul]
  have hq₀ : q e.2 = (p e).2 := (congrArg Prod.snd (hq e.2)).symm
  let z := q e.2
  let l' := (Path.Homotopic.projRight l).cast hq₀ hq₀
  have winding_cast {v w : PowerDisc.Punctured} (h : v = w)
      (k : Path.Homotopic.Quotient w w) :
      LocalPowerStabilizer.winding (k.cast h h) = LocalPowerStabilizer.winding k := by
    subst v
    rw [cast_rfl_rfl]
  have hl' := winding_cast hq₀ (Path.Homotopic.projRight l)
  let w : p ⁻¹' {f z} := ⟨e, hq e.2⟩
  have haccess : (hp.monodromy ((Path.Homotopic.Quotient.refl z).map f) w).val = f e.2 := by
    change (hp.monodromy (Path.Homotopic.Quotient.refl (f z)) w).val = f e.2
    rw [hp.monodromy_refl]
    rfl
  have hlocal := LocalPowerStabilizer.based_local_power_stabilizer hp f
    1 one_pos le_rfl 2 (by decide) f (fun _ _ he ↦ congrArg Prod.snd he)
    hq e.2 w (Path.Homotopic.Quotient.refl z) haccess l'
  rw [← hl']
  refine Iff.trans ?_ hlocal
  clear hlocal hl'
  dsimp only [l']
  obtain ⟨γ, hγ⟩ := mk_surjective l
  rw [← hγ]
  let δ : Path (f z) (f z) := ((γ.map continuous_snd).cast hq₀ hq₀).map f.continuous
  let Γ := hp.liftPath δ e (δ.source.trans w.property.symm)
  have hΓ (t : unitInterval) : p (Γ t) = δ t :=
    congrFun (hp.liftPath_lifts δ e _) t
  have hΓ₀ : Γ 0 = e := hp.liftPath_zero δ e _
  let Λ : C(unitInterval, P × PowerDisc.Punctured) :=
    ⟨fun t ↦ ((γ t).1, (Γ t).2),
      (continuous_fst.comp γ.continuous).prodMk (continuous_snd.comp Γ.continuous)⟩
  have hΛ : p ∘ Λ = γ := by
    funext t
    have hs : (p (Γ t)).2 = (δ t).2 := congrArg Prod.snd (hΓ t)
    exact Prod.ext rfl hs
  have hΛ₀ : Λ 0 = e := by
    have hf : (γ 0).1 = (p e).1 := congrArg Prod.fst γ.source
    have hs : (Γ 0).2 = e.2 := congrArg Prod.snd hΓ₀
    exact Prod.ext hf hs
  change (hp.monodromy (mk γ) ⟨e, rfl⟩).val = e ↔ hp.monodromy (mk δ) w = w
  have hequiv : hp.monodromy (mk δ) w = w ↔
      (hp.monodromy (mk δ) w).val = w.val :=
    ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [hequiv, hp.monodromy_eq_apply_one hΛ hΛ₀, hp.monodromy_eq_apply_one
    (hp.liftPath_lifts δ e _) hΓ₀]
  constructor
  · intro he
    have hf : (p (Γ 1)).1 = (f z).1 := congrArg Prod.fst ((hΓ 1).trans δ.target)
    have hs : (Λ 1).2 = e.2 := congrArg Prod.snd he
    exact Prod.ext hf hs
  · intro he
    have hf : (γ 1).1 = (p e).1 := congrArg Prod.fst γ.target
    have hs : (Γ 1).2 = w.val.2 := congrArg Prod.snd he
    exact Prod.ext hf hs

/-- After fixing the parameter, the global and square-disc stabilizers agree.
Source: the vertical loop labels in `PrintedFibreMonodromyAgreement` and the order-two branch model. -/
theorem moving_disc_vertical_stabilizer_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let p := PowerDisc.puncturedProjection (pathComponent b) (k := 2) (by decide)
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap
      (pathComponent b) (k := 2) (by decide)
    let u := p (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val ↔
      (hp.monodromy l.toPath ⟨discModelPoint x, rfl⟩).val = discModelPoint x := by
  intro p hp u F w vertical
  let a := u.1.val.val
  let f := MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u.1
  let i := MarkedFullBaseGlobalSheet.includeCentre a
  have hi (z : PowerDisc.Punctured) : i (f z) = F (u.1, z) := Subtype.ext rfl
  let w' : MarkedFullBaseGlobalSheet.projection ⁻¹' {i (f u.2)} :=
    ⟨w.val, w.property.trans (hi u.2).symm⟩
  obtain ⟨access, haccess⟩ := vertical_orbit_exhaustion_aux
    hcover a (f u.2) w'.val w'.property
  let C := (MarkedFullBaseGlobalSheet.centreCover a).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let v := C.monodromy access (Classical.choose (h a))
  obtain ⟨r, hr, hr₁, chart, hinj, hchart, t, q, hq⟩ :=
    moving_disc_printed_power_chart_aux c hR hsep b j u.1 u.2 v
  let k := Path.Homotopic.projRight l.toPath
  have hprinted := LocalPowerStabilizer.based_local_power_stabilizer
    C f r hr hr₁ 2 (by decide) chart hinj hchart t v q hq k
  have hglobal := printed_global_vertical_stabilizer hcover h a w' access haccess (k.map f)
  have hmap :
      ((k.map f).map i).cast (hi u.2).symm (hi u.2).symm =
        (l.toPath.map vertical).map F := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective l.toPath
    dsimp only [k]
    rw [← hγ]
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext fun t ↦ hi (γ t).2)
  have htransport :
      (hcover.monodromy ((k.map f).map i) w').val =
        (hcover.monodromy ((l.toPath.map vertical).map F) w).val := by
    rw [← hmap]
    have cast_val {a b : MarkedFullBaseDescent.Configuration} (hab : b = a)
        (γ : Path.Homotopic.Quotient a a)
        (y : MarkedFullBaseGlobalSheet.projection ⁻¹' {a}) :
        (hcover.monodromy γ y).val =
          (hcover.monodromy (γ.cast hab hab) ⟨y.val, y.property.trans hab.symm⟩).val := by
      subst b
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact cast_val (hi u.2).symm ((k.map f).map i) w'
  refine Iff.trans ?_ (product_square_stabilizer_winding_aux (discModelPoint x) l.toPath).symm
  rw [← htransport]
  exact (show (((hcover.monodromy ((k.map f).map i) w').val = w'.val) ↔
    hcover.monodromy ((k.map f).map i) w' = w') from
      ⟨Subtype.ext, congrArg Subtype.val⟩).trans (hglobal.symm.trans hprinted)

#print axioms product_square_stabilizer_winding_aux
#print axioms MarkedCompactFibrePatchProofs.moving_disc_unbased_square_chart_aux
#print axioms MarkedCompactFibrePatchProofs.deck_translate_punctured_chart_aux
#print axioms moving_disc_printed_power_chart_aux

#print axioms moving_disc_vertical_stabilizer_aux

end MarkedCompactFibreProofs

theorem moving_disc_full_loop_range_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j) :
    (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide))
        (discModelPoint x)).range := by
  ext l
  exact (MarkedCompactFibreProofs.pullback_component_range_iff hcover _ x
    (discModelPoint_projects x) l).trans
    ((MarkedCompactFibreProofs.moving_disc_stabilizer_ignores_parameter_aux
      hcover c hR hsep b j x l).trans
      ((MarkedCompactFibreProofs.moving_disc_vertical_stabilizer_aux
        hcover h c hR hsep b j x l).trans
        (MarkedCompactFibreProofs.covering_range_iff _ _ (discModelPoint x) l).symm))


namespace MarkedCompactFibreProofs

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre)

-- Consumer binder in moving_disc_vertical_stabilizer_aux, after identifying
-- the fixed-parameter chart with its printed punctured sphere.
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : boundary_punctured 17)
    {s : (centreCover b).puncturedBase}
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b s})
    (l : Path.Homotopic.Quotient s s) :
    ∃ p : Path.Homotopic.Quotient (centreInfinity b) s,
      let C := (centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap
      let v := C.monodromy p (Classical.choose (h b))
      C.monodromy l v = v ↔ hcover.monodromy (l.map (includeCentre b)) w = w := by
  obtain ⟨p, hp⟩ := vertical_orbit_exhaustion_aux hcover b s w.val w.property
  exact ⟨p, printed_global_vertical_stabilizer hcover h b w p hp l⟩

-- The printed and global fixed-sheet tests share the winding criterion used
-- in moving_disc_vertical_stabilizer_aux.
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : boundary_punctured 17)
    (f : C(LocalPowerStabilizer.PuncturedDisc 1, (centreCover b).puncturedBase))
    {z : LocalPowerStabilizer.PuncturedDisc 1}
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b (f z)})
    (p : Path.Homotopic.Quotient (centreInfinity b) (f z))
    (hp : PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans (p.map (includeCentre b))) = w.val)
    (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (chart : C(LocalPowerStabilizer.PuncturedDisc 1, (centreCover b).puncturedSurface))
    (hinj : Function.Injective chart)
    (hchart : ∀ t, (centreCover b).puncturedMap (chart t) =
      f (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t))
    (t : LocalPowerStabilizer.PuncturedDisc 1)
    (access : Path.Homotopic.Quotient z (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t))
    (l : Path.Homotopic.Quotient z z) :
    let C := (centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap
    let v := C.monodromy p (Classical.choose (h b))
    (C.monodromy (access.map f) v).val = chart t →
      (hcover.monodromy ((l.map f).map (includeCentre b)) w = w ↔ (2 : ℤ) ∣ LocalPowerStabilizer.winding l) := by
  intro C v haccess
  exact (printed_global_vertical_stabilizer hcover h b w p hp (l.map f)).symm.trans
    (LocalPowerStabilizer.based_local_power_stabilizer C f a ha ha₁ 2 (by decide) chart hinj hchart t v
      access haccess l)

end MarkedCompactFibreProofs

-- The loop-range binder of the future patch construction in
-- printed_square_disc_match_patch_aux is exactly hloops of this comparison.
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcomponent : IsCoveringMap (discSheetProjection x)) :
    ∃ e : (pathComponent b × PowerDisc.Punctured) ≃ₜ pathComponent x,
      e (discModelPoint x) = ⟨x, Joined.refl x⟩ ∧
      ∀ w, discSheetProjection x (e w) = PowerDisc.puncturedProjection _ (k := 2) (by decide) w :=
  MarkedMovingDiscFill.moving_disc_sheet_comparison c hR hsep b j x hcomponent
    (hloops := moving_disc_full_loop_range_aux hcover h c hR hsep b j x)


end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
