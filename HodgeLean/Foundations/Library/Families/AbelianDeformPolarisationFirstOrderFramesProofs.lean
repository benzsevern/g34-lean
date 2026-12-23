module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesDefs
public import HodgeLean.Foundations.Library.Families.DualNumberThickening
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesCech
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjection
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
public import HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual

/-! Open forms of the three steps of `translationClass_pullback_eq_of_iso`: first-order frames of a
translation difference, their pullback along a Čech pullback datum, and equality of the classes of
isomorphic modules with first-order frames. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)
open Stacks.CategoryTheory.CechComplex (inter interπ)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

namespace AbelianDeformPolarisationFirstOrderFramesProofs

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules

/-- Ring maps on sections compose along a commuting triangle of schemes. -/
private theorem appLE_apply_appLE_of_comp_eq {A B C : Scheme.{u}} {φ : A ⟶ B} {g : B ⟶ C} {g' : A ⟶ C}
    (h : φ ≫ g = g') {U : C.Opens} {V : B.Opens} {W : A.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (hW : W ≤ φ ⁻¹ᵁ V) (hW' : W ≤ g' ⁻¹ᵁ U) (x : Γ(C, U)) :
    (φ.appLE V W hW).hom ((g.appLE U V hV).hom x) = (g'.appLE U W hW').hom x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  subst h
  rfl

/-- Restricting the pullback of a section twice equals pulling back its restriction and
restricting once. -/
private theorem pullback_unit_res_res {A B : Scheme.{u}} (φ : A ⟶ B) (M : B.Modules) {U V : B.Opens}
    (h : V ≤ U) {W₀ W : A.Opens} (hB : W₀ ≤ φ ⁻¹ᵁ U) (hA : W ≤ W₀) (hW : W ≤ φ ⁻¹ᵁ V)
    (s : Γ(M, U)) :
    ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hA).op
        (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hB).op
          (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app U s)) =
      ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
        (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app V
          (M.presheaf.map (homOfLE h).op s)) := by
  have e := FramePullback.res_eta φ M h s
  change _ = ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
    (FramePullback.eta φ M V (FramePullback.res M h s))
  rw [← e]
  change ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hA).op
      (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hB).op
        (FramePullback.eta φ M U s)) =
    ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
      (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE (φ.preimage_mono h)).op
        (FramePullback.eta φ M U s))
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

/-- The pullback of a scalar multiple, restricted to an open, is the restricted pulled-back
scalar times the restricted pulled-back section. -/
private theorem pullback_unit_res_smul {A B : Scheme.{u}} (φ : A ⟶ B) (M : B.Modules) {V : B.Opens}
    {W : A.Opens} (hW : W ≤ φ ⁻¹ᵁ V) (r : Γ(B, V)) (s : Γ(M, V)) :
    ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
        (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app V (r • s)) =
      (φ.appLE V W hW).hom r •
        ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
          (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app V s) := by
  have e := FramePullback.eta_smul φ M V r s
  change ((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hW).op
      (FramePullback.eta φ M V (r • s)) = _
  rw [e, Scheme.Modules.map_smul]
  rfl

/-- The ring map along a commuting square of schemes carries the pullback of a section from the
target to the pullback of its image in the side. -/
private theorem appLE_app_apply_of_comp_eq {A B C D : Scheme.{u}} {φ : A ⟶ B} {g : B ⟶ C} {g' : A ⟶ D}
    {f : D ⟶ C} (h : φ ≫ g = g' ≫ f) {U : C.Opens} {U' : D.Opens} (hU' : U' ≤ f ⁻¹ᵁ U)
    (hW : g' ⁻¹ᵁ U' ≤ φ ⁻¹ᵁ (g ⁻¹ᵁ U)) (x : Γ(C, U)) :
    (φ.appLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ U') hW).hom ((g.app U).hom x) =
      (g'.app U').hom ((f.appLE U U' hU').hom x) := by
  have hW' : g' ⁻¹ᵁ U' ≤ (g' ≫ f) ⁻¹ᵁ U := by
    rw [← h, Scheme.Hom.comp_preimage]; exact hW
  rw [← g.appLE_eq_app, ← g'.appLE_eq_app, appLE_apply_appLE_of_comp_eq h le_rfl hW hW',
    appLE_apply_appLE_of_comp_eq rfl hU' le_rfl hW']

end AbelianDeformPolarisationFirstOrderFramesProofs

namespace AbelianDeformPolarisationFirstOrderFramesProofs

/-- A morphism of split thickenings over the dual numbers carries the dual-number generator to the
dual-number generator. -/
private theorem appLE_epsilonSection {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {φ : pullback Y.hom (SquareZero.toBase k k) ⟶ pullback X.hom (SquareZero.toBase k k)}
    (hφ : φ ≫ pullback.snd X.hom (SquareZero.toBase k k) = pullback.snd Y.hom (SquareZero.toBase k k))
    {V : (pullback X.hom (SquareZero.toBase k k)).Opens}
    {W : (pullback Y.hom (SquareZero.toBase k k)).Opens} (hW : W ≤ φ ⁻¹ᵁ V) :
    (φ.appLE V W hW).hom (epsilonSection X V) = epsilonSection Y W := by
  have key := appLE_apply_appLE_of_comp_eq hφ (U := ⊤) (V := V) (W := W) le_top hW le_top
    ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom (TrivSqZeroExt.inr 1))
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply] at key
  simp only [epsilonSection, Scheme.Modules.GlueOfCocycle.rO, Scheme.Hom.appLE,
    CommRingCat.comp_apply]
  exact key

/-- The tensor of two restricted pulled-back sections, restricted further, changes by the product
of the pulled-back scalars when each section changes by a scalar on the image open. -/
private theorem tensorSections_pullback_res_eq_smul {A B : Scheme.{u}} (φ ψ : A ⟶ B) (M N : B.Modules)
    {Ui Uj W : B.Opens} {Vi Vj V : A.Opens} (hiW : W ≤ Ui) (hjW : W ≤ Uj)
    (hφi : Vi ≤ φ ⁻¹ᵁ Ui) (hψi : Vi ≤ ψ ⁻¹ᵁ Ui) (hφj : Vj ≤ φ ⁻¹ᵁ Uj) (hψj : Vj ≤ ψ ⁻¹ᵁ Uj)
    (hVi : V ≤ Vi) (hVj : V ≤ Vj) (hφ : V ≤ φ ⁻¹ᵁ W) (hψ : V ≤ ψ ⁻¹ᵁ W)
    (ei : Γ(M, Ui)) (ej : Γ(M, Uj)) (fi : Γ(N, Ui)) (fj : Γ(N, Uj)) (c d : Γ(B, W))
    (he : M.presheaf.map (homOfLE hjW).op ej = c • M.presheaf.map (homOfLE hiW).op ei)
    (hf : N.presheaf.map (homOfLE hjW).op fj = d • N.presheaf.map (homOfLE hiW).op fi) :
    ((Scheme.Modules.pullback φ).obj M ⊗ (Scheme.Modules.pullback ψ).obj N).presheaf.map
        (homOfLE hVj).op (Scheme.Modules.tensorSections
          (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hφj).op
            (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app Uj ej))
          (((Scheme.Modules.pullback ψ).obj N).presheaf.map (homOfLE hψj).op
            (((Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app N).app Uj fj))) =
      ((φ.appLE W V hφ).hom c * (ψ.appLE W V hψ).hom d) •
        ((Scheme.Modules.pullback φ).obj M ⊗ (Scheme.Modules.pullback ψ).obj N).presheaf.map
          (homOfLE hVi).op (Scheme.Modules.tensorSections
            (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE hφi).op
              (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app Ui ei))
            (((Scheme.Modules.pullback ψ).obj N).presheaf.map (homOfLE hψi).op
              (((Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app N).app Ui fi))) := by
  rw [Scheme.Modules.map_homOfLE_tensorSections, Scheme.Modules.map_homOfLE_tensorSections,
    pullback_unit_res_res φ M hjW hφj hVj hφ, pullback_unit_res_res ψ N hjW hψj hVj hψ,
    pullback_unit_res_res φ M hiW hφi hVi hφ, pullback_unit_res_res ψ N hiW hψi hVi hψ, he, hf,
    pullback_unit_res_smul, pullback_unit_res_smul, Scheme.Modules.tensorSections_smul_left,
    Scheme.Modules.tensorSections_smul_right, smul_smul]

/-- Frames `e i` of `M` and `f i` of `N` on opens `U i` give frames of `φ^* M ⊗ ψ^* N` on the
preimages `ψ⁻¹ U i`, whose change of frame is the product of the pulled-back changes of frame. -/
private theorem exists_tensor_pullback_frames {A B : Scheme.{u}} (φ ψ : A ⟶ B) (M N : B.Modules)
    {ι : Type*} (U : ι → B.Opens) (hle : ∀ i, ψ ⁻¹ᵁ U i ≤ φ ⁻¹ᵁ U i) {e : ∀ i, Γ(M, U i)}
    {f : ∀ i, Γ(N, U i)} (he : ∀ i, Scheme.Modules.IsFrameOn (e i) (U i))
    (hf : ∀ i, Scheme.Modules.IsFrameOn (f i) (U i)) :
    ∃ m : ∀ i, Γ((Scheme.Modules.pullback φ).obj M ⊗ (Scheme.Modules.pullback ψ).obj N,
        ψ ⁻¹ᵁ U i),
      (∀ i, Scheme.Modules.IsFrameOn (m i) (ψ ⁻¹ᵁ U i)) ∧
      ∀ (i j : ι) (W : B.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hW : ψ ⁻¹ᵁ W ≤ φ ⁻¹ᵁ W)
        (c d : Γ(B, W)),
        M.presheaf.map (homOfLE hj).op (e j) = c • M.presheaf.map (homOfLE hi).op (e i) →
        N.presheaf.map (homOfLE hj).op (f j) = d • N.presheaf.map (homOfLE hi).op (f i) →
        ((Scheme.Modules.pullback φ).obj M ⊗ (Scheme.Modules.pullback ψ).obj N).presheaf.map
            (homOfLE (ψ.preimage_mono hj)).op (m j) =
          ((φ.appLE W (ψ ⁻¹ᵁ W) hW).hom c * (ψ.app W).hom d) •
            ((Scheme.Modules.pullback φ).obj M ⊗ (Scheme.Modules.pullback ψ).obj N).presheaf.map
              (homOfLE (ψ.preimage_mono hi)).op (m i) := by
  refine ⟨fun i => Scheme.Modules.tensorSections
      (((Scheme.Modules.pullback φ).obj M).presheaf.map (homOfLE (hle i)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app (U i) (e i)))
      (((Scheme.Modules.pullback ψ).obj N).presheaf.map (homOfLE (le_refl (ψ ⁻¹ᵁ U i))).op
        (((Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app N).app (U i) (f i))),
    fun i => ?_, fun i j W hi hj hW c d hej hfj => ?_⟩
  · exact Scheme.Modules.IsFrameOn.tensorSections
      (((HodgeLean.Foundations.Library.Hilbert.pullback_isFrameOn φ (he i)).map
        (homOfLE (hle i))).mono (hle i))
      ((HodgeLean.Foundations.Library.Hilbert.pullback_isFrameOn ψ (hf i)).map
        (homOfLE (le_refl _)))
  · rw [← ψ.appLE_eq_app]
    exact tensorSections_pullback_res_eq_smul φ ψ M N hi hj (hle i) le_rfl (hle j) le_rfl
      (ψ.preimage_mono hi) (ψ.preimage_mono hj) hW le_rfl (e i) (e j) (f i) (f j) c d hej hfj

/-- The glued frames, carried along an isomorphism, change by the cocycle on every open of an
overlap. -/
private theorem map_glueFrame_iso_eq_smul {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    (g : Scheme.Modules.UnitCocycle U) {L : X.Modules} (e : Scheme.Modules.glueOfCocycle g ≅ L)
    (i j : ι) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) :
    L.presheaf.map (homOfLE hj).op (e.hom.app (U j) (Scheme.Modules.glueFrame g j)) =
      Scheme.Modules.GlueOfCocycle.rO (le_inf hi hj) (g.u i j) •
        L.presheaf.map (homOfLE hi).op (e.hom.app (U i) (Scheme.Modules.glueFrame g i)) := by
  have nat : ∀ {U V : X.Opens} (h : V ≤ U) (s : Γ(Scheme.Modules.glueOfCocycle g, U)),
      L.presheaf.map (homOfLE h).op (e.hom.app U s) =
        e.hom.app V ((Scheme.Modules.glueOfCocycle g).presheaf.map (homOfLE h).op s) :=
    fun {U V} h s => (congrFun (congrArg
      (fun f => (ConcreteCategory.hom f : Γ(Scheme.Modules.glueOfCocycle g, U) → Γ(L, V)))
      ((e.hom.mapPresheaf).naturality (homOfLE h).op)) s).symm
  have hres : ∀ k (hk : W ≤ U k) (hk' : U i ⊓ U j ≤ U k),
      (Scheme.Modules.glueOfCocycle g).presheaf.map (homOfLE hk).op
          (Scheme.Modules.glueFrame g k) =
        (Scheme.Modules.glueOfCocycle g).presheaf.map (homOfLE (le_inf hi hj)).op
          ((Scheme.Modules.glueOfCocycle g).presheaf.map (homOfLE hk').op
            (Scheme.Modules.glueFrame g k)) := by
    intro k hk hk'
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [nat, nat, hres j hj inf_le_right, hres i hi inf_le_left,
    Scheme.Modules.map_glueFrame_eq_smul, Scheme.Modules.map_smul, Scheme.Modules.Hom.app_smul]

end AbelianDeformPolarisationFirstOrderFramesProofs

theorem translationDifference_firstOrderFrames_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (u : Lie X G) :
    let t := SquareZero.toBase k k
    let Δ := (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    ∃ m : ∀ i, Γ(Δ, pullback.fst X.hom t ⁻¹ᵁ K.U i),
      FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom (C.cycles u)) := by
  intro t Δ
  obtain ⟨eL⟩ := hL
  obtain ⟨s', hs', hrel⟩ :=
    HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual.exists_dual_frames_of_frames
      (U := K.U) (s := fun i => eL.hom.app (K.U i) (Scheme.Modules.glueFrame g i))
      (fun i => (Scheme.Modules.isFrameOn_glueFrame g i).map_iso eL)
  obtain ⟨m, hm, hmrel⟩ :=
    AbelianDeformPolarisationFirstOrderFramesProofs.exists_tensor_pullback_frames
      (G.mulRight t ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)
      (pullback.fst X.hom t) L (Scheme.Modules.dual L) K.U (fun i => (C.opens_eq u (K.U i)).le)
      (e := fun i => eL.hom.app (K.U i) (Scheme.Modules.glueFrame g i))
      (fun i => (Scheme.Modules.isFrameOn_glueFrame g i).map_iso eL) hs'
  refine ⟨m, hm, fun ij => ?_⟩
  have hiW : inter K.U ij ≤ K.U (ij 0) := leOfHom (interπ K.U ij 0)
  have hjW : inter K.U ij ≤ K.U (ij 1) := leOfHom (interπ K.U ij 1)
  have hcd : Scheme.Modules.GlueOfCocycle.rO (le_inf hiW hjW) (g.u (ij 0) (ij 1)) *
      Scheme.Modules.GlueOfCocycle.rO (le_inf hjW hiW) (g.u (ij 1) (ij 0)) = 1 := by
    have h := g.cocycle_le (ij 0) (ij 1) (ij 0) (le_inf hiW hjW) (le_inf hjW hiW)
      (le_inf hiW hiW)
    rwa [g.refl, map_one] at h
  have he := AbelianDeformPolarisationFirstOrderFramesProofs.map_glueFrame_iso_eq_smul g eL
    (ij 0) (ij 1) hiW hjW
  have hov : ((G.mulRight t ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩).appLE
      (inter K.U ij) (pullback.fst X.hom t ⁻¹ᵁ inter K.U ij)
        (C.opens_eq u (inter K.U ij)).le).hom
        (Scheme.Modules.GlueOfCocycle.rO (le_inf hiW hjW) (g.u (ij 0) (ij 1))) =
      (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ inter K.U ij) *
        ((pullback.fst X.hom t).app (inter K.U ij)).hom
          ((Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
            1 ij).hom (((structureCech X K).iCycles 1).hom (C.cycles u)))) *
        ((pullback.fst X.hom t).app (inter K.U ij)).hom
          (Scheme.Modules.GlueOfCocycle.rO (le_inf hiW hjW) (g.u (ij 0) (ij 1))) :=
    C.on_overlap u ij
  refine (hmrel (ij 0) (ij 1) (inter K.U ij) hiW hjW (C.opens_eq u (inter K.U ij)).le _ _ he
    (hrel (ij 0) (ij 1) (inter K.U ij) hiW hjW _ _ hcd he)).trans ?_
  rw [hov, mul_assoc, ← map_mul, hcd, map_one, mul_one]

theorem firstOrderFrames_pullback_aux
    {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {K : X.left.OrderedAffineCover} {K' : Y.left.OrderedAffineCover}
    (f : Y ⟶ X) (F : CechPullback f K K')
    {M : (pullback X.hom (SquareZero.toBase k k)).Modules}
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (z : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom z)) :
    let t := SquareZero.toBase k k
    let φ : pullback Y.hom t ⟶ pullback X.hom t :=
      pullback.map Y.hom t X.hom t f.left (𝟙 _) (𝟙 _) (by simp [Over.w f]) (by simp)
    ∃ m' : ∀ i, Γ((Scheme.Modules.pullback φ).obj M, pullback.fst Y.hom t ⁻¹ᵁ K'.U i),
      FirstOrderFrames Y K' m'
        (((structureCech Y K').iCycles 1).hom ((HomologicalComplex.cyclesMap F.cochain 1).hom z)) := by
  intro t φ
  have hfst : φ ≫ pullback.fst X.hom t = pullback.fst Y.hom t ≫ f.left := by
    simp only [φ, pullback.lift_fst]
  have hsnd : φ ≫ pullback.snd X.hom t = pullback.snd Y.hom t := by
    simp only [φ, pullback.lift_snd, Category.comp_id]
  have hpre (U : X.left.Opens) :
      φ ⁻¹ᵁ (pullback.fst X.hom t ⁻¹ᵁ U) = pullback.fst Y.hom t ⁻¹ᵁ (f.left ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hfst, Scheme.Hom.comp_preimage]
  have hle {U : X.left.Opens} {U' : Y.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U) :
      pullback.fst Y.hom t ⁻¹ᵁ U' ≤ φ ⁻¹ᵁ (pullback.fst X.hom t ⁻¹ᵁ U) := by
    rw [hpre]; exact (pullback.fst Y.hom t).preimage_mono h
  refine ⟨fun j => ((Scheme.Modules.pullback φ).obj M).presheaf.map
      (homOfLE (hle (F.mapsTo j))).op
      (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app _ (m (F.chart j))),
    fun j => ?_, fun ij => ?_⟩
  · exact ((HodgeLean.Foundations.Library.Hilbert.pullback_isFrameOn φ (hm.1 (F.chart j))).map
      (homOfLE (hle (F.mapsTo j)))).mono (hle (F.mapsTo j))
  · have hW'V : pullback.fst Y.hom t ⁻¹ᵁ inter K'.U ij ≤
        φ ⁻¹ᵁ (pullback.fst X.hom t ⁻¹ᵁ inter K.U (F.chart ∘ ij)) := hle (F.tupleMapsTo 1 ij)
    have hcyc : ((structureCech Y K').iCycles 1).hom
        ((HomologicalComplex.cyclesMap F.cochain 1).hom z) =
          (F.cochain.f 1).hom (((structureCech X K).iCycles 1).hom z) := by
      have := congrArg (fun g => ModuleCat.Hom.hom g z) (HomologicalComplex.cyclesMap_i F.cochain 1)
      exact this
    have hring : (φ.appLE _ _ hW'V).hom
        (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ inter K.U (F.chart ∘ ij)) *
          ((pullback.fst X.hom t).app (inter K.U (F.chart ∘ ij))).hom
            ((Stacks.CategoryTheory.CechComplex.π K.U
              (AbelianDeformCohomology.structureSections X) 1 (F.chart ∘ ij)).hom
              (((structureCech X K).iCycles 1).hom z))) =
        1 + epsilonSection Y (pullback.fst Y.hom t ⁻¹ᵁ inter K'.U ij) *
          ((pullback.fst Y.hom t).app (inter K'.U ij)).hom
            ((Stacks.CategoryTheory.CechComplex.π K'.U
              (AbelianDeformCohomology.structureSections Y) 1 ij).hom
              (((structureCech Y K').iCycles 1).hom
                ((HomologicalComplex.cyclesMap F.cochain 1).hom z))) := by
      rw [map_add, map_one, map_mul,
        AbelianDeformPolarisationFirstOrderFramesProofs.appLE_epsilonSection hsnd,
        AbelianDeformPolarisationFirstOrderFramesProofs.appLE_app_apply_of_comp_eq hfst
          (F.tupleMapsTo 1 ij) hW'V ((Stacks.CategoryTheory.CechComplex.π K.U
              (AbelianDeformCohomology.structureSections X) 1 (F.chart ∘ ij)).hom
              (((structureCech X K).iCycles 1).hom z)),
        hcyc, F.component_apply 1 ij (((structureCech X K).iCycles 1).hom z)]
    have hz : M.presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono
          (leOfHom (interπ K.U (F.chart ∘ ij) 1)))).op (m ((F.chart ∘ ij) 1)) =
        (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ inter K.U (F.chart ∘ ij)) *
            ((pullback.fst X.hom t).app (inter K.U (F.chart ∘ ij))).hom
              ((Stacks.CategoryTheory.CechComplex.π K.U
                (AbelianDeformCohomology.structureSections X) 1 (F.chart ∘ ij)).hom
                (((structureCech X K).iCycles 1).hom z))) •
          M.presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono
            (leOfHom (interπ K.U (F.chart ∘ ij) 0)))).op (m ((F.chart ∘ ij) 0)) :=
      hm.2 (F.chart ∘ ij)
    refine (AbelianDeformPolarisationFirstOrderFramesProofs.pullback_unit_res_res φ M
      ((pullback.fst X.hom t).preimage_mono (leOfHom (interπ K.U (F.chart ∘ ij) 1)))
      (hle (F.mapsTo (ij 1))) _ hW'V (m ((F.chart ∘ ij) 1))).trans ?_
    refine (congrArg (fun s => ((Scheme.Modules.pullback φ).obj M).presheaf.map
      (homOfLE hW'V).op (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app M).app _ s))
      hz).trans ?_
    refine (AbelianDeformPolarisationFirstOrderFramesProofs.pullback_unit_res_smul φ M hW'V _
      _).trans ?_
    exact congrArg₂ (· • ·) hring
      (AbelianDeformPolarisationFirstOrderFramesProofs.pullback_unit_res_res φ M
        ((pullback.fst X.hom t).preimage_mono (leOfHom (interπ K.U (F.chart ∘ ij) 0)))
        (hle (F.mapsTo (ij 0))) _ hW'V (m ((F.chart ∘ ij) 0))).symm

namespace AbelianDeformPolarisationFirstOrderFramesProofs

/-- First-order frames transport along an isomorphism of modules. -/
private theorem firstOrderFrames_map_iso {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {K : X.left.OrderedAffineCover} {M N : (pullback X.hom (SquareZero.toBase k k)).Modules}
    (e : N ≅ M) {n : ∀ i, Γ(N, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    {z : (structureCech X K).X 1} (hn : FirstOrderFrames X K n z) :
    FirstOrderFrames X K
      (fun i => e.hom.app (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i) (n i)) z := by
  have nat : ∀ {U V : (pullback X.hom (SquareZero.toBase k k)).Opens} (h : V ≤ U) (s : Γ(N, U)),
      M.presheaf.map (homOfLE h).op (e.hom.app U s) =
        e.hom.app V (N.presheaf.map (homOfLE h).op s) := fun {U V} h s =>
    (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(N, U) → Γ(M, V)))
      ((e.hom.mapPresheaf).naturality (homOfLE h).op)) s).symm
  refine ⟨fun i => (hn.1 i).map_iso e, fun ij => ?_⟩
  rw [nat, nat, hn.2 ij, Scheme.Modules.Hom.app_smul]

/-- Two frames of a module on the same open differ by a unit. -/
private theorem exists_isUnit_smul_eq_of_isFrameOn {Y : Scheme.{u}} {M : Y.Modules} {W : Y.Opens}
    {m n : Γ(M, W)} (hm : Scheme.Modules.IsFrameOn m W) (hn : Scheme.Modules.IsFrameOn n W) :
    ∃ l : Γ(Y, W), IsUnit l ∧ n = l • m := by
  have hid : ∀ x : Γ(M, W), M.presheaf.map (homOfLE (le_refl W)).op x = x := fun x => by simp
  obtain ⟨l, hl, -⟩ := hm.existsUnique (le_refl W) le_rfl n
  obtain ⟨l', hl', -⟩ := hn.existsUnique (le_refl W) le_rfl m
  rw [hid] at hl hl'
  refine ⟨l, IsUnit.of_mul_eq_one_right l' ?_, hl.symm⟩
  have h2 : (l' * l) • M.presheaf.map (homOfLE (le_refl W)).op m =
      (1 : Γ(Y, W)) • M.presheaf.map (homOfLE (le_refl W)).op m := by
    rw [hid, mul_smul, hl, hl', one_smul]
  exact (hm (le_refl W) le_rfl).1 h2

/-- Two first-order frame families of one module related by `n i = l i • m i` have their
coefficients related on each overlap: `l (ij 1) (1 + ε a) = (1 + ε b) l (ij 0)` there. -/
private theorem coeff_overlap_of_smul_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {K : X.left.OrderedAffineCover} {M : (pullback X.hom (SquareZero.toBase k k)).Modules}
    {m n : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    {za zb : (structureCech X K).X 1} (hm : FirstOrderFrames X K m za)
    (hn : FirstOrderFrames X K n zb)
    (l : ∀ i, Γ(pullback X.hom (SquareZero.toBase k k),
      pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i))
    (hl : ∀ i, n i = l i • m i) (ij : Fin 2 → K.ι) :
    ((pullback X.hom (SquareZero.toBase k k)).presheaf.map
        (homOfLE ((pullback.fst X.hom (SquareZero.toBase k k)).preimage_mono
          (leOfHom (interπ K.U ij 1)))).op).hom (l (ij 1)) *
      (1 + epsilonSection X (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ inter K.U ij) *
        ((pullback.fst X.hom (SquareZero.toBase k k)).app (inter K.U ij)).hom
          ((Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
            1 ij).hom za)) =
    (1 + epsilonSection X (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ inter K.U ij) *
        ((pullback.fst X.hom (SquareZero.toBase k k)).app (inter K.U ij)).hom
          ((Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
            1 ij).hom zb)) *
      ((pullback X.hom (SquareZero.toBase k k)).presheaf.map
        (homOfLE ((pullback.fst X.hom (SquareZero.toBase k k)).preimage_mono
          (leOfHom (interπ K.U ij 0)))).op).hom (l (ij 0)) := by
  have h1 := hn.2 ij
  rw [hl (ij 1), hl (ij 0), Scheme.Modules.map_smul, Scheme.Modules.map_smul, hm.2 ij, smul_smul,
    smul_smul] at h1
  exact (hm.1 (ij 0) ((pullback.fst X.hom (SquareZero.toBase k k)).preimage_mono
    (leOfHom (interπ K.U ij 0))) ((pullback.fst X.hom (SquareZero.toBase k k)).preimage_mono
    (leOfHom (interπ K.U ij 0)))).1 h1

end AbelianDeformPolarisationFirstOrderFramesProofs

theorem homologyπ_eq_of_iso_firstOrderFrames_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
    {M N : (pullback X.hom (SquareZero.toBase k k)).Modules} (e : M ≅ N)
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    {n : ∀ i, Γ(N, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (a b : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom a))
    (hn : FirstOrderFrames X K n (((structureCech X K).iCycles 1).hom b)) :
    ((structureCech X K).homologyπ 1).hom a = ((structureCech X K).homologyπ 1).hom b := by
  obtain ⟨n', hn'⟩ : ∃ n' : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i),
      FirstOrderFrames X K n' (((structureCech X K).iCycles 1).hom b) :=
    ⟨_, AbelianDeformPolarisationFirstOrderFramesProofs.firstOrderFrames_map_iso e.symm hn⟩
  choose l hlu hl using fun i =>
    AbelianDeformPolarisationFirstOrderFramesProofs.exists_isUnit_smul_eq_of_isFrameOn
      (hm.1 i) (hn'.1 i)
  have hsplit : ∀ i, ∃ α β : Γ(X.left, K.U i),
      l i = ((pullback.fst X.hom (SquareZero.toBase k k)).app (K.U i)).hom α +
        epsilonSection X (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i) *
          ((pullback.fst X.hom (SquareZero.toBase k k)).app (K.U i)).hom β := fun i => by
    obtain ⟨⟨α, β⟩, h⟩ :=
      (DualNumberThickening.bijective_fst_app_add_epsilon_mul_of_isAffineOpen X
        (K.isAffineOpen i)).2 (l i)
    exact ⟨α, β, h.symm⟩
  choose α β hαβ using hsplit
  have hunit : ∀ i, IsUnit (α i) := fun i =>
    DualNumberThickening.isUnit_of_isUnit_fst_app_add_epsilon_mul X (K.isAffineOpen i)
      (hαβ i ▸ hlu i)
  have key : ∀ ij : Fin 2 → K.ι,
      ((Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
          1 ij).hom (((structureCech X K).iCycles 1).hom a) : Γ(X.left, inter K.U ij)) -
        (Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
          1 ij).hom (((structureCech X K).iCycles 1).hom b) =
      (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 0))).op).hom
          (↑(hunit (ij 0)).unit⁻¹ * β (ij 0)) -
        (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 1))).op).hom
          (↑(hunit (ij 1)).unit⁻¹ * β (ij 1)) := by
    intro ij
    have hov := AbelianDeformPolarisationFirstOrderFramesProofs.coeff_overlap_of_smul_eq hm hn' l
      hl ij
    rw [hαβ (ij 1), hαβ (ij 0), DualNumberThickening.res_fst_app_add_epsilon_mul,
      DualNumberThickening.res_fst_app_add_epsilon_mul] at hov
    have h5 := DualNumberThickening.sub_eq_of_mul_one_add_epsilon_eq X hov
      (v₀ := (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 0))).op).hom
        ↑(hunit (ij 0)).unit⁻¹)
      (v₁ := (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 1))).op).hom
        ↑(hunit (ij 1)).unit⁻¹)
      (by rw [← map_mul, IsUnit.val_inv_mul, map_one])
      (by rw [← map_mul, IsUnit.val_inv_mul, map_one])
    rw [map_mul, map_mul]
    exact h5
  exact AbelianDeformPolarisationFirstOrderFramesCech.homologyπ_eq_of_components_sub_eq X a b
    (fun i => ↑(hunit i).unit⁻¹ * β i) key

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
