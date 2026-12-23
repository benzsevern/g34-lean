module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDefs
public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModel
import all HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModelStepsProofs
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentation
import HodgeLean.Foundations.Program.TorusAlgebraizationB54AnalyticCoordinates
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.AbelianQuotient
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

namespace HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs

open G34PaperModuliA2W G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

private theorem schemeHom_eq_of_cover {X Y : Over (Spec ↧ℂ)} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] [IsProjective Y.hom] {V : Type}
    (cover : V → ComplexPoint X) (hsurj : Function.Surjective cover)
    (j k : X.left ⟶ Y.left) (hj : j ≫ Y.hom = X.hom) (hk : k ≫ Y.hom = X.hom)
    (hpoint : ∀ v, (cover v).left ≫ j = (cover v).left ≫ k) : j = k := by
  let f : X ⟶ Y := Over.homMk j hj
  let g : X ⟶ Y := Over.homMk k hk
  have hmaps : Point.map f = Point.map g := by
    funext x
    obtain ⟨v, rfl⟩ := hsurj x
    exact Over.OverMorphism.ext (hpoint v)
  exact congrArg (fun t : X ⟶ Y ↦ t.left) (abq_over_hom_ext_of_point_map hmaps)

set_option maxHeartbeats 400000 in
private theorem markedThetaMap_point {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q) {n : ℕ}
    (basis : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    let vec := b54_sectionCoordinates (Fin u.rank → ℤ) u.filtration u.weightOne Q basis z
    ∃ hvec : vec ≠ 0, (u.cover z).left ≫ e.hom.left ≫
      thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis ≫
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom = vectorToProjectiveSpace vec hvec := by
  let vec := b54_sectionCoordinates (Fin u.rank → ℤ) u.filtration u.weightOne Q basis z
  let y := b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z
  let k := thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis ≫
    (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom
  have hpoint : ∃ hvec : vec ≠ 0, y.left ≫ k = vectorToProjectiveSpace vec hvec :=
    G34GraphMarkedThetaModel.thetaBasisMap_point (Fin u.rank → ℤ) u.filtration
      u.weightOne Q hQ (n := n) basis z
  obtain ⟨hvec, hθ⟩ := hpoint
  have he' : Point.map e.hom (u.cover z) = y := by
    simpa only [add_zero] using he z
  have hleft : (u.cover z).left ≫ e.hom.left = y.left :=
    congrArg (fun x : ComplexPoint (b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q) ↦
      x.left) he'
  refine ⟨hvec, ?_⟩
  change (u.cover z).left ≫ e.hom.left ≫ k = vectorToProjectiveSpace vec hvec
  rw [← Category.assoc, hleft]
  exact hθ

set_option maxHeartbeats 400000 in
private theorem chart_eq_of_coordinate_values {X : Over (Spec ↧ℂ)} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] {V : Type} {n : ℕ}
    (cover nativeCover : V → ComplexPoint X) (hsurj : Function.Surjective cover)
    (hcover : ∀ v, cover v = nativeCover v)
    (j : X.left ⟶ ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ))
    (T : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hj : j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) = X.hom)
    (hT : T ≫ ProjSpace.π ℂ n = X.hom)
    (values vec : V → CoordinateSpace n) (scale : V → ℂ)
    (hscale : ∀ v, scale v ≠ 0) (hvalue : ∀ v, values v = scale v • vec v)
    (hnative : ∀ v, ∃ hv : values v ≠ 0,
      (nativeCover v).left ≫ j = vectorToProjectiveSpace (values v) hv)
    (hmarked : ∀ v, ∃ hv : vec v ≠ 0,
      (cover v).left ≫ T ≫ (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).hom =
        vectorToProjectiveSpace (vec v) hv) :
    j ≫ (ProjSpace.projectiveSpaceIso ℂ n).hom = T := by
  let a := s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))
  have ha : a.hom = (ProjSpace.projectiveSpaceIso ℂ n).inv :=
    G34GraphMarkedThetaModel.polynomialComparison_inv n
  let Y := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
  have hbase : (T ≫ a.hom) ≫ Y.hom = X.hom := by
    change (T ≫ a.hom) ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) = _
    rw [Category.assoc, ha]
    change T ≫ ProjSpace.projectiveSpaceComparison ℂ n ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) = _
    rw [ProjSpace.projectiveSpaceComparison_toBase]
    exact hT
  have : IsProjective Y.hom := ⟨⟨⟨n, 𝟙 _, Category.id_comp _⟩⟩⟩
  have hpoint (v : V) : (cover v).left ≫ j = (cover v).left ≫ (T ≫ a.hom) := by
    obtain ⟨hn, hjv⟩ := hnative v
    obtain ⟨hv, hTv⟩ := hmarked v
    have hvec (hn' : values v ≠ 0) :
        vectorToProjectiveSpace (values v) hn' = vectorToProjectiveSpace (vec v) hv := by
      revert hn'
      rw [hvalue v]
      intro _
      exact vectorToProjectiveSpace_smul (vec v) hv (scale v) (hscale v)
    calc
      _ = (nativeCover v).left ≫ j := congrArg (fun x : ComplexPoint X ↦ x.left ≫ j) (hcover v)
      _ = vectorToProjectiveSpace (values v) hn := hjv
      _ = vectorToProjectiveSpace (vec v) hv := hvec hn
      _ = _ := hTv.symm
  have hm : j = T ≫ a.hom :=
    schemeHom_eq_of_cover (Y := Y) cover hsurj j (T ≫ a.hom) hj hbase hpoint
  rw [hm, Category.assoc, ha, Iso.inv_hom_id, Category.comp_id]

-- The point certificates compare the chart immersion with the transported basis.
set_option maxHeartbeats 400000 in
private theorem chartMap_eq_thetaBasisMap {b : wtr_Domain 4}
    (frame : GraphCubeFrameData b) (w : frame.domain)
    (u : MarkedUniformization X[w.val])
    (lift : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X[w.val] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (basis : Module.Basis (Fin (frame.n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (hcover : ∀ v, u.cover (lift v) =
      theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift v))))
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
    (hvalue : ∀ i v, (basis i).val (lift v) =
      (frame.basis w i).val (graphThetaCoordinates w.val v)) :
    (frame.chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ frame.n).hom =
      e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis := by
  let T := thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis
  let cert := (frame.chart.2.2 w).choose_spec
  let j := (frame.chart.2.2 w).choose
  let cover : Cover → ComplexPoint X[w.val] := u.cover ∘ lift
  let nativeCover : Cover → ComplexPoint X[w.val] := fun v ↦
    theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift v)))
  let values : Cover → CoordinateSpace frame.n := fun v ↦ frame.values (w, v)
  let vec : Cover → CoordinateSpace frame.n := fun v ↦
    b54_sectionCoordinates (Fin u.rank → ℤ) u.filtration u.weightOne Q basis (lift v)
  let scale : Cover → ℂ := fun v ↦ graphPolarizationGauge w.val v ^ 3
  have hbase : (e.hom.left ≫ T) ≫ ProjSpace.π ℂ frame.n = X[w.val].hom := by
    rw [Category.assoc,
      HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions.thetaBasisMap_comp_π]
    exact Over.w e.hom
  have hvalues (v : Cover) : values v = scale v • vec v := by
    funext i
    exact (frame.evaluation w v i).trans (congrArg (scale v * ·) (hvalue i v).symm)
  have hscale (v : Cover) : scale v ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hnative (v : Cover) : ∃ hv : values v ≠ 0,
      (nativeCover v).left ≫ j = vectorToProjectiveSpace (values v) hv := cert.2.2 v
  let a := s2_polynomialProjectiveSpaceIso ℂ (Fin (frame.n + 1))
  have hmarked (v : Cover) : ∃ hv : vec v ≠ 0,
      (cover v).left ≫ (e.hom.left ≫ T) ≫ a.hom = vectorToProjectiveSpace (vec v) hv := by
    rw [Category.assoc e.hom.left T a.hom]
    exact markedThetaMap_point u Q hQ e basis he (lift v)
  exact chart_eq_of_coordinate_values (X := X[w.val]) (n := frame.n) cover nativeCover
    (u.surjective_cover.comp lift.surjective) hcover j (e.hom.left ≫ T) cert.2.1 hbase
    values vec scale hscale hvalues hnative hmarked

private theorem basis_map_eval {ι κ M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (source : Module.Basis ι ℂ M)
    (marked : Module.Basis ι ℂ N) (selected : Module.Basis κ ℂ M)
    (evalMarked : N →ₗ[ℂ] ℂ) (evalGraph : M →ₗ[ℂ] ℂ)
    (hmarked : ∀ j, evalMarked (marked j) = evalGraph (source j)) (i : κ) :
    evalMarked ((selected.map (source.equiv marked (Equiv.refl ι))) i) =
      evalGraph (selected i) := by
  let transport := source.equiv marked (Equiv.refl ι)
  have heval : evalMarked.comp transport.toLinearMap = evalGraph := by
    apply source.ext
    intro j
    change evalMarked (transport (source j)) = evalGraph (source j)
    exact (congrArg evalMarked (source.equiv_apply j marked (Equiv.refl ι))).trans (hmarked j)
  change evalMarked (transport (selected i)) = evalGraph (selected i)
  exact DFunLike.congr_fun heval (selected i)

set_option maxHeartbeats 400000 in
private theorem pullback_factorCoordinates {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (δ : Y ≅ X) {M : Y.left.Modules} {n : ℕ} (P : M.ProjPresentation Y.hom n)
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (basis : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
    (hP : P.toProj = δ.hom.left ≫ e.hom.left ≫
      thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis) :
    let L := (Scheme.Modules.pullback δ.inv.left).obj M
    let σ := fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction δ.inv.left).unit.app
      M).app ⊤ (P.σ i)
    ∃ C : HasFactorCoordinates X L u Q 3 0, ∀ i z,
      (C.sections ⊤ (analytifyGlobalSection X L (σ i))).val ⟨z, trivial⟩ = (basis i).val z := by
  let L := (Scheme.Modules.pullback δ.inv.left).obj M
  obtain ⟨pulled, hσ, hpull⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      δ.inv.left P
  let P' : L.ProjPresentation X.hom n :=
    ⟨pulled.σ, pulled.toProj, pulled.toProj_π.trans (Over.w δ.inv), pulled.frame,
      pulled.app_ratio_smul⟩
  have hδ : δ.inv.left ≫ δ.hom.left = 𝟙 X.left :=
    congrArg (fun f : X ⟶ X ↦ f.left) δ.inv_hom_id
  let T := thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis
  have hP' : P'.toProj = e.hom.left ≫ T := by
    change pulled.toProj = _
    rw [hpull, hP, ← Category.assoc, hδ, Category.id_comp]
  obtain ⟨C⟩ := referenceFactorCoordinates_of_thetaPresentation X u Q hQ 0 e basis P' he hP'
  refine ⟨C.coordinates, ?_⟩
  intro i z
  change (C.coordinates.sections ⊤ (analytifyGlobalSection X L
    (((Scheme.Modules.pullbackPushforwardAdjunction δ.inv.left).unit.app M).app ⊤
      (P.σ i)))).val ⟨z, trivial⟩ = _
  rw [← hσ i]
  exact C.basis_value i z

set_option maxHeartbeats 400000 in
/-- Proofs for the normalized analytic values of the retained sections. -/
theorem g34RetainedSections_analytify_eq_graphBasis_aux
    {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) {n : ℕ}
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
    (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let L := (Scheme.Modules.pullback δ.inv.left).obj A.pol
    let σ := fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction δ.inv.left).unit.app
      A.pol).app ⊤ (P.σ i)
    ∃ (u : MarkedUniformization X[w.val]) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (C : HasFactorCoordinates X[w.val] L u Q 3 0)
      (lift : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration),
      (∀ z, u.cover (lift z) =
        theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))) ∧
      ∀ i z, (C.sections ⊤ (analytifyGlobalSection X[w.val] L (σ i))).val ⟨lift z, trivial⟩ =
        ((graphCubeFrameAt b).basis w i).val (graphThetaCoordinates w.val z) := by
  classical
  let m := w.val
  let frame := graphCubeFrameAt b
  let centered := graphCubeFrameAt m
  let source := centered.basis ⟨m, centered.center_mem⟩
  have hmodel := G34GraphMarkedThetaModel.exists_graphMarkedThetaModel m
  obtain ⟨u, _, lift, Q, hQ, e, marked, _, _, _, _, hcover, he, hmarked, _⟩ := hmodel
  let transport := source.equiv marked (Equiv.refl (Fin (centered.n + 1)))
  let basis := (frame.basis w).map transport
  have hvalue (i : Fin (frame.n + 1)) (z : Cover) :
      (basis i).val (lift z) = (frame.basis w i).val (graphThetaCoordinates m z) := by
    let evalMarked := b54_sectionEval (Fin u.rank → ℤ) u.filtration u.weightOne Q (lift z)
    let evalGraph := b54_sectionEval (weil_period_Lattice (Fin 4 ⊕ Fin 4))
      (filtration m) (graphPolarization_weightOne m)
      (weil_period_E (weil_period_diag 3 1)) (graphThetaCoordinates m z)
    change evalMarked (basis i) = evalGraph (frame.basis w i)
    exact basis_map_eval source marked (frame.basis w) evalMarked evalGraph (fun j ↦ hmarked j z) i
  let J := retainedCubicImmersion w
  let T := thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ basis
  have hmap : J = e.hom.left ≫ T :=
    chartMap_eq_thetaBasisMap frame w u lift Q hQ e basis hcover he hvalue
  have hmarkedPresentation : P.toProj = δ.hom.left ≫ e.hom.left ≫ T :=
    hP.trans (congrArg (fun f ↦ δ.hom.left ≫ f) hmap)
  have hcoordinates := pullback_factorCoordinates (X := X[m]) (Y := Over.mk A.f)
    δ P u Q hQ e basis he hmarkedPresentation
  obtain ⟨C, hsections⟩ := hcoordinates
  exact ⟨u, Q, C, lift, hcover, fun i z ↦ (hsections i (lift z)).trans (hvalue i z)⟩

end HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs.g34RetainedSections_analytify_eq_graphBasis_aux
