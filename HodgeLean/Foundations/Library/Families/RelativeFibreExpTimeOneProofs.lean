module

public import HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOneDefs
import HodgeLean.Adapters.UniformizationBiholomorphic
import HodgeLean.Foundations.Library.Families.SmoothPullbackFibre
import HodgeLean.Foundations.Library.Families.SmoothPullbackAffineMaps
import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.EtaleHolomorphicEvaluation
import HodgeLean.Adapters.NormalConeB4aGysinAffineEvaluationCompat

/-! # Proof targets for the time-one comparison -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open Set Metric TopologicalSpace Filter Manifold
open HodgeLean.Adapters HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne

open RelativeTorusExponential (fibreExp pointInPullback)
open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open SmoothPullbackAtlas (AnalyticPullback IsEtaleCoordinateChart)

private theorem holomorphic_sheet_evaluation
    {X M : Over (Spec ↧ℂ)} (p : X ⟶ M) {r : ℕ}
    {W : M.left.Opens} {V : X.left.Opens} {coord : Fin r → Γ(X.left, V)}
    (hcoord : IsEtaleCoordinateChart p W V coord) (σ : ComplexPoint M)
    {D : Set (Fin r → ℂ)} (hD : IsOpen D) (z : D → Point.overOpen (X := X) V)
    (hz : Continuous z) (hbase : ∀ x, Point.map p (z x).val = σ)
    (offset : Fin r → ℂ)
    (hread : ∀ x i, Point.evaluate V (coord i) (z x).val = x.val i + offset i)
    (s : Γ(X.left, V)) :
    (an_manifoldSpace (Fin r → ℂ) (Fin r → ℂ)).IsHolFun
      (fun x : D ↦ Point.evaluate V s (z x).val) := by
  obtain ⟨hV, U, _, hVU, a, ha, haC, hXa⟩ := hcoord
  let R := Γ(M.left, U.1)
  let P := MvPolynomial (Fin r) R
  let C := Γ(X.left, V)
  let : Algebra ℂ R := overSpecAlgebra M U.1
  let : Algebra ℂ C := overSpecAlgebra X V
  let : Algebra P C := a.toAlgebra
  let : IsScalarTower ℂ P C := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ C c = a (MvPolynomial.C (algebraMap ℂ R c))
    exact ((s2e_complex_section_pullback X M p U.1 V hVU).commutes c).symm.trans
      (DFunLike.congr_fun haC _).symm
  let : Algebra.Etale P C := RingHom.etale_algebraMap.mp ha
  let S := an_manifoldSpace (Fin r → ℂ) (Fin r → ℂ)
  let ev (x : D) := a3b4a_gysin_affine_point_homeomorph X.hom V hV (z x)
  have hev (x : D) (s : C) : ev x s = Point.evaluate V s (z x).val :=
    a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV (z x) s
  have hcont (s : C) : Continuous (fun x ↦ ev x s) :=
    (continuous_affineAlgebraHom_apply C s).comp
      ((a3b4a_gysin_affine_point_homeomorph X.hom V hV).continuous.comp hz)
  have hC (c : R) : S.IsHolFun (fun x : D ↦ ev x (a (MvPolynomial.C c))) := by
    have hc : a (MvPolynomial.C c) = (p.left.appLE U.1 V hVU).hom c :=
      DFunLike.congr_fun haC c
    have heq (x : D) : ev x (a (MvPolynomial.C c)) = Point.evaluate U.1 c σ := by
      rw [hev, hc]
      exact (Point.evaluate_res hVU (p.left.app U.1 c) (z x).val (z x).2).symm.trans
        ((Point.evaluate_map p U.1 c (z x).val).symm.trans
          (congrArg (Point.evaluate U.1 c) (hbase x)))
    simp only [heq]
    exact (an_manifold_isHolFun_iff _ hD).2 contMDiffOn_const
  have hX (i : Fin r) : S.IsHolFun (fun x : D ↦ ev x (a (MvPolynomial.X i))) := by
    simp only [hev, hXa, hread]
    exact (an_manifold_isHolFun_iff (fun x : Fin r → ℂ ↦ x i + offset i) hD).2
      (((ContinuousLinearMap.proj i : (Fin r → ℂ) →L[ℂ] ℂ).contMDiff.add
        contMDiff_const).contMDiffOn)
  have hpol (c : P) : S.IsHolFun (fun x : D ↦ ev x (a c)) := by
    induction c using MvPolynomial.induction_on with
    | C c => exact hC c
    | add c d hc hd =>
      simp only [map_add]
      exact (S.atlas.holSubring _).add_mem hc hd
    | mul_X c i hc =>
      simp only [map_mul]
      exact (S.atlas.holSubring _).mul_mem hc (hX i)
  simpa only [hev] using
    (AlgebraicGeometry.SingularCycles.etale_holomorphic_evaluation S hD ev hcont hpol s)

#print axioms holomorphic_sheet_evaluation

private theorem contMDiffOn_fibre_inverse
    {X Y : Over (Spec ↧ℂ)} {r d : ℕ}
    [SmoothOfRelativeDimension d Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (k : Y ⟶ X) [IsClosedImmersion k.left] {V : X.left.Opens} (hV : IsAffineOpen V)
    {D : Set (Fin r → ℂ)} (hD : IsOpen D) (g : (Fin r → ℂ) → ComplexPoint Y)
    (hg : ContinuousOn g D) (hgV : ∀ x ∈ D, Point.map k (g x) ∈ Point.overOpen V)
    (heval : ∀ s : Γ(X.left, V),
      (an_manifoldSpace (Fin r → ℂ) (Fin r → ℂ)).IsHolFun
        (fun x : D ↦ Point.evaluate V s (Point.map k (g x)))) :
    ContMDiffOn 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, Fin d → ℂ) ω g D := by
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
  letI : T2Space (ComplexPoint Y) := f4_t2Space Y
  letI : SecondCountableTopology (ComplexPoint Y) := f4_secondCountable Y
  let V' := k.left ⁻¹ᵁ V
  let Z := ComplexPoint.openScheme Y V'
  letI : IsAffine Z.left := hV.preimage k.left
  letI : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (V'.ι ≫ Y.hom))
  letI : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (V'.ι ≫ Y.hom))
  letI : IsSeparated Z.hom := inferInstanceAs (IsSeparated (V'.ι ≫ Y.hom))
  let j := ComplexPoint.openInclusion Y V'
  let e := ComplexPoint.openHomeomorph Y V'
  let g' (x : D) : ComplexPoint Z := e.symm ⟨g x, hgV x x.2⟩
  have hmap (x : D) : Point.map j (g' x) = g x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let S := an_manifoldSpace (Fin r → ℂ) (Fin r → ℂ)
  let SD := anrem_openSpace S hD
  have hhol : an_IsHom SD (f4_analytification Z) g' := by
    apply SmoothPullbackAtlas.affine_isHom_of_evaluate SD g'
      (e.continuous_symm.comp ((continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _))
    intro t
    obtain ⟨s, hs⟩ := k.left.app_surjective V hV (V'.topIso.hom t)
    have h := anrem_isHolFun_openSpace S hD (heval s)
    have hsub : (univ : Set D) ⊆ Subtype.val ⁻¹' D := fun x _ ↦ x.2
    convert anrem_isHolFun_restrict SD hsub h using 2 with x
    change Point.evaluate ⊤ t (g' x) = Point.evaluate V s (Point.map k (g x))
    rw [Point.evaluate_map, show k.left.app V s = V'.topIso.hom t from hs, ← hmap x,
      a3b4a_gysin_open_top_evaluation Y.hom V']
    rw [show V'.topIso.inv (V'.topIso.hom t) = t by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
      rfl]
  have hg' : an_IsHom SD (f4_analytification Y) (fun x : D ↦ g x) := by
    have h := anrem_isHom_comp SD _ _ hhol (f4_map_isHom j)
    rwa [show Point.map j ∘ g' = (fun x : D ↦ g x) from funext hmap] at h
  let SY := an_manifoldSpace (Fin d → ℂ) (ComplexPoint Y)
  have hFM : an_IsHom (f4_analytification Y) SY id :=
    AnalytificationAn3.f4ToManifold_isHom Y d _ _ _ _
  exact SmoothPullbackAtlas.contMDiffOn_of_open_isHom hD g
    (by simpa only [Function.id_comp] using anrem_isHom_comp SD _ SY hg' hFM)

private theorem derivative_equiv_of_inverse_germs
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : V → W} {g : W → V} {v : V}
    (hf : DifferentiableAt ℂ f v) (hg : DifferentiableAt ℂ g (f v))
    (hl : g ∘ f =ᶠ[𝓝 v] id) (hr : f ∘ g =ᶠ[𝓝 (f v)] id) (hv : g (f v) = v) :
    ∃ L : V ≃L[ℂ] W, HasFDerivAt f (L : V →L[ℂ] W) v := by
  have hfg := (hg.hasFDerivAt.comp v hf.hasFDerivAt).congr_of_eventuallyEq hl.symm
  have hf' : HasFDerivAt f (fderiv ℂ f v) (g (f v)) := hv.symm ▸ hf.hasFDerivAt
  have hgf := (hf'.comp (f v) hg.hasFDerivAt).congr_of_eventuallyEq hr.symm
  exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℂ f v) (fderiv ℂ g (f v))
    (DFunLike.congr_fun (hfg.unique (hasFDerivAt_id v)))
    (DFunLike.congr_fun (hgf.unique (hasFDerivAt_id (f v)))), hf.hasFDerivAt⟩

#print axioms contMDiffOn_fibre_inverse
#print axioms derivative_equiv_of_inverse_germs

/-- The identity-centered sheet gives a complex frame in which the fibre-exponential
coordinate has vertical derivative the identity at zero. -/
theorem exists_normalized_fibreExp_frame_of_etaleSheet_aux
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    {r : ℕ} (W : M.left.Opens) (V : A.total.left.Opens)
    (coord : Fin r → Γ(A.total.left, V))
    (hcoord : IsEtaleCoordinateChart (relTorus_totalProj M A) W V coord)
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) q)
      (B × (Fin r → ℂ)))
    (hsection : ∀ b, pointInPullback A q b 1 ∈ e.source)
    (he : ∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦ Point.evaluate V (coord i) y.1.2 -
        Point.evaluate V (coord i) (pointInPullback A q y.1.1 1).1.2)) :
    ∃ frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ),
      ∀ b, HasFDerivAt
        (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v)))).2)
        (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0 := by
  classical
  let L := Fin r → ℂ
  have hderiv (b : B) :
      ∃ D : (Fin (fibreDimension A (q b)) → ℂ) ≃L[ℂ] L,
        HasFDerivAt (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) v))).2)
          (D : (Fin (fibreDimension A (q b)) → ℂ) →L[ℂ] L) 0 := by
    let Y := (b1_complexFiber A (q b)).total
    let d := fibreDimension A (q b)
    letI : IsProjective Y.hom := hP b
    letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
    letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
      (complexSelfProductIntegral_of_isIntegral Y)
    let hd : SmoothOfRelativeDimension d Y.hom := inferInstance
    letI : SmoothOfRelativeDimension d Y.hom := hd
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth d Y.hom
    letI : T2Space (ComplexPoint Y) := f4_t2Space Y
    letI : SecondCountableTopology (ComplexPoint Y) := f4_secondCountable Y
    let p := relTorus_totalProj M A
    let k : Y ⟶ Over.mk (A.total.hom ≫ M.hom) :=
      SmoothPullbackAtlas.fibreInclusion p (q b)
    letI : IsClosedImmersion (q b).left :=
      isClosedImmersion_of_comp_eq_id M.hom (q b).left (Over.w (q b))
    letI : IsClosedImmersion k.left :=
      inferInstanceAs (IsClosedImmersion (pullback.fst A.total.hom (q b).left))
    let incl : ComplexPoint Y → AnalyticPullback p q := pointInPullback A q b
    have hk (x : ComplexPoint Y) : Point.map k x = (incl x).val.2 :=
      Over.OverMorphism.ext rfl
    obtain ⟨I, hI⟩ := relTorus_fibreHomeomorph M A (q b)
    have hinc : Continuous incl :=
      (continuous_const.prodMk ((continuous_subtype_val.comp I.continuous).congr hI)).subtype_mk _
    let slice : L → B × L := fun x ↦ (b, x)
    have hslice : Continuous slice := continuous_const.prodMk continuous_id
    let D := slice ⁻¹' e.target
    have hD : IsOpen D := e.open_target.preimage hslice
    have hcenter : e (incl 1) = (b, 0) := by
      rw [(he _ (hsection b)).2]
      exact Prod.ext rfl (funext fun i ↦ sub_self _)
    have hzero : (0 : L) ∈ D := by
      change slice 0 ∈ e.target
      rw [show slice 0 = e (incl 1) from hcenter.symm]
      exact e.map_source (hsection b)
    have hbase (x : D) : (e.symm (slice x)).val.1 = b := by
      have h := congrArg Prod.fst (he _ (e.map_target x.2)).2
      rw [e.right_inv x.2] at h
      exact h.symm
    let back₀ (x : D) : ComplexPoint Y :=
      I.symm ⟨(e.symm (slice x)).val.2,
        (e.symm (slice x)).property.trans (congrArg q (hbase x))⟩
    have hback₀ (x : D) : incl (back₀ x) = e.symm (slice x) := by
      apply Subtype.ext
      refine Prod.ext (hbase x).symm ?_
      exact (hI (back₀ x)).symm.trans (congrArg Subtype.val (I.apply_symm_apply _))
    let back (x : L) : ComplexPoint Y := if hx : x ∈ D then back₀ ⟨x, hx⟩ else 1
    have hback (x : L) (hx : x ∈ D) : incl (back x) = e.symm (slice x) := by
      simpa only [back, dif_pos hx] using hback₀ ⟨x, hx⟩
    have hback1 : back 0 = 1 := by
      apply I.injective
      apply Subtype.ext
      rw [hI, hI]
      have h := hback 0 hzero
      rw [show slice 0 = e (incl 1) from hcenter.symm, e.left_inv (hsection b)] at h
      exact congrArg (fun z : AnalyticPullback p q ↦ z.val.2) h
    have hbackc : ContinuousOn back D := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h := e.continuousOn_symm.comp_continuous (hslice.comp continuous_subtype_val)
        (fun x : D ↦ x.2)
      apply (I.continuous_symm.comp
        (((continuous_snd.comp continuous_subtype_val).comp h).subtype_mk _)).congr
      intro x
      change back₀ x = back x
      rw [show back x = back₀ x from dif_pos x.2]
    have hbackV (x : L) (hx : x ∈ D) : Point.map k (back x) ∈ Point.overOpen V := by
      rw [hk, hback x hx]
      exact (he _ (e.map_target hx)).1
    have hbacka : ContMDiffOn 𝓘(ℂ, L) 𝓘(ℂ, Fin d → ℂ) ω back D := by
      apply contMDiffOn_fibre_inverse k hcoord.1 hD back hbackc hbackV
      intro s
      let z (x : D) : Point.overOpen (X := Over.mk (A.total.hom ≫ M.hom)) V :=
        ⟨Point.map k (back x), hbackV x x.2⟩
      refine holomorphic_sheet_evaluation p hcoord (q b) hD z
        (((Point.continuous_map k).comp_continuousOn hbackc).domRestrict.subtype_mk _) ?_
        (fun i ↦ Point.evaluate V (coord i) (incl 1).val.2) ?_ s
      · intro x
        rw [show Point.map p (z x).val = Point.map p (incl (back x)).val.2 by rw [← hk]]
        exact (incl (back x)).property
      · intro x i
        change Point.evaluate V (coord i) (Point.map k (back x)) = _
        rw [hk, hback x x.2]
        have h := congrArg (fun w : B × L ↦ w.2 i) (he _ (e.map_target x.2)).2
        rw [e.right_inv x.2] at h
        change x.val i = Point.evaluate V (coord i) (e.symm (slice x)).val.2 -
          Point.evaluate V (coord i) (pointInPullback A q (e.symm (slice x)).val.1 1).val.2 at h
        rw [hbase x] at h
        exact (eq_add_of_sub_eq h.symm)
    obtain ⟨j, hj, hjeq, hja⟩ := spec_complexExponential_localBiholomorph Y d 0
    have hj1 : j 0 = (1 : ComplexPoint Y) := by
      have h : j 0 = (complexExponentialHom Y d 0).toMul := (hjeq hj).symm
      rw [map_zero] at h
      exact h
    let f (v : Fin d → ℂ) : L := (e (incl (j v))).2
    let g (x : L) : Fin d → ℂ := j.symm (back x)
    have hf0 : f 0 = 0 := by
      exact congrArg Prod.snd ((congrArg (fun y ↦ e (incl y)) hj1).trans hcenter)
    have hg0 : g 0 = 0 := by
      change j.symm (back 0) = 0
      rw [hback1, ← hj1, j.left_inv hj]
    have hjc : ContinuousAt j (0 : Fin d → ℂ) :=
      j.continuousOn.continuousAt (j.open_source.mem_nhds hj)
    have hsec : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), incl (j v) ∈ e.source := by
      apply (hinc.continuousAt.comp hjc).preimage_mem_nhds
      apply e.open_source.mem_nhds
      change incl (j 0) ∈ e.source
      rw [hj1]
      exact hsection b
    have hfD : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), f v ∈ D := by
      filter_upwards [hsec] with v hv
      have hfst : (e (incl (j v))).1 = b := congrArg Prod.fst (he _ hv).2
      change slice (f v) ∈ e.target
      rw [show slice (f v) = e (incl (j v)) from Prod.ext hfst.symm rfl]
      exact e.map_source hv
    have hbt : ∀ᶠ x in 𝓝 (0 : L), back x ∈ j.target :=
      (hbackc.continuousAt (hD.mem_nhds hzero)).preimage_mem_nhds
        (j.open_target.mem_nhds (by rw [hback1, ← hj1]; exact j.map_source hj))
    have hleft : g ∘ f =ᶠ[𝓝 (0 : Fin d → ℂ)] id := by
      filter_upwards [hsec, hfD, j.open_source.mem_nhds hj] with v hv hfv hjv
      have hfst : (e (incl (j v))).1 = b := congrArg Prod.fst (he _ hv).2
      have h := hback (f v) hfv
      rw [show slice (f v) = e (incl (j v)) from Prod.ext hfst.symm rfl, e.left_inv hv] at h
      have hjv' : back (f v) = j v := by
        apply I.injective
        apply Subtype.ext
        rw [hI, hI]
        exact congrArg (fun z : AnalyticPullback p q ↦ z.val.2) h
      change j.symm (back (f v)) = v
      rw [hjv', j.left_inv hjv]
    have hright : f ∘ g =ᶠ[𝓝 (0 : L)] id := by
      filter_upwards [hD.mem_nhds hzero, hbt] with x hx hxt
      change (e (incl (j (j.symm (back x))))).2 = x
      rw [j.right_inv hxt, hback x hx, e.right_inv hx]
    have hga : ContMDiffAt 𝓘(ℂ, L) 𝓘(ℂ, Fin d → ℂ) ω g 0 := by
      have ht : back 0 ∈ j.target := by rw [hback1, ← hj1]; exact j.map_source hj
      exact ((hja _ ht).contMDiffAt (j.open_target.mem_nhds ht)).comp _
        ((hbacka _ hzero).contMDiffAt (hD.mem_nhds hzero))
    have hfa : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, L) ω f 0 := by
      have hja' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω j j.source :=
        (spec_contMDiff_complexExponential Y d).contMDiffOn.congr (fun _ hv ↦ (hjeq hv).symm)
      let V' := k.left ⁻¹ᵁ V
      let S := an_manifoldSpace (Fin d → ℂ) (ComplexPoint Y)
      have hman : an_IsHom S (f4_analytification Y) id :=
        AnalytificationAn3.manifoldToF4_isHom Y d _ _ _ _
      have hman' := anrem_isHom_comp (anrem_openSpace S isOpen_univ) S _
        (anrem_isHom_openSpace_val S isOpen_univ) hman
      let h (u : Fin d → ℂ) (i : Fin r) :=
        Point.evaluate V' (k.left.app V (coord i)) (j u) -
          Point.evaluate V (coord i) (incl 1).val.2
      have hjV : j 0 ∈ Point.overOpen V' := by
        rw [hj1]
        exact (he _ (hsection b)).1
      have hh : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, L) ω h 0 := by
        apply contMDiffAt_pi_module_iff.mpr
        intro i
        have ha := SmoothPullbackAtlas.contMDiffOn_pullback_holFun (f4_analytification Y)
          isOpen_univ hman' (Point.isOpen_overOpen V') _
          (f4_isHolFun_evaluate Y V' (k.left.app V (coord i)))
        have hmem : j 0 ∈ univ ∩ id ⁻¹' Point.overOpen V' := ⟨mem_univ _, hjV⟩
        have hopen : IsOpen (univ ∩ id ⁻¹' Point.overOpen (X := Y) V') :=
          isOpen_univ.inter (Point.isOpen_overOpen V')
        exact (((ha _ hmem).contMDiffAt (hopen.mem_nhds hmem)).comp _
          ((hja' _ hj).contMDiffAt (j.open_source.mem_nhds hj))).sub contMDiffAt_const
      apply hh.congr_of_eventuallyEq
      filter_upwards [hsec] with v hv
      funext i
      change (e (incl (j v))).2 i = h v i
      rw [(he _ hv).2]
      change Point.evaluate V (coord i) (incl (j v)).val.2 -
          Point.evaluate V (coord i) (incl 1).val.2 =
        Point.evaluate V' (k.left.app V (coord i)) (j v) -
          Point.evaluate V (coord i) (incl 1).val.2
      exact congrArg (fun x ↦ x - Point.evaluate V (coord i) (incl 1).val.2)
        ((congrArg (Point.evaluate V (coord i)) (hk (j v)).symm).trans
          (Point.evaluate_map k V (coord i) (j v)))
    have hg' : DifferentiableAt ℂ g (f 0) := by
      rw [hf0]
      exact hga.contDiffAt.differentiableAt (by simp)
    obtain ⟨T, hT⟩ := derivative_equiv_of_inverse_germs
      (hfa.contDiffAt.differentiableAt (by simp)) hg' hleft (hf0.symm ▸ hright)
      (hf0.symm ▸ hg0)
    refine ⟨T, hT.congr_of_eventuallyEq ?_⟩
    filter_upwards [j.open_source.mem_nhds hj] with v hv
    exact congrArg (fun y ↦ (e (incl y)).2) (hjeq hv)
  choose D hD using hderiv
  refine ⟨fun b ↦ (D b).symm.toLinearEquiv, fun b ↦ ?_⟩
  have h0 : (D b).symm (0 : L) = 0 := map_zero _
  have h' := (h0.symm ▸ hD b :
    HasFDerivAt (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) v))).2)
      (D b : (Fin (fibreDimension A (q b)) → ℂ) →L[ℂ] L) ((D b).symm 0)).comp
    (0 : L) ((D b).symm.toContinuousLinearMap.hasFDerivAt (x := (0 : L)))
  rwa [show (D b).toContinuousLinearMap.comp (D b).symm.toContinuousLinearMap =
    ContinuousLinearMap.id ℂ L from ContinuousLinearMap.ext (D b).apply_symm_apply] at h'

private theorem analyticOnNhd_verticalField
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {law : P × (E × E) → E} {a₀ : P} {S : ℝ} (hS : 0 < S)
    (hLaw : AnalyticOnNhd ℂ law (ball a₀ S ×ˢ (ball 0 S ×ˢ ball 0 S))) :
    AnalyticOnNhd ℂ (fun p : P × E ↦ verticalField law p.1 p.2)
      (ball a₀ S ×ˢ ball 0 S) := by
  let L : E →L[ℂ] P × (E × E) :=
    (0 : E →L[ℂ] P).prod (ContinuousLinearMap.inr ℂ E E)
  let atZero (p : P × E) : P × (E × E) := (p.1, (p.2, 0))
  have hField (p : P × E) (hp : p ∈ ball a₀ S ×ˢ ball 0 S) :
      verticalField law p.1 p.2 = (fderiv ℂ law (atZero p)).comp L := by
    have hInsert : HasFDerivAt (fun y : E ↦ (p.1, (p.2, y))) L 0 :=
      (hasFDerivAt_const p.1 (0 : E)).prodMk
        ((hasFDerivAt_const p.2 (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    exact ((hLaw _ ⟨hp.1, hp.2, mem_ball_self hS⟩).differentiableAt.hasFDerivAt.comp
      (0 : E) hInsert).fderiv
  intro p hp
  have hAtZero : AnalyticAt ℂ atZero p :=
    analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_const (v := (0 : E))))
  have hDerivative : AnalyticAt ℂ (fun q ↦ fderiv ℂ law (atZero q)) p :=
    (hLaw _ ⟨hp.1, hp.2, mem_ball_self hS⟩).fderiv.comp hAtZero
  let precompose := (ContinuousLinearMap.compL ℂ E (P × (E × E)) E).flip L
  refine ((precompose.analyticAt _).comp hDerivative).congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp] with q hq
  exact (hField q hq).symm

#print axioms analyticOnNhd_verticalField

/-- An ambient analytic multiplication gives an analytic time-one map by integrating
its vertical field through zero for every sufficiently small parameter and velocity. -/
theorem exists_analytic_timeOne_of_verticalField_aux
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (law : P × (E × E) → E) (a₀ : P) (S : ℝ) (hS : 0 < S)
    (hLaw : AnalyticOnNhd ℂ law (ball a₀ S ×ˢ (ball 0 S ×ˢ ball 0 S))) :
    ∃ (δ T : ℝ), 0 < δ ∧ δ ≤ S ∧ 1 < T ∧
      ∃ F : (P × E) × ℂ → E, IsTimeOneFlow law a₀ S δ T F := by
  let D (p : P × E) := verticalField law p.1 p.2
  have hD : AnalyticOnNhd ℂ D (ball a₀ S ×ˢ ball 0 S) :=
    analyticOnNhd_verticalField hS hLaw
  let N : ℝ := ‖D (a₀, 0)‖ + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hD₀ := (hD (a₀, 0) ⟨mem_ball_self hS, mem_ball_self hS⟩).continuousAt.norm
  obtain ⟨ρ, hρ, hBound⟩ := Metric.eventually_nhds_iff.mp
    (hD₀.eventually (gt_mem_nhds (show ‖D (a₀, 0)‖ < N from lt_add_one _)))
  let R := min ρ S
  have hR : 0 < R := lt_min hρ hS
  have hRS : R ≤ S := min_le_right _ _
  let δ := min R (R / (16 * N))
  have hδ : 0 < δ := lt_min hR (div_pos hR (by positivity))
  have hδR : δ ≤ R := min_le_left _ _
  let U : Set (P × E) := ball a₀ δ ×ˢ ball 0 δ
  let field (q : (P × E) × (ℂ × E)) := D (q.1.1, q.2.2) q.1.2
  have hfield : AnalyticOnNhd ℂ field (U ×ˢ (ball 0 2 ×ˢ ball 0 R)) := by
    intro q hq
    have hDq := hD (q.1.1, q.2.2)
      ⟨ball_subset_ball (hδR.trans hRS) hq.1.1, ball_subset_ball hRS hq.2.2⟩
    have hπ : AnalyticAt ℂ (fun q : (P × E) × (ℂ × E) ↦ (q.1.1, q.2.2)) q :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
    have hv : AnalyticAt ℂ (fun q : (P × E) × (ℂ × E) ↦ q.1.2) q :=
      analyticAt_snd.comp analyticAt_fst
    have heval : AnalyticAt ℂ (fun p : E × (E →L[ℂ] E) ↦ p.2 p.1)
        (q.1.2, D (q.1.1, q.2.2)) :=
      (ContinuousLinearMap.apply ℂ E : E →L[ℂ] (E →L[ℂ] E) →L[ℂ] E).analyticAt_bilinear _
    have hDπ : AnalyticAt ℂ (fun p : (P × E) × (ℂ × E) ↦ D (p.1.1, p.2.2)) q :=
      hDq.comp (f := fun p : (P × E) × (ℂ × E) ↦ (p.1.1, p.2.2)) hπ
    exact heval.comp (f := fun p : (P × E) × (ℂ × E) ↦ (p.1.2, D (p.1.1, p.2.2)))
      (hv.prod hDπ)
  have hfieldBound (q) (hq : q ∈ U ×ˢ (ball (0 : ℂ) 2 ×ˢ ball 0 R)) :
      ‖field q‖ ≤ R / 16 := by
    have hmem : (q.1.1, q.2.2) ∈ ball (a₀, 0) R := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball hδR hq.1.1, hq.2.2⟩
    have hb : ‖D (q.1.1, q.2.2)‖ ≤ N :=
      (hBound (ball_subset_ball (min_le_left ρ S) hmem)).le
    have hv : ‖q.1.2‖ ≤ R / (16 * N) :=
      ((mem_ball_zero_iff.mp hq.1.2).le).trans (min_le_right _ _)
    calc
      ‖field q‖ ≤ ‖D (q.1.1, q.2.2)‖ * ‖q.1.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * (R / (16 * N)) := mul_le_mul hb hv (norm_nonneg _) hN.le
      _ = R / 16 := by field_simp
  obtain ⟨G, hG, hsol⟩ := b65_local_parameter_solution (c := (0 : ℂ)) (y := (0 : E))
    (r := 2) (M := R / 16) (K := 1 / 2) (isOpen_ball.prod isOpen_ball) (by norm_num) hR
    (by positivity) (by linarith) (by norm_num) (by norm_num)
    (by field_simp; linarith) hfield hfieldBound
  have hR₀ : (0 : E) ∈ ball 0 (R / 2) := mem_ball_self (by positivity)
  let F (q : (P × E) × ℂ) := G (q.1, (q.2, 0))
  have hF : AnalyticOnNhd ℂ F (U ×ˢ ball 0 2) := by
    intro q hq
    exact (hG (q.1, (q.2, 0)) ⟨hq.1, hq.2, hR₀⟩).comp
      (f := fun p : (P × E) × ℂ ↦ (p.1, (p.2, (0 : E))))
      (analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_const (v := (0 : E)))))
  have hOne : (1 : ℂ) ∈ ball 0 2 := by norm_num [mem_ball_zero_iff]
  refine ⟨δ, 2, hδ, hδR.trans hRS, by norm_num, F, hF, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (hF (p, 1) ⟨hp, hOne⟩).comp (f := fun q : P × E ↦ (q, (1 : ℂ)))
      (analyticAt_id.prod (analyticAt_const (v := (1 : ℂ))))
  · intro p hp
    exact (hsol p hp 0 hR₀).1
  · intro p hp t ht
    exact ball_subset_ball hRS ((hsol p hp 0 hR₀).2.1 ht)
  · intro p hp t ht
    exact (hsol p hp 0 hR₀).2.2 t ht

private theorem flow_comparison_near_zero
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {law : P × (E × E) → E} {a₀ a : P} {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    (hLaw : AnalyticOnNhd ℂ law (ball a₀ S ×ˢ (ball 0 S ×ˢ ball 0 S)))
    (ha : a ∈ ball a₀ S) {v : E} {f g : ℂ → E} {R : ℂ → E → Prop}
    (hf₀ : f 0 = 0) (hf : HasDerivAt f v 0) (hg₀ : g 0 = 0)
    (hg : MapsTo g (ball 0 T) (ball 0 S))
    (hg' : ∀ t ∈ ball (0 : ℂ) T, HasDerivAt g (verticalField law a (g t) v) t)
    (hnear : ∀ᶠ t in 𝓝 (0 : ℂ), R t (f t) ∧ f t ∈ ball 0 S)
    (hread : ∀ {t x}, R t x → f t = x)
    (hadd : ∀ {s t x y}, R s x → R t y → x ∈ ball 0 S → y ∈ ball 0 S →
      R (s + t) (law (a, (x, y)))) :
    ∀ᶠ t in 𝓝 (0 : ℂ), R t (g t) := by
  have hfd : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt f (verticalField law a (f t) v) t := by
    filter_upwards [hnear] with t ht
    let right (y : E) := law (a, (f t, y))
    have hright : DifferentiableAt ℂ right 0 := by
      have hπ : AnalyticAt ℂ (fun y : E ↦ (a, (f t, y))) 0 :=
        analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
      exact ((hLaw _ ⟨ha, ht.2, mem_ball_self hS⟩).comp hπ).differentiableAt
    have hr : HasFDerivAt right (fderiv ℂ right 0) (f 0) := by
      rw [hf₀]
      exact hright.hasFDerivAt
    have hshift : HasDerivAt (fun u ↦ f (u + t)) (verticalField law a (f t) v) 0 := by
      refine (hr.comp_hasDerivAt (0 : ℂ) hf).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with u hu
      change f (u + t) = law (a, (f t, f u))
      simpa only [add_comm u t] using hread (hadd ht.1 hu.1 ht.2 hu.2)
    have htranslated : HasDerivAt (fun u ↦ f (u + t)) (verticalField law a (f t) v) (t - t) := by
      simpa only [sub_self] using hshift
    simpa only [sub_add_cancel] using htranslated.comp_sub_const t t
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (hfd.and (ball_mem_nhds (0 : ℂ) hT)))
  let field (p : ℂ × E) := verticalField law a p.2 v
  have hfield : AnalyticOnNhd ℂ field (ball 0 ρ ×ˢ ball 0 S) := by
    intro p hp
    let insert (w : ℂ × E) : P × E := (a, w.2)
    have hπ : AnalyticAt ℂ insert p := analyticAt_const.prod analyticAt_snd
    have hD₀ : AnalyticAt ℂ (fun q : P × E ↦ verticalField law q.1 q.2) (insert p) :=
      analyticOnNhd_verticalField hS hLaw (insert p) ⟨ha, hp.2⟩
    have hD := hD₀.comp (f := insert) hπ
    exact ((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp hD
  have heq := b65_holomorphic_ode_unique E field 0 0 ρ S hρ hS hfield f g hf₀ hg₀
    (fun _ ht ↦ (hsmall ht).1.2) (fun _ ht ↦ hg (hsmall ht).2.2)
    (fun _ ht ↦ (hsmall ht).2.1) (fun _ ht ↦ hg' _ (hsmall ht).2.2)
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with t ht
  rw [← heq ht]
  exact (hsmall ht).1.1

private theorem flow_comparison_on_disc
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {law : P × (E × E) → E} {a₀ a : P} {S T : ℝ} (hT : 0 < T)
    (hLaw : AnalyticOnNhd ℂ law (ball a₀ S ×ˢ (ball 0 S ×ˢ ball 0 S)))
    (ha : a ∈ ball a₀ S) {g : ℂ → E} {R : ℂ → E → Prop}
    (hg : AnalyticOnNhd ℂ g (ball 0 T)) (hstay : MapsTo g (ball 0 T) (ball 0 S))
    (hnear : ∀ᶠ t in 𝓝 (0 : ℂ), R t (g t))
    (hunique : ∀ {t x y}, R t x → R t y → x = y)
    (hadd : ∀ {s t x y}, R s x → R t y → x ∈ ball 0 S → y ∈ ball 0 S →
      R (s + t) (law (a, (x, y)))) :
    ∀ t ∈ ball (0 : ℂ) T, R t (g t) := by
  let half (t : ℂ) := (1 / 2 : ℂ) * t
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_one]
    norm_num
  have hhalf (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) : half t ∈ ball 0 T := by
    rw [mem_ball_zero_iff, show ‖half t‖ = ‖(1 / 2 : ℂ)‖ * ‖t‖ from norm_mul _ _, hnorm]
    linarith [mem_ball_zero_iff.mp ht, norm_nonneg t]
  have htwice (t : ℂ) : half t + half t = t := by
    dsimp [half]
    ring
  have hanalytic (t : ℂ) : AnalyticAt ℂ half t := analyticAt_const.mul analyticAt_id
  have htend : Tendsto half (𝓝 0) (𝓝 0) := by
    simpa only [half, mul_zero] using (hanalytic 0).continuousAt.tendsto
  have hlam : AnalyticOnNhd ℂ (fun t ↦ law (a, (g (half t), g (half t)))) (ball 0 T) := by
    intro t ht
    have hm := hstay (hhalf t ht)
    have hπ := (hg _ (hhalf t ht)).comp (hanalytic t)
    exact (hLaw _ ⟨ha, hm, hm⟩).comp (analyticAt_const.prod (hπ.prod hπ))
  have hrec : EqOn g (fun t ↦ law (a, (g (half t), g (half t)))) (ball 0 T) := by
    apply hg.eqOn_of_preconnected_of_eventuallyEq hlam isPreconnected_ball (mem_ball_self hT)
    filter_upwards [hnear, htend.eventually hnear, ball_mem_nhds (0 : ℂ) hT] with t ht hh hsmall
    have hm := hstay (hhalf t hsmall)
    have hd := hadd hh hh hm hm
    rw [htwice] at hd
    exact hunique ht hd
  have hstep (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) (hh : R (half t) (g (half t))) : R t (g t) := by
    have hm := hstay (hhalf t ht)
    have hd := hadd hh hh hm hm
    have he : g t = law (a, (g (half t), g (half t))) := hrec ht
    rw [htwice, ← he] at hd
    exact hd
  let Q (t : ℂ) := R t (g t)
  have hs (n : ℕ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) : Q ((1 / 2 : ℂ) ^ n * t) → Q t := by
    induction n generalizing t with
    | zero => simpa only [pow_zero, one_mul] using (fun h : Q t ↦ h)
    | succ n ih =>
        intro h
        apply hstep t ht
        apply ih (half t) (hhalf t ht)
        simpa only [half, pow_succ, mul_assoc] using h
  intro t ht
  have htend₀ : Tendsto (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * t) atTop (𝓝 0) := by
    have hlt : ‖(1 / 2 : ℂ)‖ < 1 := by rw [hnorm]; norm_num
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const t
  obtain ⟨n, hn⟩ := (htend₀.eventually hnear).exists
  exact hs n t ht hn

#print axioms flow_comparison_near_zero
#print axioms flow_comparison_on_disc

/-- On a smaller pullback window, the normalized literal fibre exponential lies inside
the centered sheet and has the ambient time-one coordinate. The multiplication identity
is only used at coefficient values of actual fibres. -/
theorem fibreExp_eq_timeOne_on_pullback_window_aux
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) {r m : ℕ}
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) q)
      (B × (Fin r → ℂ)))
    (frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (hzero : ∀ b, pointInPullback A q b 1 ∈ e.source ∧ e (pointInPullback A q b 1) = (b, 0))
    (hnormal : ∀ b, HasFDerivAt
      (fun v ↦ (e (pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v)))).2)
      (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0)
    (c : B → (Fin m → ℂ)) (hc : Continuous c) (b₀ : B)
    (law : (Fin m → ℂ) × ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin r → ℂ))
    (S δ T : ℝ) (hδ : 0 < δ) (hδS : δ ≤ S) (hT : 1 < T)
    (hLaw : AnalyticOnNhd ℂ law (ball (c b₀) S ×ˢ (ball 0 S ×ˢ ball 0 S)))
    (hmul : ∀ b, c b ∈ ball (c b₀) S → ∀ x ∈ ball (0 : Fin r → ℂ) S,
      ∀ y ∈ ball (0 : Fin r → ℂ) S, ∃ X Y : ComplexPoint (b1_complexFiber A (q b)).total,
        pointInPullback A q b X ∈ e.source ∧ e (pointInPullback A q b X) = (b, x) ∧
        pointInPullback A q b Y ∈ e.source ∧ e (pointInPullback A q b Y) = (b, y) ∧
        pointInPullback A q b (X * Y) ∈ e.source ∧
        e (pointInPullback A q b (X * Y)) = (b, law (c b, (x, y))))
    (F : ((Fin m → ℂ) × (Fin r → ℂ)) × ℂ → (Fin r → ℂ))
    (hF : IsTimeOneFlow law (c b₀) S δ T F) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
      MapsTo c U (ball (c b₀) δ) ∧ ∀ b : U, ∀ v ∈ ball (0 : Fin r → ℂ) ε,
        let z := pointInPullback A q b (fibreExp A (q b) (hP b) (frame b v))
        z ∈ e.source ∧ e z = ((b : B), F ((c b, v), 1)) := by
  let E := Fin r → ℂ
  let U : Opens B := ⟨c ⁻¹' ball (c b₀) δ, isOpen_ball.preimage hc⟩
  have hU₀ : b₀ ∈ U := mem_ball_self hδ
  have hS : 0 < S := hδ.trans_le hδS
  have hT₀ : 0 < T := zero_lt_one.trans hT
  refine ⟨U, hU₀, δ, hδ, le_rfl, fun _ hb ↦ hb, ?_⟩
  intro b v hv
  have ha : c b ∈ ball (c b₀) S := ball_subset_ball hδS b.property
  have hp : (c b, v) ∈ ball (c b₀) δ ×ˢ ball (0 : E) δ := ⟨b.property, hv⟩
  let Y := (b1_complexFiber A (q b)).total
  let d := fibreDimension A (q b)
  letI : IsProjective Y.hom := hP b
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
    (complexSelfProductIntegral_of_isIntegral Y)
  let X (t : ℂ) : ComplexPoint Y := fibreExp A (q b) (hP b) (frame b (t • v))
  let z (t : ℂ) := pointInPullback A q b (X t)
  let f (t : ℂ) := (e (z t)).2
  let g (t : ℂ) := F ((c b, v), t)
  let R (t : ℂ) (x : E) : Prop := z t ∈ e.source ∧ e (z t) = ((b : B), x)
  have hX₀ : X 0 = 1 := by
    dsimp only [X]
    rw [zero_smul, map_zero]
    change (complexExponentialHom Y d 0).toMul = 1
    rw [map_zero, toMul_zero]
  have hXadd (s t : ℂ) : X (s + t) = X s * X t := by
    change (complexExponentialHom Y d (frame b ((s + t) • v))).toMul =
      (complexExponentialHom Y d (frame b (s • v))).toMul *
        (complexExponentialHom Y d (frame b (t • v))).toMul
    rw [add_smul, map_add, map_add, toMul_add]
  have hR₀ : R 0 0 := by
    simpa only [R, z, hX₀] using hzero (b : B)
  have hread {t x} (ht : R t x) : f t = x := congrArg Prod.snd ht.2
  obtain ⟨I, hI⟩ := relTorus_fibreHomeomorph M A (q b)
  have hinj : Function.Injective (pointInPullback A q b) := by
    intro u w h
    apply I.injective
    apply Subtype.ext
    rw [hI u, hI w]
    exact congrArg (fun p ↦ p.val.2) h
  have hadd {s t x y} (hs : R s x) (ht : R t y) (hx : x ∈ ball (0 : E) S)
      (hy : y ∈ ball (0 : E) S) : R (s + t) (law (c b, (x, y))) := by
    obtain ⟨X₁, X₂, h₁, he₁, h₂, he₂, hprod, heprod⟩ := hmul b ha x hx y hy
    have h₁' : pointInPullback A q b X₁ = z s := e.injOn h₁ hs.1 (he₁.trans hs.2.symm)
    have h₂' : pointInPullback A q b X₂ = z t := e.injOn h₂ ht.1 (he₂.trans ht.2.symm)
    have h₁'' : X₁ = X s := hinj h₁'
    have h₂'' : X₂ = X t := hinj h₂'
    simpa only [R, z, hXadd, h₁'', h₂''] using And.intro hprod heprod
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), R t (f t) ∧ f t ∈ ball 0 S := by
    have hinc : Continuous (pointInPullback A q b) :=
      (continuous_const.prodMk ((continuous_subtype_val.comp I.continuous).congr hI)).subtype_mk _
    have hExp : Continuous (fibreExp A (q b) (hP b)) :=
      continuous_toMul.comp (continuous_complexExponential Y d)
    have hframe : Continuous (frame b) := (frame b).toLinearMap.toContinuousLinearMap.continuous
    have hz : Continuous z := hinc.comp (hExp.comp (hframe.comp (continuous_id.smul continuous_const)))
    have hsource : ∀ᶠ t in 𝓝 (0 : ℂ), z t ∈ e.source :=
      hz.continuousAt.tendsto.eventually (e.open_source.mem_nhds hR₀.1)
    have hwin : ∀ᶠ t in 𝓝 (0 : ℂ), e (z t) ∈ (U : Set B) ×ˢ ball (0 : E) S := by
      have hm : e (z 0) ∈ (U : Set B) ×ˢ ball (0 : E) S := by
        rw [hR₀.2]
        exact ⟨b.property, mem_ball_self hS⟩
      exact ((e.continuousAt hR₀.1).comp hz.continuousAt).tendsto.eventually
        ((U.isOpen.prod isOpen_ball).mem_nhds hm)
    filter_upwards [hsource, hwin] with t ht hw
    -- A realized chart coordinate identifies its base by injectivity on the sheet.
    obtain ⟨W, _, hW, heW, _⟩ := hmul (e (z t)).1 (ball_subset_ball hδS hw.1)
      (f t) hw.2 0 (mem_ball_self hS)
    have hsame : pointInPullback A q (e (z t)).1 W = z t := e.injOn hW ht heW
    have hb : (e (z t)).1 = (b : B) := congrArg (fun p ↦ p.val.1) hsame
    exact ⟨⟨ht, Prod.ext hb rfl⟩, hw.2⟩
  have hf : HasDerivAt f v 0 := by
    have hlin : HasDerivAt (fun t : ℂ ↦ t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (x := (0 : ℂ))).smul_const v
    have hn : HasFDerivAt (fun w : E ↦ (e (pointInPullback A q b
          (fibreExp A (q b) (hP b) (frame b w)))).2)
        (ContinuousLinearMap.id ℂ E) ((0 : ℂ) • v) := by
      simpa only [zero_smul] using hnormal (b : B)
    exact hn.comp_hasDerivAt (0 : ℂ) hlin
  have hg : AnalyticOnNhd ℂ g (ball 0 T) := by
    intro t ht
    exact (hF.analytic _ ⟨hp, ht⟩).comp (analyticAt_const.prod analyticAt_id)
  have hcmp := flow_comparison_near_zero hS hT₀ hLaw ha (hread hR₀) hf
    (hF.initial _ hp) (hF.stays _ hp) (hF.equation _ hp) hnear @hread @hadd
  have hall := flow_comparison_on_disc hT₀ hLaw ha hg (hF.stays _ hp) hcmp
    (fun hx hy ↦ (hread hx).symm.trans (hread hy)) @hadd
  have hone : (1 : ℂ) ∈ ball 0 T := by simpa only [mem_ball_zero_iff, norm_one] using hT
  simpa only [R, z, X, one_smul, g] using hall 1 hone

#print axioms exists_normalized_fibreExp_frame_of_etaleSheet_aux
#print axioms exists_analytic_timeOne_of_verticalField_aux
#print axioms fibreExp_eq_timeOne_on_pullback_window_aux

end HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne
