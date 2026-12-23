module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleChartsDefs
public import HodgeLean.Foundations.Program.SchoenCycleC11StandardHelpers
public import HodgeLean.Foundations.Program.SchoenCycleComplexSectionPullback
public import HodgeLean.Adapters.NormalConeB4aGysinAffineEvaluationCompat

/-! # Topological sheets in relative étale coordinates

An affine étale factorization gives a local chart in which the map is the
first projection. Pulling back this chart only needs continuity of the base map.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Topology
open HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

private def polynomialPointHomeomorph (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) :
    (MvPolynomial (Fin r) A →ₐ[ℂ] ℂ) ≃ₜ (A →ₐ[ℂ] ℂ) × (Fin r → ℂ) where
  toFun f := (f.comp (IsScalarTower.toAlgHom ℂ A (MvPolynomial (Fin r) A)),
    fun i ↦ f (MvPolynomial.X i))
  invFun z :=
    { toRingHom := MvPolynomial.eval₂Hom z.1.toRingHom z.2
      commutes' c := by
        change MvPolynomial.eval₂Hom z.1.toRingHom z.2
          (MvPolynomial.C (algebraMap ℂ A c)) = c
        rw [MvPolynomial.eval₂Hom_C]
        exact z.1.commutes c }
  left_inv f := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro a
      exact MvPolynomial.eval₂Hom_C _ _ _
    · intro i
      exact MvPolynomial.eval₂Hom_X' _ _ _
  right_inv z := by
    apply Prod.ext
    · apply AlgHom.ext
      intro a
      exact MvPolynomial.eval₂Hom_C _ _ _
    · funext i
      exact MvPolynomial.eval₂Hom_X' _ _ _
  continuous_toFun := by
    apply Continuous.prodMk
    · rw [continuous_induced_rng]
      exact continuous_pi fun a ↦ continuous_affineAlgebraHom_apply _ (MvPolynomial.C a)
    · exact continuous_pi fun i ↦ continuous_affineAlgebraHom_apply _ (MvPolynomial.X i)
  continuous_invFun := by
    rw [continuous_induced_rng]
    apply continuous_pi
    intro a
    change Continuous (fun z : (A →ₐ[ℂ] ℂ) × (Fin r → ℂ) ↦
      MvPolynomial.eval₂Hom z.1.toRingHom z.2 a)
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval₂Hom_C]
      exact (continuous_affineAlgebraHom_apply A c).comp continuous_fst
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X']
      exact ha.mul ((continuous_apply i).comp continuous_snd)

private theorem relative_chart {X M : Over (Spec ↧ℂ)} (p : X ⟶ M)
    (U : M.left.Opens) (hU : IsAffineOpen U) (V : X.left.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ p.left ⁻¹ᵁ U) {r : ℕ}
    (a : MvPolynomial (Fin r) Γ(M.left, U) →+* Γ(X.left, V))
    (ha : a.Etale) (haC : a.comp MvPolynomial.C = (p.left.appLE U V hVU).hom)
    (x : ComplexPoint X) (hx : x ∈ Point.overOpen V) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint X) (ComplexPoint M × (Fin r → ℂ)),
      x ∈ e.source ∧ e.source ⊆ Point.overOpen V ∧
      ∀ y ∈ e.source, (e y).1 = Point.map p y ∧
        ∀ i, (e y).2 i = Point.evaluate V (a (MvPolynomial.X i)) y := by
  let A := Γ(M.left, U)
  let D := Γ(X.left, V)
  let P := MvPolynomial (Fin r) A
  let : Algebra ℂ A := overSpecAlgebra M U
  let : Algebra ℂ D := overSpecAlgebra X V
  let : Algebra P D := a.toAlgebra
  let : IsScalarTower ℂ P D := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ D c = a (MvPolynomial.C (algebraMap ℂ A c))
    exact ((s2e_complex_section_pullback X M p U V hVU).commutes c).symm.trans
      (DFunLike.congr_fun haC _).symm
  let : Algebra.Etale P D := RingHom.etale_algebraMap.mp ha
  let ex := a3b4a_gysin_affine_point_homeomorph X.hom V hV
  let em := a3b4a_gysin_affine_point_homeomorph M.hom U hU
  let g : (D →ₐ[ℂ] ℂ) → (P →ₐ[ℂ] ℂ) :=
    fun φ ↦ φ.comp (IsScalarTower.toAlgHom ℂ P D)
  let h := (polynomialPointHomeomorph A r).trans (em.symm.prodCongr (Homeomorph.refl _))
  let j : (Point.overOpen (X := M) U × (Fin r → ℂ)) → ComplexPoint M × (Fin r → ℂ) :=
    fun y ↦ (y.1.val, y.2)
  have hj : IsOpenEmbedding j :=
    (Point.isOpen_overOpen (X := M) U).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let xV : Point.overOpen (X := X) V := ⟨x, hx⟩
  obtain ⟨d, hxd, hd⟩ := (hj.isLocalHomeomorph.comp
    (h.isLocalHomeomorph.comp ((s2e_c11_etaleAlgebra_local_inverse (A := P)
      (B := D)).comp ex.isLocalHomeomorph))) xV
  let : Nonempty (ComplexPoint M × (Fin r → ℂ)) := ⟨(Point.map p x, 0)⟩
  let hv := (Point.isOpen_overOpen (X := X) V).isOpenEmbedding_subtypeVal
  let e := d.lift_openEmbedding hv
  refine ⟨e, ⟨xV, hxd, rfl⟩, ?_, ?_⟩
  · rintro y ⟨yV, _, rfl⟩
    exact yV.2
  · rintro y ⟨yV, _, rfl⟩
    have hval : e yV.val = d yV := OpenPartialHomeomorph.lift_openEmbedding_apply d hv
    rw [hval, ← congrFun hd yV]
    have hyU : Point.map p yV.val ∈ Point.overOpen U := hVU yV.2
    let yU : Point.overOpen (X := M) U := ⟨Point.map p yV.val, hyU⟩
    have hmatch : (polynomialPointHomeomorph A r (g (ex yV))).1 = em yU := by
      apply AlgHom.ext
      intro s
      change ex yV (a (MvPolynomial.C s)) = em yU s
      have hc : a (MvPolynomial.C s) = (p.left.appLE U V hVU).hom s :=
        DFunLike.congr_fun haC s
      rw [hc]
      calc
        ex yV ((p.left.appLE U V hVU).hom s) =
            Point.evaluate V ((p.left.appLE U V hVU).hom s) yV.val :=
          a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV yV _
        _ = Point.evaluate U s yU.val :=
          (Point.evaluate_res hVU (p.left.app U s) yV.val yV.2).symm.trans
            (Point.evaluate_map p U s yV.val).symm
        _ = em yU s := (a3b4a_gysin_affine_point_homeomorph_apply M.hom U hU yU s).symm
    constructor
    · change (em.symm (polynomialPointHomeomorph A r (g (ex yV))).1).val = _
      rw [hmatch]
      exact congrArg (fun y : Point.overOpen (X := M) U ↦ y.val) (em.symm_apply_apply yU)
    · intro i
      change ex yV (a (MvPolynomial.X i)) = _
      exact a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV yV _

private theorem pullback_chart {Y A B F : Type} [TopologicalSpace Y] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace F] {p : Y → A} {q : B → A} (hq : Continuous q)
    (e : OpenPartialHomeomorph Y (A × F)) (he : ∀ y ∈ e.source, (e y).1 = p y)
    (x : {x : B × Y // p x.2 = q x.1}) (hx : x.val.2 ∈ e.source) :
    ∃ d : OpenPartialHomeomorph {x : B × Y // p x.2 = q x.1} (B × F),
      x ∈ d.source ∧ ∀ y ∈ d.source, y.val.2 ∈ e.source ∧
        d y = (y.val.1, (e y.val.2).2) := by
  classical
  let f : B × F → A × F := fun z ↦ (q z.1, z.2)
  have hf : Continuous f := (hq.comp continuous_fst).prodMk continuous_snd
  have hback (z : B × F) (hz : f z ∈ e.target) :
      p (e.symm (f z)) = q z.1 := by
    rw [← he _ (e.map_target hz), e.right_inv hz]
  let P := {x : B × Y // p x.2 = q x.1}
  let forward (y : P) : B × F := (y.val.1, (e y.val.2).2)
  have hforward (y : P) (hy : y.val.2 ∈ e.source) : f (forward y) = e y.val.2 :=
    Prod.ext (y.property.symm.trans (he _ hy).symm) rfl
  have hmaps (y : P) (hy : y.val.2 ∈ e.source) : f (forward y) ∈ e.target :=
    (hforward y hy).symm ▸ e.map_source hy
  let back (z : B × F) : P :=
    if hz : f z ∈ e.target then ⟨(z.1, e.symm (f z)), hback z hz⟩ else x
  have hback_val (z : B × F) (hz : f z ∈ e.target) :
      (back z).val = (z.1, e.symm (f z)) := by
    unfold back
    rw [dite_eq_left hz]
  let d : OpenPartialHomeomorph P (B × F) :=
    { toFun := forward
      invFun := back
      source := (fun y : P ↦ y.val.2) ⁻¹' e.source
      target := f ⁻¹' e.target
      map_source' := hmaps
      map_target' := by
        intro z hz
        change (back z).val.2 ∈ e.source
        rw [hback_val z hz]
        exact e.map_target hz
      left_inv' := by
        intro y hy
        apply Subtype.ext
        rw [hback_val _ (hmaps y hy)]
        exact Prod.ext rfl ((congrArg e.symm (hforward y hy)).trans (e.left_inv hy))
      right_inv' := by
        intro z hz
        change ((back z).val.1, (e (back z).val.2).2) = z
        rw [hback_val z hz]
        have hright : (e (e.symm (f z))).2 = z.2 :=
          congrArg (fun w : A × F ↦ w.2) (e.right_inv hz)
        exact Prod.ext rfl hright
      open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
      open_target := e.open_target.preimage hf
      continuousOn_toFun := by
        apply (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
        exact continuous_snd.comp_continuousOn
          (e.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
            (fun _ hy ↦ hy))
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
        have hc : Continuous (fun z : (f ⁻¹' e.target : Set (B × F)) ↦ e.symm (f z)) :=
          e.continuousOn_symm.comp_continuous (hf.comp continuous_subtype_val) fun z ↦ z.2
        exact ((continuous_fst.comp continuous_subtype_val).prodMk hc).congr
          (fun z ↦ (hback_val z.val z.2).symm) }
  exact ⟨d, hx, fun _ hy ↦ ⟨hy, rfl⟩⟩

/-- The étale coordinates on an affine open give a topological sheet over the
continuous base map. The vertical entries are evaluations of the given sections.
Source: SGA 1 (1971), Exposé XII, §3, Proposition 3.1 (checked against source). -/
theorem exists_topologicalSheet_of_etaleCoordinateChart
    {B : Type} [TopologicalSpace B] {X M : Over (Spec ↧ℂ)} (p : X ⟶ M)
    (q : B → ComplexPoint M) (hq : Continuous q) (W : M.left.Opens)
    (V : X.left.Opens) {r : ℕ} (coord : Fin r → Γ(X.left, V))
    (hcoord : IsEtaleCoordinateChart p W V coord)
    (x : AnalyticPullback p q) (hx : x.val.2 ∈ Point.overOpen V) :
    ∃ e : OpenPartialHomeomorph (AnalyticPullback p q) (B × (Fin r → ℂ)),
      x ∈ e.source ∧ ∀ y ∈ e.source, y.val.2 ∈ Point.overOpen V ∧
        e y = (y.val.1, fun i ↦ Point.evaluate V (coord i) y.val.2) := by
  obtain ⟨hV, U, _, hVU, a, ha, haC, hXa⟩ := hcoord
  obtain ⟨d, hxd, hsub, hd⟩ := relative_chart p U.1 U.2 V hV hVU a ha haC x.val.2 hx
  obtain ⟨e, he, heval⟩ := pullback_chart hq d (fun y hy ↦ (hd y hy).1) x hxd
  refine ⟨e, he, fun y hy ↦ ⟨hsub (heval y hy).1, ?_⟩⟩
  rw [(heval y hy).2]
  exact Prod.ext rfl (funext fun i ↦ ((hd y.val.2 (heval y hy).1).2 i).trans
    (congrArg (fun s ↦ Point.evaluate V s y.val.2) (hXa i)))

#print axioms exists_topologicalSheet_of_etaleCoordinateChart

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
