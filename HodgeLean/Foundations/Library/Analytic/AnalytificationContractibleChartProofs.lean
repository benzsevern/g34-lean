module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmert
public import Mathlib.Topology.Homotopy.Contractible
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Analytic

/-- A chart whose inverse evaluates regular functions holomorphically and whose coordinates are
regular functions gives a contractible open neighbourhood (the preimage of a small ball) with the
single-chart manifold structure, holomorphic in both directions against the analytification. -/
private theorem exists_contractibleChart_of_coordinateChart (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] {n : ℕ}
    (Φ : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
    (hP1 : ∀ {w : Fin n → ℂ}, w ∈ Φ.target → ∀ (V' : X.left.Opens) (s : Γ(X.left, V')),
      Φ.symm w ∈ Point.overOpen V' →
        AnalyticAt ℂ (fun v ↦ Point.evaluate V' s (Φ.symm v)) w)
    (O : X.left.Opens) (t : Fin n → Γ(X.left, O)) (hsrc : Φ.source ⊆ Point.overOpen O)
    (hP2 : ∀ q ∈ Φ.source, ∀ i, Φ q i = Point.evaluate O (t i) q)
    (x : ComplexPoint X) (hx : x ∈ Φ.source) :
    ∃ (U : Opens (ComplexPoint X)) (d : ℕ) (_ : ChartedSpace (Fin d → ℂ) U)
      (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω U) (_ : T2Space U) (_ : SecondCountableTopology U),
      x ∈ U ∧ ContractibleSpace U ∧
        an_IsHom (an_manifoldSpace (Fin d → ℂ) U) (f4_analytification X) (fun b : U ↦ b.val) ∧
        an_IsHom (anrem_openSpace (f4_analytification X) U.isOpen)
          (an_manifoldSpace (Fin d → ℂ) U) id := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  let U : Opens (ComplexPoint X) :=
    ⟨Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r, Φ.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hxU : x ∈ U := ⟨hx, Metric.mem_ball_self hr⟩
  have hUsrc : (U : Set (ComplexPoint X)) ⊆ Φ.source := Set.inter_subset_left
  have himage : Φ '' (U : Set (ComplexPoint X)) = Metric.ball (Φ x) r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      have hyt : y ∈ Φ.target := hball hy
      refine ⟨Φ.symm y, ⟨Φ.map_target hyt, ?_⟩, Φ.right_inv hyt⟩
      rw [Set.mem_preimage, Φ.right_inv hyt]
      exact hy
  have hcontr : ContractibleSpace U := by
    have : ContractibleSpace (Metric.ball (Φ x) r) := Metric.contractibleSpace_ball hr
    exact (Φ.homeomorphOfImageSubsetSource hUsrc himage).contractibleSpace
  let ψ : U → (Fin n → ℂ) := fun u ↦ Φ u
  have hψ : Topology.IsOpenEmbedding ψ :=
    Φ.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion hUsrc (U.isOpen.preimage continuous_subtype_val))
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : ChartedSpace (Fin n → ℂ) U := hψ.singletonChartedSpace
  have : IsManifold 𝓘(ℂ, Fin n → ℂ) ω U := hψ.isManifold_singleton
  have : T2Space (ComplexPoint X) := f4_t2Space X
  have : SecondCountableTopology (ComplexPoint X) := f4_secondCountable X
  refine ⟨U, n, inferInstance, inferInstance, inferInstance, inferInstance, hxU, hcontr, ?_, ?_⟩
  · rw [an_isHom_iff_chart]
    refine ⟨continuous_subtype_val, ?_⟩
    intro q z u hu
    let ec := an_coord (Fin n → ℂ)
    let ψi : (Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ) → ComplexPoint X :=
      fun w ↦ Φ.symm (ec.symm w)
    let W : Set (Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ) :=
      ec '' Φ.target ∩ ψi ⁻¹' q.1.dom
    have hψi : ContinuousOn ψi (ec '' Φ.target) := by
      apply Φ.continuousOn_symm.comp ec.symm.continuous.continuousOn
      rintro _ ⟨v, hv, rfl⟩
      simpa [ec] using hv
    have hW : IsOpen W := hψi.isOpen_inter_preimage
      (ec.toHomeomorph.isOpenMap _ Φ.open_target) (Point.isOpen_overOpen q.1.U.1)
    have hxq : (u : ComplexPoint X) ∈ q.1.dom := hu.1
    have huΦ : (u : ComplexPoint X) ∈ Φ.source := hUsrc u.2
    have hxW : ec (Φ u) ∈ W := ⟨⟨Φ u, Φ.map_source huΦ, rfl⟩, by
      simpa [ψi, ec, Φ.left_inv huΦ] using hxq⟩
    let G : (Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ) → (Fin q.1.n → ℂ) := fun w i ↦
      Point.evaluate q.1.U.1 (q.1.coord i) (ψi w)
    have hG : AnalyticOnNhd ℂ G W := by
      rintro w ⟨⟨v, hv, rfl⟩, hw⟩
      change AnalyticAt ℂ
        (fun w i ↦ Point.evaluate q.1.U.1 (q.1.coord i) (Φ.symm (ec.symm w))) (ec v)
      apply AnalyticAt.pi
      intro i
      apply (hP1 hv q.1.U.1 (q.1.coord i) (by simpa [ec, ψi] using hw)).comp_of_eq
        (ec.symm.toContinuousLinearMap.analyticAt (ec v))
      simp [ec]
    refine ⟨W, hW, hxW, G, hG, ?_⟩
    intro y hy hyW
    change q.1.toFun (y : ComplexPoint X) = G (ec (Φ y))
    funext i
    change Point.evaluate q.1.U.1 (q.1.coord i) (y : ComplexPoint X) =
      Point.evaluate q.1.U.1 (q.1.coord i) (ψi (ec (Φ y)))
    simp [ψi, ec, Φ.left_inv (hUsrc y.2)]
  · rw [an_isHom_iff_chart]
    refine ⟨continuous_id, ?_⟩
    intro z rr u hu
    have hur : (u : ComplexPoint X) ∈ rr.1.dom := hu.2
    have huO : (u : ComplexPoint X) ∈ Point.overOpen O := hsrc (hUsrc u.2)
    obtain ⟨a, ha, hua⟩ := rr.1.U.2.exists_basicOpen_le (V := O)
      ⟨(u : ComplexPoint X).underlying, huO⟩ hur
    let t' (i : Fin n) : Γ(X.left, X.left.basicOpen a) :=
      X.left.presheaf.map (homOfLE ha).op (t i)
    choose k b hb using fun i ↦
      Point.exists_evaluate_basicOpen_eq_div (X := X) rr.1.U.2 a (t' i)
    choose pb hpb using fun i ↦ rr.2.1 (b i)
    obtain ⟨pa, hpa⟩ := rr.2.1 a
    let H : (Fin rr.1.n → ℂ) → (Fin n → ℂ) := fun w i ↦
      MvPolynomial.eval w (pb i) / MvPolynomial.eval w pa ^ k i
    let ec := an_coord (Fin n → ℂ)
    let G := ec ∘ H
    let W : Set (Fin rr.1.n → ℂ) := {w | MvPolynomial.eval w pa ≠ 0}
    have hpa_cont : Continuous (fun w : Fin rr.1.n → ℂ ↦ MvPolynomial.eval w pa) :=
      continuous_iff_continuousAt.2 fun w ↦
        (AnalyticOnNhd.eval_mvPolynomial pa w (Set.mem_univ _)).continuousAt
    have hW : IsOpen W := isOpen_ne_fun hpa_cont continuous_const
    have huW : rr.1.toFun u ∈ W := by
      change MvPolynomial.eval (rr.1.toFun u) pa ≠ 0
      rw [← hpa u hur]
      exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero a u hur).mp hua
    have hH : AnalyticOnNhd ℂ H W := fun w hw ↦ AnalyticAt.pi fun i ↦
      (AnalyticOnNhd.eval_mvPolynomial (pb i) w (Set.mem_univ _)).div
        ((AnalyticOnNhd.eval_mvPolynomial pa w (Set.mem_univ _)).pow (k i)) (pow_ne_zero _ hw)
    have hG : AnalyticOnNhd ℂ G W := fun w hw ↦
      ec.toContinuousLinearMap.analyticAt (H w) |>.comp (hH w hw)
    refine ⟨W, hW, huW, G, hG, ?_⟩
    intro y hy hyW
    have hyr : (y : ComplexPoint X) ∈ rr.1.dom := hy.2
    have hya : (y : ComplexPoint X) ∈ Point.overOpen (X.left.basicOpen a) :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero a y hyr).mpr (by
        change MvPolynomial.eval (rr.1.toFun y) pa ≠ 0 at hyW
        rw [hpa y hyr]
        exact hyW)
    change ec (Φ y) = ec (H (rr.1.toFun y))
    congr 1
    funext i
    rw [hP2 y (hUsrc y.2) i]
    rw [Point.evaluate_res ha (t i) y hya]
    rw [hb i y hya, hpb i y hyr, hpa y hyr]

/-- Proofs for a contractible holomorphic chart around a complex point of a smooth
complex scheme.
Source: G34 v1.5, proof of `thm:transfer`, TeX 369 (a small polydisc around the point;
checked against source); SGA 1 (1971), Exposé XII, §3, Proposition 3.1 (iv) (`f` smooth iff `f^an`
smooth; checked against source: arXiv math/0206203v2 re-edition, LNM 224 p. 321); the
holomorphic inverse function theorem in a chart. -/
theorem f4_exists_contractibleManifoldChart_aux (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [Smooth X.hom]
    (x : ComplexPoint X) :
    ∃ (U : Opens (ComplexPoint X)) (d : ℕ) (_ : ChartedSpace (Fin d → ℂ) U)
      (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω U) (_ : T2Space U) (_ : SecondCountableTopology U),
      x ∈ U ∧ ContractibleSpace U ∧
        an_IsHom (an_manifoldSpace (Fin d → ℂ) U) (f4_analytification X) (fun b : U ↦ b.val) ∧
        an_IsHom (anrem_openSpace (f4_analytification X) U.isOpen)
          (an_manifoldSpace (Fin d → ℂ) U) id := by
  obtain ⟨V, hV, hxV, hsm⟩ := Smooth.exists_affine_isStandardSmooth X.hom x.underlying
  obtain ⟨d, hd⟩ :=
    AlgebraicGeometry.RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hsm
  have : SmoothOfRelativeDimension d (ComplexPoint.openScheme X V).hom :=
    smoothOfRelativeDimension_affineOpen_of_isStandardSmooth X.hom hV hd
  let j : ComplexPoint (ComplexPoint.openScheme X V) → ComplexPoint X :=
    Point.map (ComplexPoint.openInclusion X V)
  have hj : Topology.IsOpenEmbedding j := ComplexPoint.isOpenEmbedding_map_open X V
  let y0 : ComplexPoint (ComplexPoint.openScheme X V) := ComplexPoint.asOpenPoint X V x hxV
  have hy0 : j y0 = x := congrArg Subtype.val ((ComplexPoint.openEquiv X V).right_inv ⟨x, hxV⟩)
  let e := ComplexPoint.localChart (ComplexPoint.openScheme X V) d y0
  let D := ComplexPoint.localEtaleCoordinates (ComplexPoint.openScheme X V) d y0
  let Φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ) := e.lift_openEmbedding hj
  have hΦapp : ∀ p, Φ (j p) = e p := fun p ↦ e.lift_openEmbedding_apply hj
  have hxΦ : x ∈ Φ.source :=
    ⟨y0, ComplexPoint.mem_localChart_source (ComplexPoint.openScheme X V) d y0, hy0⟩
  have hP1 : ∀ {w : Fin d → ℂ}, w ∈ Φ.target → ∀ (V' : X.left.Opens) (s : Γ(X.left, V')),
      Φ.symm w ∈ Point.overOpen V' →
        AnalyticAt ℂ (fun v ↦ Point.evaluate V' s (Φ.symm v)) w := by
    intro w hw V' s hV'
    have hmem : e.symm w ∈
        Point.overOpen ((ComplexPoint.openInclusion X V).left ⁻¹ᵁ V') :=
      (Point.mem_overOpen_map_iff (ComplexPoint.openInclusion X V) (e.symm w) V').1 hV'
    have h := ComplexPoint.analyticAt_localChart_symm_evaluate
      (ComplexPoint.openScheme X V) d y0 hw _
      ((ComplexPoint.openInclusion X V).left.app V' s) hmem
    refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    exact (Point.evaluate_map (ComplexPoint.openInclusion X V) V' s (e.symm v)).symm
  let O : X.left.Opens := V.ι ''ᵁ D.ambientCoordinateOpen
  let t : Fin d → Γ(X.left, O) := fun i ↦
    (V.ι.appIso D.ambientCoordinateOpen).inv (D.ambientCoordinateSection i)
  have hsrc : Φ.source ⊆ Point.overOpen O := by
    rintro _ ⟨p, hp, rfl⟩
    have hpD : p ∈ Point.overOpen D.ambientCoordinateOpen := by
      have hm := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
        (ComplexPoint.openScheme X V) d y0 p hp
      simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen,
        Scheme.Opens.ι_image_top] using hm
    have hpre : p ∈ Point.overOpen ((ComplexPoint.openInclusion X V).left ⁻¹ᵁ O) := by
      have hO : (ComplexPoint.openInclusion X V).left ⁻¹ᵁ O = D.ambientCoordinateOpen :=
        V.ι.preimage_image_eq D.ambientCoordinateOpen
      rw [hO]
      exact hpD
    exact (Point.mem_overOpen_map_iff (ComplexPoint.openInclusion X V) p O).2 hpre
  have hP2 : ∀ q ∈ Φ.source, ∀ i, Φ q i = Point.evaluate O (t i) q := by
    rintro _ ⟨p, hp, rfl⟩ i
    rw [hΦapp p, ComplexPoint.localChart_apply_component_eq_evaluate
      (ComplexPoint.openScheme X V) d y0 p hp i]
    exact (ComplexPoint.evaluate_openEquiv X V (D.ambientCoordinateSection i) p).symm
  exact exists_contractibleChart_of_coordinateChart X Φ hP1 O t hsrc hP2 x hxΦ

#print axioms f4_exists_contractibleManifoldChart_aux

end HodgeLean.Foundations.Analytic
