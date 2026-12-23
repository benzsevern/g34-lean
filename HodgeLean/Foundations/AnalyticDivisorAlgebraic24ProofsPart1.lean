module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic24Defs
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Polynomial.CauchyBound
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import HodgeLean.Adapters.UniformizationBiholomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
public import HodgeLean.Foundations.Library.Curves.CubicS13Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalGeometry

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.AnalyticDivisorAlgebraic24
open Filter Set Topology
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic7
open HodgeLean.Foundations.AnalyticDivisorAlgebraic11
open HodgeLean.Foundations.AnalyticDivisorAlgebraic14
open HodgeLean.Foundations.AnalyticDivisorAlgebraic21
open HodgeLean.Foundations.AnalyticDivisorAlgebraic22
open scoped Manifold CategoryTheory.MonObj

open HodgeLean.Foundations.AnalyticDivisorAlgebraic23

theorem gaga24_chart_dimension_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (a : E) (b : F) (u : E → F) (v : F → E)
    (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v b)
    (hab : u a = b) (hba : v b = a)
    (hvu : ∀ᶠ z in 𝓝 a, v (u z) = z) (huv : ∀ᶠ z in 𝓝 b, u (v z) = z) :
    Module.finrank ℂ E = Module.finrank ℂ F := by
  have hdu := hu.differentiableAt.hasFDerivAt
  have hdv := hv.differentiableAt.hasFDerivAt
  have hdv' : HasFDerivAt v (fderiv ℂ v b) (u a) := hab.symm ▸ hdv
  have hcE := hdv'.comp a hdu
  have hdu' : HasFDerivAt u (fderiv ℂ u a) (v b) := hba.symm ▸ hdu
  have hcF := hdu'.comp b hdv
  have hcompE : (fderiv ℂ v b).comp (fderiv ℂ u a) = ContinuousLinearMap.id ℂ E := by
    rw [← hcE.fderiv]
    have hlocal : (v ∘ u) =ᶠ[𝓝 a] id := hvu
    simpa only [fderiv_id] using hlocal.fderiv_eq (𝕜 := ℂ)
  have hcompF : (fderiv ℂ u a).comp (fderiv ℂ v b) = ContinuousLinearMap.id ℂ F := by
    rw [← hcF.fderiv]
    have hlocal : (u ∘ v) =ᶠ[𝓝 b] id := huv
    simpa only [fderiv_id] using hlocal.fderiv_eq (𝕜 := ℂ)
  have hinjU : Function.Injective (fderiv ℂ u a) := by
    intro x y hxy
    calc
      x = ((fderiv ℂ v b).comp (fderiv ℂ u a)) x := by rw [hcompE]; rfl
      _ = ((fderiv ℂ v b).comp (fderiv ℂ u a)) y := by
        simp only [ContinuousLinearMap.comp_apply, hxy]
      _ = y := by rw [hcompE]; rfl
  have hinjV : Function.Injective (fderiv ℂ v b) := by
    intro x y hxy
    calc
      x = ((fderiv ℂ u a).comp (fderiv ℂ v b)) x := by rw [hcompF]; rfl
      _ = ((fderiv ℂ u a).comp (fderiv ℂ v b)) y := by
        simp only [ContinuousLinearMap.comp_apply, hxy]
      _ = y := by rw [hcompF]; rfl
  apply Nat.le_antisymm
  · exact LinearMap.finrank_le_finrank_of_injective hinjU
  · exact LinearMap.finrank_le_finrank_of_injective hinjV

theorem gaga24_regular_identity {g : ℕ} {R A : Set (Fin g → ℂ)}
    (hc : IsConnected R)
    (hloc : ∀ x ∈ R, ∃ (U : Set (Fin g → ℂ)) (P : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℂ P U ∧
      ∀ y ∈ U, (y ∈ R ↔ y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P))
    (hA : IsClosedAnalytic (Fin g → ℂ) A)
    (hne : (interior (((↑) : R → (Fin g → ℂ)) ⁻¹' A)).Nonempty) : R ⊆ A := by
  let Z : Set R := ((↑) : R → (Fin g → ℂ)) ⁻¹' A
  have : ConnectedSpace R := isConnected_iff_connectedSpace.mp hc
  have hZc : IsClosed Z := hA.isClosed.preimage continuous_subtype_val
  have hclosed : closure (interior Z) ⊆ interior Z := by
    intro x hx
    have hxA : (x : Fin g → ℂ) ∈ A :=
      hZc.closure_subset (closure_mono interior_subset hx)
    obtain ⟨U, P, hUo, hxU, hPa, he⟩ := hloc x x.property
    obtain ⟨W, hWo, hxW, -, n, F, hF, hAF⟩ := hA.2 x hxA
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, id_eq] at hxW hAF
    obtain ⟨G, k, r, hr, hG0, hk, hk0, hGa, hGR, hrecover⟩ :=
      gaga21_br_regular_graph_chart (hUo.inter hWo) (hPa.mono inter_subset_left)
        (show (x : Fin g → ℂ) ∈
          AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ (U ∩ W) from
          ⟨(he x hxU).mp x.property, hxU, hxW⟩)
    have hGmem : ∀ t ∈ Metric.ball 0 r, G t ∈ R :=
      fun t ht ↦ (he _ (hGR ht).2.1).mpr (hGR ht).1
    let T : Set R := {y | k y ∈ Metric.ball 0 r ∧ G (k y) = y}
    have hT : T ∈ 𝓝 x := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually hrecover,
        continuous_subtype_val.continuousAt.eventually ((hUo.inter hWo).mem_nhds ⟨hxU, hxW⟩)]
        with y hy hyUW
      exact ⟨hy.1, hy.2 ⟨(he y hyUW.1).mp y.property, hyUW⟩⟩
    obtain ⟨y, hyI, hyT⟩ :=
      ((mem_closure_iff_frequently.mp hx).and_eventually hT).exists
    obtain ⟨O, hOy, hOZ⟩ := (mem_nhds_subtype R y Z).mp
      (mem_interior_iff_mem_nhds.mp hyI)
    have hvan : ∀ i, EqOn (fun t ↦ F i (G t)) 0 (Metric.ball 0 r) := by
      intro i
      have ha : AnalyticOnNhd ℂ (fun t ↦ F i (G t)) (Metric.ball 0 r) :=
        fun t ht ↦ (hF i _ (hGR ht).2.2).comp (hGa t ht)
      apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hyT.1
      have hGy : Tendsto G (𝓝 (k y)) (𝓝 (y : Fin g → ℂ)) := by
        simpa only [ContinuousAt, hyT.2] using (hGa _ hyT.1).continuousAt
      filter_upwards [hGy.eventually hOy, Metric.isOpen_ball.mem_nhds hyT.1] with t htO ht
      exact (hAF _ (hGR ht).2.2).mp (hOZ (show (⟨G t, hGmem t ht⟩ : R) ∈
        ((↑) : R → (Fin g → ℂ)) ⁻¹' O from htO)) i
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hT] with y hy
    change (y : Fin g → ℂ) ∈ A
    rw [← hy.2]
    exact (hAF _ (hGR hy.1).2.2).mpr (fun i ↦ hvan i hy.1)
  have heq : interior Z = univ :=
    (show IsClopen (interior Z) from
      ⟨closure_subset_iff_isClosed.mp hclosed, isOpen_interior⟩).eq_univ hne
  intro x hx
  have hxI : (⟨x, hx⟩ : R) ∈ interior Z := by rw [heq]; exact mem_univ _
  exact interior_subset (s := Z) hxI

/-- Every algebraic singular-filtration remainder is closed analytic in the ambient space.
Source: Serre, Géométrie algébrique et géométrie analytique, §2, no. 5;
`AnalyticDivisorAlgebraic.spec_isClosedAnalytic_preimage_underlying`. -/
theorem gaga24_singular_filtration_isClosedAnalytic
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (x : X.left) (k : ℕ) :
    IsClosedAnalytic (Fin (dim X.left) → ℂ)
      (cycleComponentSingularAnalyticClosedFiltration X x k : Set (ComplexPoint X)) := by
  exact AnalyticDivisorAlgebraic.spec_isClosedAnalytic_preimage_underlying X
    (cycleComponentSingularAmbientClosedFiltration X x k).isClosed

theorem gaga24_closed_eq_of_complexPoint_preimage_eq
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] {C D : Set X.left}
    (hC : IsClosed C) (hD : IsClosed D)
    (h : (Point.underlying : ComplexPoint X → X.left) ⁻¹' C =
      (Point.underlying : ComplexPoint X → X.left) ⁻¹' D) : C = D := by
  let : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  apply Set.Subset.antisymm
  · rw [← hC.closure_eq,
      ← JacobsonSpace.closure_inter_closedPoints_eq_closure hC.isLocallyClosed]
    apply hD.closure_subset_iff.mpr
    rintro x ⟨hxC, hxc⟩
    let q := (pointEquivClosedPoint X.hom).symm ⟨x, hxc⟩
    let p : ComplexPoint X := Over.homMk q.1 q.2
    have hp : p.underlying = x := pointOfClosedPoint_apply X.hom x hxc _
    have hpC : p.underlying ∈ C := hp.symm ▸ hxC
    have hpD : p.underlying ∈ D := by
      rw [← mem_preimage, ← h]
      exact hpC
    exact hp ▸ hpD
  · rw [← hD.closure_eq,
      ← JacobsonSpace.closure_inter_closedPoints_eq_closure hD.isLocallyClosed]
    apply hC.closure_subset_iff.mpr
    rintro x ⟨hxD, hxc⟩
    let q := (pointEquivClosedPoint X.hom).symm ⟨x, hxc⟩
    let p : ComplexPoint X := Over.homMk q.1 q.2
    have hp : p.underlying = x := pointOfClosedPoint_apply X.hom x hxc _
    have hpD : p.underlying ∈ D := hp.symm ▸ hxD
    have hpC : p.underlying ∈ C := by
      rw [← mem_preimage, h]
      exact hpD
    exact hp ▸ hpC

theorem gaga24_singular_locus_proper
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (x : X.left) :
    ¬ closure ({x} : Set X.left) ⊆
      (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) := by
  intro h
  obtain ⟨y, hy⟩ := (dense_cycleComponent_smoothLocus X x).nonempty
  have hyC : cycleComponentι X.left x y ∈ closure ({x} : Set X.left) := by
    rw [← range_cycleComponentι X.left x]
    exact ⟨y, rfl⟩
  obtain ⟨z, hz, he⟩ := h hyC
  have hzy : z = y := (cycleComponentι X.left x).isClosedEmbedding.injective he
  subst z
  exact hz hy

theorem gaga24_singular_support_proper
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (x : X.left) :
    ¬ cycleComponentSupport X x ⊆
      (cycleComponentSingularAnalyticClosedFiltration X x 0 : Set (ComplexPoint X)) := by
  intro h
  apply gaga24_singular_locus_proper X x
  have he : closure ({x} : Set X.left) ∩
      (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) =
        closure ({x} : Set X.left) := by
    apply gaga24_closed_eq_of_complexPoint_preimage_eq X
      (isClosed_closure.inter (cycleComponentSingularAmbientClosedFiltration X x 0).isClosed)
      isClosed_closure
    exact inter_eq_left.mpr h
  exact inter_eq_left.mp he

theorem gaga24_regular_complement_dense {g : ℕ} {R A : Set (Fin g → ℂ)}
    (hc : IsConnected R)
    (hloc : ∀ x ∈ R, ∃ (U : Set (Fin g → ℂ)) (P : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℂ P U ∧
      ∀ y ∈ U, (y ∈ R ↔ y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P))
    (hA : IsClosedAnalytic (Fin g → ℂ) A) (hproper : ¬ R ⊆ A) :
    Dense ((((↑) : R → (Fin g → ℂ)) ⁻¹' A)ᶜ) := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hne
  exact hproper (gaga24_regular_identity hc hloc hA hne)

theorem gaga24_regular_complement_closure {g : ℕ} {R A : Set (Fin g → ℂ)}
    (hc : IsConnected R)
    (hloc : ∀ x ∈ R, ∃ (U : Set (Fin g → ℂ)) (P : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℂ P U ∧
      ∀ y ∈ U, (y ∈ R ↔ y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P))
    (hA : IsClosedAnalytic (Fin g → ℂ) A) (hproper : ¬ R ⊆ A) :
    closure (R \ A) = closure R := by
  have hd := gaga24_regular_complement_dense hc hloc hA hproper
  apply Subset.antisymm (closure_mono sdiff_subset)
  apply closure_minimal _ isClosed_closure
  intro z hz
  have hzcl := image_closure_subset_closure_image continuous_subtype_val
    (show z ∈ ((↑) : R → (Fin g → ℂ)) ''
      closure ((((↑) : R → (Fin g → ℂ)) ⁻¹' A)ᶜ) from
      ⟨⟨z, hz⟩, hd ⟨z, hz⟩, rfl⟩)
  have he : ((↑) : R → (Fin g → ℂ)) ''
      ((((↑) : R → (Fin g → ℂ)) ⁻¹' A)ᶜ) = R \ A := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, hw⟩
    · rintro ⟨hyR, hyA⟩
      exact ⟨⟨y, hyR⟩, hyA, rfl⟩
  rwa [he] at hzcl

theorem gaga24_regular_carrier_equation {g : ℕ} {J : Type}
    {V : J → Set (Fin g → ℂ)} {f : J → (Fin g → ℂ) → ℂ}
    (hD : IsLocalDivisorData univ V f) (C : gaga21_GlobalComponent V f)
    {x : Fin g → ℂ}
    (hx : x ∈ gaga21_regularSupport V f ∩ gaga21_componentCarrier C) :
    ∃ (U : Set (Fin g → ℂ)) (P : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℂ P U ∧
      ∀ y ∈ U, (y ∈ gaga21_regularSupport V f ∩ gaga21_componentCarrier C ↔
        y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P) := by
  obtain ⟨hxs, P, hPa, hP0, hPd, he⟩ := hx.1
  have hev : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ P y ∧ fderiv ℂ P y ≠ 0 ∧
      (y ∈ localDivisorSupport V f ↔ P y = 0) ∧
      (y ∈ gaga21_regularSupport V f → y ∈ gaga21_componentCarrier C) := by
    filter_upwards [hPa.eventually_analyticAt,
      hPa.fderiv.continuousAt.eventually_ne hPd, he,
      gaga21_b2_regular_carrier_local hD C hx.1] with y ha hd he hc
    exact ⟨ha, hd, he, fun hy ↦ (hc hy).mpr hx.2⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp hev
  refine ⟨U, P, hUo, hxU, fun y hy ↦ (hU y hy).1, fun y hy ↦ ?_⟩
  constructor
  · intro hyr
    exact ⟨(hU y hy).2.2.1.mp hyr.1.1, (hU y hy).2.1⟩
  · intro hyr
    have hyR : y ∈ gaga21_regularSupport V f := by
      refine ⟨(hU y hy).2.2.1.mpr hyr.1, P, (hU y hy).1, hyr.1, hyr.2, ?_⟩
      filter_upwards [hUo.mem_nhds hy] with z hz
      exact (hU z hz).2.2.1
    exact ⟨hyR, (hU y hy).2.2.2 hyR⟩

theorem gaga24_carrier_complement_closure {g : ℕ} {J : Type}
    {V : J → Set (Fin g → ℂ)} {f : J → (Fin g → ℂ) → ℂ}
    (hD : IsLocalDivisorData univ V f) (C : gaga21_GlobalComponent V f)
    {A : Set (Fin g → ℂ)} (hA : IsClosedAnalytic (Fin g → ℂ) A)
    (hproper : ¬ gaga21_componentCarrier C ⊆ A) :
    closure (gaga21_componentCarrier C \ A) = closure (gaga21_componentCarrier C) := by
  have happ := gaga21_b2_carrier_approximation hD C
  have hreg : ¬ gaga21_regularSupport V f ∩ gaga21_componentCarrier C ⊆ A := by
    intro h
    exact hproper (happ.trans (hA.isClosed.closure_subset_iff.mpr h))
  have he := gaga24_regular_complement_closure
    (gaga21_b2_regular_connected hD C) (fun x hx ↦ gaga24_regular_carrier_equation hD C hx)
    hA hreg
  apply Subset.antisymm (closure_mono sdiff_subset)
  apply closure_minimal _ isClosed_closure
  apply happ.trans
  rw [← he]
  exact closure_mono (fun y hy ↦ ⟨hy.1.2, hy.2⟩)

theorem gaga24_abelianExp_preimage_isClosedAnalytic
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {A : Set (ComplexPoint X)}
    (hA : IsClosedAnalytic (Fin (dim X.left) → ℂ) A) :
    IsClosedAnalytic (Fin (dim X.left) → ℂ) (abelianExp X ⁻¹' A) ∧
      ∀ v : Fin (dim X.left) → ℂ, ∀ l : abelianPeriodLattice X,
        (v + l ∈ abelianExp X ⁻¹' A ↔ v ∈ abelianExp X ⁻¹' A) := by
  let : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have := spec_lieGroup_complexPoint X (dim X.left)
  refine ⟨AnalyticDivisorAlgebraic3.spec_isClosedAnalytic_preimage
    (spec_contMDiff_complexExponential X (dim X.left)) hA, ?_⟩
  intro v l
  change abelianExp X (v + l) ∈ A ↔ abelianExp X v ∈ A
  rw [abelianExp_add_lattice X v l]

theorem gaga24_descended_complement_closure
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {J : Type}
    {V : J → Set (Fin (dim X.left) → ℂ)} {f : J → (Fin (dim X.left) → ℂ) → ℂ}
    (hD : IsLocalDivisorData univ V f)
    (hper : ∀ (l : abelianPeriodLattice X) i j p, p ∈ V i → p + l ∈ V j →
      AreAssociatedAt (f i) (fun z ↦ f j (z + l)) p)
    (O : (gaga22_descendedOnX X hD hper).Component)
    {A : Set (ComplexPoint X)} (hA : IsClosedAnalytic (Fin (dim X.left) → ℂ) A)
    (hproper : ¬ (gaga22_descendedOnX X hD hper).carrier O ⊆ A) :
    closure ((gaga22_descendedOnX X hD hper).carrier O \ A) =
      closure ((gaga22_descendedOnX X hD hper).carrier O) := by
  have hpre : ¬ gaga21_componentCarrier (Quotient.out O) ⊆ abelianExp X ⁻¹' A := by
    intro h
    apply hproper
    rintro z ⟨v, hv, rfl⟩
    exact h hv
  have he := gaga24_carrier_complement_closure hD (Quotient.out O)
    (gaga24_abelianExp_preimage_isClosedAnalytic X hA).1 hpre
  change closure (abelianExp X '' gaga21_componentCarrier (Quotient.out O) \ A) =
    closure (abelianExp X '' gaga21_componentCarrier (Quotient.out O))
  rw [← image_sdiff_preimage, ← closure_image_closure (continuous_abelianExp X), he,
    closure_image_closure (continuous_abelianExp X)]

theorem gaga24_smooth_support_eq_sdiff
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (x : X.left) :
    cycleComponentSmoothSupport X x = cycleComponentSupport X x \
      (cycleComponentSingularAnalyticClosedFiltration X x 0 : Set (ComplexPoint X)) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    constructor
    · change cycleComponentι X.left x p.underlying ∈ closure ({x} : Set X.left)
      rw [← range_cycleComponentι X.left x]
      exact ⟨p.underlying, rfl⟩
    · rintro ⟨y, hy, he⟩
      change cycleComponentι X.left x y = cycleComponentι X.left x p.underlying at he
      have he' := (cycleComponentι X.left x).isClosedEmbedding.injective he
      subst y
      exact hy hp
  · rintro ⟨hzC, hzS⟩
    let p := cycleComponentComplexPointLift X x z hzC
    refine ⟨p, ?_, cycleComponentMap_lift X x z hzC⟩
    by_contra hp
    apply hzS
    refine ⟨p.underlying, hp, ?_⟩
    exact congrArg Point.underlying (cycleComponentMap_lift X x z hzC)

/-- Analytic smooth-locus density for the algebraic carrier of a descended divisor orbit.
Source: Chirka, Complex Analytic Sets, §2.3 and §5.1;
`gaga21_b2_carrier_approximation` and `gaga22_chow_support`. -/
theorem gaga24_smooth_dense_orbit
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {J : Type}
    {V : J → Set (Fin (dim X.left) → ℂ)} {f : J → (Fin (dim X.left) → ℂ) → ℂ}
    (hD : IsLocalDivisorData univ V f)
    (hper : ∀ (l : abelianPeriodLattice X) i j p, p ∈ V i → p + l ∈ V j →
      AreAssociatedAt (f i) (fun z ↦ f j (z + l)) p)
    (hChow : ∀ Z : Set (ComplexPoint X), IsClosedAnalytic (Fin (dim X.left) → ℂ) Z →
      ∃ C : Set X.left, IsClosed C ∧
        Z = (Point.underlying : ComplexPoint X → X.left) ⁻¹' C)
    (O : (gaga22_descendedOnX X hD hper).Component) :
    Dense (cycleComponentSmoothAnalyticLocus X (gaga23_point X hD hper hChow O)) := by
  let x := gaga23_point X hD hper hChow O
  have he : (gaga22_descendedOnX X hD hper).carrier O = cycleComponentSupport X x := by
    have h := (gaga22_chow_support X hD hper hChow).2.choose_spec.2.1 O
    change _ = (Point.underlying : ComplexPoint X → X.left) ⁻¹' closure ({x} : Set X.left)
    rw [show closure ({x} : Set X.left) = gaga23_carrier X hD hper hChow O from
      h.2.1.closure_genericPoint h.1]
    exact h.2.2.1
  have hp : ¬ (gaga22_descendedOnX X hD hper).carrier O ⊆
      (cycleComponentSingularAnalyticClosedFiltration X x 0 : Set (ComplexPoint X)) := by
    rw [he]
    exact gaga24_singular_support_proper X x
  have hc := gaga24_descended_complement_closure X hD hper O
    (gaga24_singular_filtration_isClosedAnalytic X x 0) hp
  rw [he, ← gaga24_smooth_support_eq_sdiff X x] at hc
  let i : Over.mk (cycleComponentι X.left x ≫ X.hom) ⟶ X :=
    Over.homMk (cycleComponentι X.left x) rfl
  let : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
  have hi : IsClosedEmbedding (cycleComponentMap X x) :=
    isClosedEmbedding_map_of_closedImmersion i
  intro z
  rw [hi.isInducing.closure_eq_preimage_closure_image]
  change cycleComponentMap X x z ∈ closure (cycleComponentSmoothSupport X x)
  rw [hc]
  apply subset_closure
  change cycleComponentι X.left x z.underlying ∈ closure ({x} : Set X.left)
  rw [← range_cycleComponentι X.left x]
  exact ⟨z.underlying, rfl⟩

/-- An open polynomial-coordinate projection makes the nonvanishing locus of every
nonzero algebraic element analytically dense.
Source: `IsAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero` and
`MvPolynomial.dense_complex_nonzero`. -/
theorem gaga24_dense_nonvanishing_of_open_projection
    {n : ℕ} (T : Type) [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra (ComplexAlgHom.complexPolynomialRing n) T]
    [IsScalarTower ℂ (ComplexAlgHom.complexPolynomialRing n) T]
    (hopen : IsOpenMap (fun v : T →ₐ[ℂ] ℂ ↦
      ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
        (ComplexAlgHom.etaleBaseAlgHom T v)))
    (b : T) (hb : b ≠ 0)
    (halg : IsAlgebraic (ComplexAlgHom.complexPolynomialRing n) b) :
    Dense {v : T →ₐ[ℂ] ℂ | v b ≠ 0} := by
  obtain ⟨p, hp0, hp⟩ := halg.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hb)
  rw [dense_iff_inter_open]
  intro O hO hOne
  let q := fun v : T →ₐ[ℂ] ℂ ↦
    ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
      (ComplexAlgHom.etaleBaseAlgHom T v)
  obtain ⟨w, ⟨v, hvO, hvw⟩, hw⟩ :=
    (MvPolynomial.dense_complex_nonzero (p.coeff 0) hp0).inter_open_nonempty
      (q '' O) (hopen O hO) (hOne.image q)
  refine ⟨v, hvO, ?_⟩
  intro hvb
  have hkill := Polynomial.map_coeff_zero_eq_zero_of_map_eq_zero hp
    (ComplexAlgHom.etaleBaseAlgHom T v).toRingHom v.toRingHom rfl hvb
  have heq : MvPolynomial.aeval (q v) = ComplexAlgHom.etaleBaseAlgHom T v :=
    (ComplexAlgHom.mvPolynomialAlgHomHomeomorph n).symm_apply_apply _
  have heval := congrArg (fun f : ComplexAlgHom.complexPolynomialRing n →ₐ[ℂ] ℂ ↦
    f (p.coeff 0)) heq
  have hz : (MvPolynomial.aeval (q v)) (p.coeff 0) = 0 := heval.trans hkill
  exact hw (hvw ▸ hz)

open HodgeLean.Foundations.AnalyticDivisorAlgebraic5
  HodgeLean.Foundations.AnalyticDivisorAlgebraic4 in
theorem gaga24_root_mem_closure_over_base {n d : ℕ}
    {a : Fin d → (Fin n → ℂ) → ℂ} {B : Set (Fin n → ℂ)}
    {z : Fin n → ℂ} {w : ℂ} (ha : ∀ j, AnalyticAt ℂ (a j) z)
    (hz : z ∈ closure B) (hw : monicInLast a (z, w) = 0) :
    (z, w) ∈ closure {y : (Fin n → ℂ) × ℂ | y.1 ∈ B ∧ monicInLast a y = 0} := by
  rw [Metric.mem_closure_iff] at hz ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := laneC_order_monicInLast_natCast a z w
  have hm0 : m ≠ 0 := by
    intro h
    have horder := analyticOrderAt_ne_zero.mpr
      ⟨(laneC_analyticAt_monicInLast ha w).comp₂ analyticAt_const analyticAt_id, hw⟩
    exact horder (hm.trans (by rw [h]; rfl))
  obtain ⟨r, hr, hrε, δ, hδ, -, -, hcount⟩ :=
    spec_exists_zeroCount_eq_order (laneC_analyticAt_monicInLast ha w) hm hε
  obtain ⟨z', hzB, hzz'⟩ := hz (min δ ε) (lt_min hδ hε)
  have hball : z' ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_comm]
    exact hzz'.trans_le (min_le_left _ _)
  have hc := hcount z' hball
  obtain ⟨w', hw', hw'0⟩ : ∃ w' ∈ Metric.ball w r,
      analyticOrderNatAt (fun v ↦ monicInLast a (z', v)) w' ≠ 0 := by
    apply exists_ne_zero_of_finsum_mem_ne_zero
    rw [← zeroCount, hc]
    exact hm0
  refine ⟨(z', w'), ⟨hzB, apply_eq_zero_of_analyticOrderNatAt_ne_zero
    (f := fun v ↦ monicInLast a (z', v)) hw'0⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hzz'.trans_le (min_le_right _ _), by
    rw [dist_comm]
    exact (Metric.mem_ball.mp hw').trans hrε⟩

open HodgeLean.Foundations.AnalyticDivisorAlgebraic4 in
/-- Projection from a monic analytic polynomial zero set is open, including at multiple roots.
Source: `gaga24_root_mem_closure_over_base`. -/
theorem gaga24_monic_zero_projection_open {n d : ℕ}
    (a : Fin d → (Fin n → ℂ) → ℂ) (ha : ∀ j z, AnalyticAt ℂ (a j) z) :
    IsOpenMap (fun y : {y : (Fin n → ℂ) × ℂ | monicInLast a y = 0} ↦ y.val.1) := by
  intro O hO
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  intro z hz hzO
  obtain ⟨y, hyO, rfl⟩ := hzO
  let B := (Prod.fst ∘ Subtype.val '' O)ᶜ
  have hc := gaga24_root_mem_closure_over_base (fun j ↦ ha j y.val.1) hz y.property
  have he : ((↑) : {y : (Fin n → ℂ) × ℂ | monicInLast a y = 0} →
      (Fin n → ℂ) × ℂ) '' {u | u.val.1 ∈ B} =
      {u : (Fin n → ℂ) × ℂ | u.1 ∈ B ∧ monicInLast a u = 0} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.property⟩
    · rintro ⟨hu, hp⟩
      exact ⟨⟨u, hp⟩, hu, rfl⟩
  have hycl : y ∈ closure {u : {y : (Fin n → ℂ) × ℂ | monicInLast a y = 0} |
      u.val.1 ∈ B} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, he]
    exact hc
  have hsub : {u : {y : (Fin n → ℂ) × ℂ | monicInLast a y = 0} |
      u.val.1 ∈ B} ⊆ Oᶜ := by
    intro u hu huO
    exact hu ⟨u, huO, rfl⟩
  exact (hO.isClosed_compl.closure_subset (closure_mono hsub hycl)) hyO

/-- Complex algebra homomorphisms form a closed subset of the space of all functions.
Source: the closed equations for preservation of ring operations and scalars. -/
theorem gaga24_algHom_isClosedEmbedding (T : Type) [CommRing T] [Algebra ℂ T] :
    IsClosedEmbedding (fun v : T →ₐ[ℂ] ℂ ↦ (v : T → ℂ)) := by
  refine ⟨⟨⟨rfl⟩, fun a b h ↦ AlgHom.ext (congrFun h)⟩, ?_⟩
  have he : Set.range (fun v : T →ₐ[ℂ] ℂ ↦ (v : T → ℂ)) =
      {f : T → ℂ | f 0 = 0 ∧ f 1 = 1 ∧
        (∀ x y, f (x + y) = f x + f y) ∧
        (∀ x y, f (x * y) = f x * f y) ∧
        ∀ c : ℂ, f (algebraMap ℂ T c) = c} := by
    ext f
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.map_zero, v.map_one, v.map_add, v.map_mul, v.commutes⟩
    · rintro ⟨h0, h1, ha, hm, hc⟩
      let v : T →ₐ[ℂ] ℂ :=
        { toFun := f
          map_zero' := h0
          map_one' := h1
          map_add' := ha
          map_mul' := hm
          commutes' := hc }
      exact ⟨v, rfl⟩
  rw [he]
  simp only [setOf_and, setOf_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_eq (continuous_apply 1) continuous_const).inter
      ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y))
          ((continuous_apply x).add (continuous_apply y))).inter
        ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_eq (continuous_apply (x * y))
            ((continuous_apply x).mul (continuous_apply y))).inter
          (isClosed_iInter fun c ↦
            isClosed_eq (continuous_apply (algebraMap ℂ T c)) continuous_const))))

/-- An integral coordinate is uniformly bounded above compact sets of base points.
Source: Cauchy's bound for roots of monic polynomials. -/
theorem gaga24_integral_coordinate_bound
    (R T : Type) [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    [Algebra R T] [IsScalarTower ℂ R T]
    (K : Set (R →ₐ[ℂ] ℂ)) (hK : IsCompact K)
    (b : T) (hb : IsIntegral R b) :
    ∃ M : NNReal, ∀ v : T →ₐ[ℂ] ℂ,
      v.comp (IsScalarTower.toAlgHom ℂ R T) ∈ K → ‖v b‖₊ ≤ M := by
  classical
  obtain ⟨p, hp, hpb⟩ := hb
  let B : (R →ₐ[ℂ] ℂ) → NNReal :=
    fun u ↦ (Finset.range p.natDegree).sup (fun i ↦ ‖u (p.coeff i)‖₊) + 1
  have hB : Continuous B :=
    (Continuous.finset_sup_apply fun i _ ↦
      (continuous_affineAlgebraHom_apply R (p.coeff i)).nnnorm).add continuous_const
  obtain ⟨M, hM⟩ := hK.bddAbove_image hB.continuousOn
  refine ⟨M, fun v hv ↦ le_trans ?_ (hM (mem_image_of_mem B hv))⟩
  let u := v.comp (IsScalarTower.toAlgHom ℂ R T)
  have hroot : (p.map u.toRingHom).IsRoot (v b) := by
    change (p.map u.toRingHom).eval (v b) = 0
    rw [Polynomial.eval_map]
    have he := congrArg v hpb
    change v.toRingHom (Polynomial.eval₂ (algebraMap R T) b p) = v 0 at he
    rw [Polynomial.hom_eval₂] at he
    exact he.trans v.map_zero
  have hbound := hroot.norm_lt_cauchyBound (hp.map u.toRingHom).ne_zero
  have heq : (p.map u.toRingHom).cauchyBound = B u := by
    simp only [Polynomial.cauchyBound, (hp.map u.toRingHom).leadingCoeff,
      nnnorm_one, div_one, hp.natDegree_map, Polynomial.coeff_map, B]
    rfl
  rw [heq] at hbound
  exact hbound.le

/-- Restriction along an integral algebra has compact inverse images of compact sets
of complex points.
Source: Cauchy's root bound and Tychonoff's compactness theorem. -/
theorem gaga24_integral_restriction_compact
    (R T : Type) [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    [Algebra R T] [IsScalarTower ℂ R T] [Algebra.IsIntegral R T]
    (K : Set (R →ₐ[ℂ] ℂ)) (hK : IsCompact K) :
    IsCompact ((fun v : T →ₐ[ℂ] ℂ ↦
      v.comp (IsScalarTower.toAlgHom ℂ R T)) ⁻¹' K) := by
  classical
  let q : (T →ₐ[ℂ] ℂ) → (R →ₐ[ℂ] ℂ) :=
    fun v ↦ v.comp (IsScalarTower.toAlgHom ℂ R T)
  have hq : Continuous q := by
    rw [continuous_induced_rng]
    exact continuous_pi fun r ↦ continuous_affineAlgebraHom_apply T (algebraMap R T r)
  letI : T2Space (R →ₐ[ℂ] ℂ) :=
    (gaga24_algHom_isClosedEmbedding R).isEmbedding.t2Space
  choose M hM using fun b : T ↦
    gaga24_integral_coordinate_bound R T K hK b (Algebra.IsIntegral.isIntegral b)
  have hbox : IsCompact (Set.pi univ (fun b : T ↦ Metric.closedBall (0 : ℂ) (M b))) :=
    isCompact_univ_pi fun b ↦ isCompact_closedBall 0 (M b)
  apply ((gaga24_algHom_isClosedEmbedding T).isCompact_preimage hbox).of_isClosed_subset
    (hK.isClosed.preimage hq)
  intro v hv b _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast hM b v hv

/-- Integral polynomial-coordinate projections on complex points are proper.
Source: compact inverse images from integral equations and Cauchy's root bound. -/
theorem gaga24_integral_projection_proper
    {n : ℕ} (T : Type) [CommRing T] [Algebra ℂ T]
    [Algebra (ComplexAlgHom.complexPolynomialRing n) T]
    [IsScalarTower ℂ (ComplexAlgHom.complexPolynomialRing n) T]
    [Algebra.IsIntegral (ComplexAlgHom.complexPolynomialRing n) T] :
    IsProperMap (fun v : T →ₐ[ℂ] ℂ ↦
      ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
        (ComplexAlgHom.etaleBaseAlgHom T v)) := by
  let e := ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
  have hq : Continuous (ComplexAlgHom.etaleBaseAlgHom (n := n) T) := by
    rw [continuous_induced_rng]
    exact continuous_pi fun r ↦ continuous_affineAlgebraHom_apply T
      (algebraMap (ComplexAlgHom.complexPolynomialRing n) T r)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨e.continuous.comp hq, fun K hK ↦ ?_⟩
  exact gaga24_integral_restriction_compact
    (ComplexAlgHom.complexPolynomialRing n) T (e ⁻¹' K)
      (e.isClosedEmbedding.isCompact_preimage hK)

/-- Complex points extend across an injective integral map of finite-type complex algebras.
Source: the lying-over theorem and the weak Nullstellensatz. -/
theorem gaga24_integral_restriction_surjective
    (R T : Type) [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    [Algebra R T] [IsScalarTower ℂ R T] [Algebra.IsIntegral R T]
    [Algebra.FiniteType ℂ T]
    (hinj : Function.Injective (algebraMap R T)) :
    Function.Surjective (fun v : T →ₐ[ℂ] ℂ ↦
      v.comp (IsScalarTower.toAlgHom ℂ R T)) := by
  intro u
  have hu : Function.Surjective u :=
    fun c ↦ ⟨algebraMap ℂ R c, u.commutes c⟩
  letI : (RingHom.ker u.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective u.toRingHom hu
  obtain ⟨Q, hQ, hQR⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := T)
      (RingHom.ker u.toRingHom)
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  letI : Q.IsMaximal := hQ
  letI : Field (T ⧸ Q) := Ideal.Quotient.field Q
  letI : Module.Finite ℂ (T ⧸ Q) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (T ⧸ Q)
  let e : ℂ ≃ₐ[ℂ] T ⧸ Q :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (T ⧸ Q))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let v : T →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q)
  refine ⟨v, AlgHom.ext fun r ↦ ?_⟩
  have hmem : r - algebraMap ℂ R (u r) ∈ RingHom.ker u.toRingHom := by
    change u (r - algebraMap ℂ R (u r)) = 0
    rw [map_sub, u.commutes]
    exact sub_self _
  rw [← hQR] at hmem
  have hzero : Ideal.Quotient.mk Q (algebraMap R T r -
      algebraMap ℂ T (u r)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply ℂ R T] using hmem
  have heq : Ideal.Quotient.mk Q (algebraMap R T r) =
      algebraMap ℂ (T ⧸ Q) (u r) := by
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  change e.symm (Ideal.Quotient.mk Q (algebraMap R T r)) = u r
  rw [heq]
  exact e.symm.commutes (u r)

/-- A finite algebra has finitely many complex points above each fixed base point.
Source: finiteness of the prime-spectrum fibers of a finite algebra. -/
theorem gaga24_finite_restriction_fiber
    (R T : Type) [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    [Algebra R T] [IsScalarTower ℂ R T] [Module.Finite R T]
    (u : R →ₐ[ℂ] ℂ) :
    {v : T →ₐ[ℂ] ℂ | v.comp (IsScalarTower.toAlgHom ℂ R T) = u}.Finite := by
  let k : (T →ₐ[ℂ] ℂ) → PrimeSpectrum T :=
    fun v ↦ ⟨RingHom.ker v.toRingHom, RingHom.ker_isPrime v.toRingHom⟩
  have hk : Function.Injective k := by
    intro v w h
    apply AlgHom.ext
    intro b
    have hker : RingHom.ker v.toRingHom = RingHom.ker w.toRingHom :=
      congrArg PrimeSpectrum.asIdeal h
    have hmem : b - algebraMap ℂ T (v b) ∈ RingHom.ker v.toRingHom := by
      change v (b - algebraMap ℂ T (v b)) = 0
      rw [map_sub, v.commutes]
      exact sub_self _
    rw [hker] at hmem
    change w (b - algebraMap ℂ T (v b)) = 0 at hmem
    rw [map_sub, w.commutes] at hmem
    exact (sub_eq_zero.mp hmem).symm
  let P : PrimeSpectrum R := ⟨RingHom.ker u.toRingHom, RingHom.ker_isPrime u.toRingHom⟩
  apply ((Algebra.QuasiFinite.finite_comap_preimage_singleton (S := T) P).preimage hk.injOn).subset
  intro v hv
  change PrimeSpectrum.comap (algebraMap R T) (k v) = P
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R T) (RingHom.ker v.toRingHom) = RingHom.ker u.toRingHom
  exact congrArg (fun f : R →ₐ[ℂ] ℂ ↦ RingHom.ker f.toRingHom) hv

/-- One algebra element distinguishes a chosen complex point from every other point
in a finite set.
Source: a vector space over an infinite field is not a finite union of proper subspaces. -/
theorem gaga24_separate_finite_points
    (T : Type) [CommRing T] [Algebra ℂ T]
    (S : Set (T →ₐ[ℂ] ℂ)) (hS : S.Finite) (u : T →ₐ[ℂ] ℂ) :
    ∃ b : T, ∀ v ∈ S, v b = u b → v = u := by
  classical
  let F := S \ {u}
  have hF : F.Finite := hS.subset sdiff_subset
  letI : Fintype F := hF.fintype
  obtain ⟨b, hb⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun v : F ↦ v.val.toLinearMap - u.toLinearMap) (fun v ↦ by
      by_contra! h
      have heq : v.val = u := AlgHom.ext fun t ↦ sub_eq_zero.mp (h t)
      exact v.property.2 (Set.mem_singleton_iff.mpr heq))
  refine ⟨b, fun v hv heq ↦ ?_⟩
  by_contra hne
  exact hb ⟨v, hv, hne⟩ (sub_eq_zero.mpr heq)

/-- Closure can be lifted through a closed map at any point with a singleton fiber.
Source: closed maps send the closure of a set onto a set containing the closure of its image. -/
theorem gaga24_mem_closure_of_singleton_fiber
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsClosedMap f) (x : A)
    (hx : ∀ y, f y = f x → y = x) {S : Set A}
    (h : f x ∈ closure (f '' S)) : x ∈ closure S := by
  obtain ⟨y, hy, he⟩ := hf.closure_image_subset S h
  exact hx y he ▸ hy

/-- Each specialized root of an integral element's minimal polynomial is realized
by a complex point of the finite-type algebra.
Source: the minimal-polynomial presentation and integral lying over. -/
theorem gaga24_minpoly_root_lift
    (R T : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing T] [IsDomain T] [Algebra ℂ R] [Algebra ℂ T]
    [Algebra R T] [IsScalarTower ℂ R T] [Algebra.IsIntegral R T]
    [Module.IsTorsionFree R T] [Algebra.FiniteType ℂ T]
    (b : T) (u : R →ₐ[ℂ] ℂ) (w : ℂ)
    (hw : (minpoly R b).eval₂ u.toRingHom w = 0) :
    ∃ v : T →ₐ[ℂ] ℂ, v.comp (IsScalarTower.toAlgHom ℂ R T) = u ∧ v b = w := by
  let S := Algebra.adjoin R ({b} : Set T)
  let e := (minpoly.equivAdjoin (Algebra.IsIntegral.isIntegral (R := R) b)).restrictScalars ℂ
  let l := AdjoinRoot.liftAlgHom (minpoly R b) u w hw
  let a : S →ₐ[ℂ] ℂ := l.comp e.symm.toAlgHom
  letI : Algebra.IsIntegral S T :=
    ⟨fun t ↦ (Algebra.IsIntegral.isIntegral (R := R) t).tower_top⟩
  obtain ⟨v, hv⟩ := gaga24_integral_restriction_surjective S T Subtype.val_injective a
  have hval (s : S) : v s = a s := congrArg (fun f : S →ₐ[ℂ] ℂ ↦ f s) hv
  refine ⟨v, AlgHom.ext fun r ↦ ?_, ?_⟩
  · have h := hval (algebraMap R S r)
    change v (algebraMap R T r) = u r
    rw [show a (algebraMap R S r) = u r from ?_] at h
    · exact h
    change l (e.symm (algebraMap R S r)) = u r
    rw [show e.symm (algebraMap R S r) =
      algebraMap R (AdjoinRoot (minpoly R b)) r from
        (minpoly.equivAdjoin (Algebra.IsIntegral.isIntegral (R := R) b)).symm.commutes r]
    exact AdjoinRoot.liftAlgHom_of _ _ _ _ _
  · let s : S := ⟨b, Algebra.self_mem_adjoin_singleton R b⟩
    have hs : e (AdjoinRoot.root (minpoly R b)) = s := by
      change AdjoinRoot.Minpoly.toAdjoin R b (AdjoinRoot.root (minpoly R b)) = s
      simp only [AdjoinRoot.Minpoly.coe_toAdjoin, AdjoinRoot.liftAlgHom_root]
      rfl
    have h := hval s
    rw [show a s = w from ?_] at h
    · exact h
    change l (e.symm s) = w
    rw [← hs, e.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Roots of a monic polynomial over a complex polynomial ring can be approximated
over any base set accumulating at their base point.
Source: local constancy of zero count for monic analytic polynomial families. -/
theorem gaga24_polynomial_root_mem_closure {n : ℕ}
    (p : Polynomial (ComplexAlgHom.complexPolynomialRing n)) (hp : p.Monic)
    {B : Set (Fin n → ℂ)} {z : Fin n → ℂ} {w : ℂ}
    (hz : z ∈ closure B) (hw : p.eval₂ (MvPolynomial.aeval z).toRingHom w = 0) :
    (z, w) ∈ closure {y : (Fin n → ℂ) × ℂ |
      y.1 ∈ B ∧ p.eval₂ (MvPolynomial.aeval y.1).toRingHom y.2 = 0} := by
  let a : Fin p.natDegree → (Fin n → ℂ) → ℂ :=
    fun j z ↦ MvPolynomial.aeval z (p.coeff j)
  have he (y : (Fin n → ℂ) × ℂ) :
      p.eval₂ (MvPolynomial.aeval y.1).toRingHom y.2 =
      AnalyticDivisorAlgebraic4.monicInLast a y := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      Polynomial.coeff_natDegree, hp.leadingCoeff, map_one, one_mul]
    simp only [AnalyticDivisorAlgebraic4.monicInLast, a, Fin.sum_univ_eq_sum_range]
    change (∑ i ∈ Finset.range p.natDegree,
      (MvPolynomial.aeval y.1) (p.coeff i) * y.2 ^ i) + y.2 ^ p.natDegree =
      y.2 ^ p.natDegree + ∑ i : Fin p.natDegree,
        (MvPolynomial.aeval y.1) (p.coeff i) * y.2 ^ (i : ℕ)
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ (MvPolynomial.aeval y.1) (p.coeff i) * y.2 ^ i), add_comm]
  have hw' : AnalyticDivisorAlgebraic4.monicInLast a (z, w) = 0 :=
    (he (z, w)).symm.trans hw
  have hs : {y : (Fin n → ℂ) × ℂ |
      y.1 ∈ B ∧ p.eval₂ (MvPolynomial.aeval y.1).toRingHom y.2 = 0} =
      {y : (Fin n → ℂ) × ℂ |
        y.1 ∈ B ∧ AnalyticDivisorAlgebraic4.monicInLast a y = 0} := by
    ext y
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [he y]
  rw [hs]
  apply gaga24_root_mem_closure_over_base (a := a) (fun j ↦ ?_) hz hw'
  exact AnalyticAt.aeval_mvPolynomial
    (fun i ↦ (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z)
    (p.coeff j)

/-- Closure in polynomial coordinates lifts to every point of a finite integral domain.
Source: minimal-polynomial root approximation, lying over, and properness. -/
theorem gaga24_finite_projection_closure
    {n : ℕ} (T : Type) [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra (ComplexAlgHom.complexPolynomialRing n) T]
    [IsScalarTower ℂ (ComplexAlgHom.complexPolynomialRing n) T]
    [Module.Finite (ComplexAlgHom.complexPolynomialRing n) T]
    [Module.IsTorsionFree (ComplexAlgHom.complexPolynomialRing n) T]
    (x : T →ₐ[ℂ] ℂ) (B : Set (Fin n → ℂ))
    (hx : ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
      (ComplexAlgHom.etaleBaseAlgHom T x) ∈ closure B) :
    x ∈ closure ((fun v : T →ₐ[ℂ] ℂ ↦
      ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
        (ComplexAlgHom.etaleBaseAlgHom T v)) ⁻¹' B) := by
  let R := ComplexAlgHom.complexPolynomialRing n
  let e := ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
  let q := fun v : T →ₐ[ℂ] ℂ ↦ e (ComplexAlgHom.etaleBaseAlgHom T v)
  letI : Algebra.FiniteType ℂ T := Algebra.FiniteType.trans (R := ℂ) (S := R) (A := T) inferInstance inferInstance
  obtain ⟨b, hb⟩ := gaga24_separate_finite_points T
    {v | ComplexAlgHom.etaleBaseAlgHom T v = ComplexAlgHom.etaleBaseAlgHom T x}
    (gaga24_finite_restriction_fiber R T (ComplexAlgHom.etaleBaseAlgHom T x)) x
  let h := fun v : T →ₐ[ℂ] ℂ ↦ (q v, v b)
  have hproper : IsProperMap q := gaga24_integral_projection_proper T
  have hc : Continuous h :=
    hproper.continuous.prodMk (continuous_affineAlgebraHom_apply T b)
  have hh : IsClosedMap h :=
    (isProperMap_of_comp_of_t2 hc continuous_fst hproper).isClosedMap
  have hsingle : ∀ y, h y = h x → y = x := by
    intro y hy
    apply hb y
    · exact e.injective (congrArg Prod.fst hy)
    · exact congrArg Prod.snd hy
  apply gaga24_mem_closure_of_singleton_fiber hh x hsingle
  let p := minpoly R b
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
  have he (v : T →ₐ[ℂ] ℂ) :
      MvPolynomial.aeval (q v) = ComplexAlgHom.etaleBaseAlgHom T v :=
    e.symm_apply_apply _
  have hroot : p.eval₂ (MvPolynomial.aeval (q x)).toRingHom (x b) = 0 := by
    rw [he]
    have hz := minpoly.aeval R b
    rw [Polynomial.aeval_def] at hz
    have hv := congrArg x.toRingHom hz
    rw [Polynomial.hom_eval₂, map_zero] at hv
    exact hv
  have hcl := gaga24_polynomial_root_mem_closure p hp hx hroot
  apply closure_mono (s := {y : (Fin n → ℂ) × ℂ |
    y.1 ∈ B ∧ p.eval₂ (MvPolynomial.aeval y.1).toRingHom y.2 = 0}) ?_ hcl
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  obtain ⟨v, hv, hvb⟩ := gaga24_minpoly_root_lift R T b (MvPolynomial.aeval z) w hw
  have hvz : q v = z := by
    change e (ComplexAlgHom.etaleBaseAlgHom T v) = z
    rw [show ComplexAlgHom.etaleBaseAlgHom T v = MvPolynomial.aeval z from hv]
    exact e.apply_symm_apply z
  exact ⟨v, show q v ∈ B from hvz.symm ▸ hz, Prod.ext hvz hvb⟩

/-- A finite integral-domain polynomial projection is analytically open.
Source: root approximation at a separating integral element in each fiber. -/
theorem gaga24_finite_projection_open
    {n : ℕ} (T : Type) [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra (ComplexAlgHom.complexPolynomialRing n) T]
    [IsScalarTower ℂ (ComplexAlgHom.complexPolynomialRing n) T]
    [Module.Finite (ComplexAlgHom.complexPolynomialRing n) T]
    [Module.IsTorsionFree (ComplexAlgHom.complexPolynomialRing n) T] :
    IsOpenMap (fun v : T →ₐ[ℂ] ℂ ↦
      ComplexAlgHom.mvPolynomialAlgHomHomeomorph n
        (ComplexAlgHom.etaleBaseAlgHom T v)) := by
  let q := fun v : T →ₐ[ℂ] ℂ ↦
    ComplexAlgHom.mvPolynomialAlgHomHomeomorph n (ComplexAlgHom.etaleBaseAlgHom T v)
  intro O hO
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  intro z hz hzO
  obtain ⟨x, hxO, rfl⟩ := hzO
  have hc := gaga24_finite_projection_closure T x (q '' O)ᶜ hz
  have hsub : q ⁻¹' (q '' O)ᶜ ⊆ Oᶜ :=
    fun v hv hvO ↦ hv ⟨v, hvO, rfl⟩
  exact (hO.isClosed_compl.closure_subset (closure_mono hsub hc)) hxO

end HodgeLean.Foundations.AnalyticDivisorAlgebraic24
