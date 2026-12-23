module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneLattice
public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools
public import HodgeLean.Foundations.Library.Families.PointDerivationLift
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover

/-! # Proof of the section atlas over a marked uniformization (unit C1)

The section atlas of `MarkedUniformization.exists_sectionAtlas` is assembled from the charts
`chartDomain 𝔓 i` and lifts `chartLift 𝔓 i`: the domains are open and cover, the lifts are
analytic (regular functions are holomorphic, `f4_isHolFun_evaluate`, read through
`MarkedUniformization.holomorphic_iff`), their `i`-th entry is `1`, and on overlaps they differ by
the coordinate ratio (the cocycle of the frames `σ i`, `affineCover_cocycle_of_isFrameOn`). The
derivative of a lift is injective by three steps: `u.cover` is open (`isOpenMap_cover_aux`, I1: a
compact closed fundamental domain surjects onto the Hausdorff `X(ℂ)`), local linear coordinates
descend to holomorphic functions on `X` (`exists_isHolFun_comp_cover_eq_aux`, I2: `u.cover` is
injective on a small ball by discreteness of `Λu`), and holomorphic functions on `X` factor
through the chart lift (`exists_analyticAt_comp_chartLift_aux`, I3: the chart ratios of
`chartOpen 𝔓 i`, with equations for their vanishing ideal, form an admissible chart of the
analytification, since the ratios generate the chart ring of `D₊(xᵢ)`, which surjects onto the
sections of the closed subscheme).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.PointDerivationLift
open scoped TensorProduct Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace MarkedUniformization

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The cover identifies two points differing by a lattice vector. -/
private theorem cover_add_lattice (u : MarkedUniformization X)
    (w : b5_V (Fin u.rank → ℤ) u.filtration) (l : Fin u.rank → ℤ) :
    u.cover (w + b5_lattice (Fin u.rank → ℤ) u.filtration l) = u.cover w :=
  ((u.fibres w _).2 ⟨l, rfl⟩).symm

/-- A complex point of `ℙᴺ` in the chart `D₊(xᵢ)` is recovered from the evaluation of the chart
ring at it (the argument of `bh8_projective_chart_evaluation_recovers_point`, over `ℂ`). -/
private theorem spec_map_evaluation_awayι {N : ℕ} (i : Fin (N + 1))
    (q : Spec ↧ℂ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hq : q (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) :
    Spec.map (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        (MvPolynomial.X i) ≫
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).presheaf.germ _ _ hq ≫
      Scheme.stalkClosedPointTo q) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)
        (ProjSpace.X_mem_one ℂ N i) one_pos = q := by
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    ← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
      _ hq]
  change Spec.map (Scheme.stalkClosedPointTo q) ≫
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
      (MvPolynomial.X i)).fromSpecStalkOfMem _ hq ≫
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)
      (ProjSpace.X_mem_one ℂ N i) one_pos).hom ≫ _ = q
  simp only [Proj.awayι, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk q

/-- At a complex point of the chart `D₊(xᵢ)` of `ℙᴺ`, the chart section of a scalar `c` takes the
value `c`. -/
private theorem evaluate_awayToSection_algebraMap {N : ℕ} (i : Fin (N + 1))
    (p : ComplexPoint (Over.mk (ProjSpace.π ℂ N)))
    (hp : p ∈ Point.overOpen
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)))
    (c : ℂ) :
    Point.evaluate
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
      (Proj.awayToSection _ (MvPolynomial.X i)
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) c)) p = c := by
  have hq : p.left (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i) := hp
  have hcomp : CommRingCat.ofHom (algebraMap ℂ (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))) ≫
      Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i) ≫
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).presheaf.germ _ _ hq ≫
          Scheme.stalkClosedPointTo p.left = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, ← ProjSpace.awayι_comp_π, ← Category.assoc,
      spec_map_evaluation_awayι i p.left hq]
    exact Over.w p
  have h := ConcreteCategory.congr_hom hcomp c
  rw [← Point.evaluationHom_apply _ ⟨p, hp⟩]
  exact h

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- At a complex point of `chartOpen 𝔓 i`, the pulled-back chart section of a scalar `c` takes the
value `c`. -/
private theorem evaluate_chartSection_algebraMap {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) {y : ComplexPoint X}
    (hy : y ∈ Point.overOpen (chartOpen 𝔓 i)) (c : ℂ) :
    Point.evaluate (chartOpen 𝔓 i)
      (𝔓.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X i)
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) c))) y = c := by
  let Φ : X ⟶ Over.mk (ProjSpace.π ℂ N) := Over.homMk 𝔓.toProj 𝔓.toProj_π
  have h := Point.evaluate_map Φ _ (Proj.awayToSection _ (MvPolynomial.X i)
    (algebraMap ℂ (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) c)) y
  exact h.symm.trans (evaluate_awayToSection_algebraMap i (Point.map Φ y) hy c)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- The chart open `chartOpen 𝔓 i` is affine. -/
private theorem isAffineOpen_chartOpen {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1)) :
    IsAffineOpen (chartOpen 𝔓 i) :=
  (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ N i) one_pos).preimage 𝔓.toProj

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- Every regular function on `chartOpen 𝔓 i` is, at its complex points, a polynomial in the chart
ratios: the chart ring of `D₊(xᵢ)` is generated by the ratios (`ProjSpace.adjoin_range_ratio`) and
surjects onto the sections of the closed subscheme (`Scheme.Hom.app_surjective`). -/
private theorem chart_generates {M : X.left.Modules} {N : ℕ} (𝔓 : M.ProjPresentation X.hom N)
    [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1)) (s : Γ(X.left, chartOpen 𝔓 i)) :
    ∃ p : MvPolynomial (Fin (N + 1)) ℂ, ∀ y ∈ Point.overOpen (chartOpen 𝔓 i),
      Point.evaluate (chartOpen 𝔓 i) s y =
        MvPolynomial.eval (fun k ↦ Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i k) y) p := by
  have hD : IsAffineOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
      (MvPolynomial.X i)) := Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ N i) one_pos
  obtain ⟨t, rfl⟩ := 𝔓.toProj.app_surjective _ hD s
  obtain ⟨a, rfl⟩ : ∃ a, Proj.awayToSection _ (MvPolynomial.X i) a = t := by
    let e := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
      (MvPolynomial.X i) (ProjSpace.X_mem_one ℂ N i) one_pos
    exact ⟨e.inv t, ConcreteCategory.congr_hom e.inv_hom_id t⟩
  have ha : a ∈ (MvPolynomial.aeval (R := ℂ) (ProjSpace.ratio ℂ N i)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, ProjSpace.adjoin_range_ratio]
    trivial
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp ha
  refine ⟨p, fun y hy ↦ ?_⟩
  let ψ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
      (MvPolynomial.X i) →ₐ[ℂ] ℂ :=
    { toRingHom := (Point.evaluationHom (chartOpen 𝔓 i) ⟨y, hy⟩).hom.comp
        ((𝔓.toProj.app (Proj.basicOpen _ (MvPolynomial.X i))).hom.comp
          (Proj.awayToSection _ (MvPolynomial.X i)).hom)
      commutes' := fun c ↦ by
        change Point.evaluationHom (chartOpen 𝔓 i) ⟨y, hy⟩
          (𝔓.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X i)
            (algebraMap ℂ (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) c))) = c
        rw [Point.evaluationHom_apply]
        exact evaluate_chartSection_algebraMap 𝔓 i hy c }
  have hψ : ∀ b, ψ b = Point.evaluate (chartOpen 𝔓 i)
      (𝔓.toProj.app _ (Proj.awayToSection _ (MvPolynomial.X i) b)) y := fun b ↦
    Point.evaluationHom_apply (chartOpen 𝔓 i) ⟨y, hy⟩ _
  rw [← hψ, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  exact congrArg (fun v ↦ MvPolynomial.eval v p)
    (funext fun k ↦ hψ (ProjSpace.ratio ℂ N i k))

/-- The chart ratios of `chartOpen 𝔓 i`, with equations generating their vanishing ideal, form an
admissible algebraic chart of `X`. -/
private theorem exists_isAdmissible_chart {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1)) :
    ∃ (k : ℕ) (eqn : Fin k → MvPolynomial (Fin (N + 1)) ℂ),
      (HodgeLean.Foundations.Analytic.f4_RawChart.mk ⟨chartOpen 𝔓 i, isAffineOpen_chartOpen 𝔓 i⟩
        (N + 1) (chartRatio 𝔓 i) k eqn).IsAdmissible := by
  let I : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    { carrier := {p | ∀ z : ComplexPoint X, z ∈ Point.overOpen (chartOpen 𝔓 i) →
          MvPolynomial.eval (fun a ↦ Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i a) z) p = 0}
      zero_mem' := fun _ _ ↦ map_zero _
      add_mem' := fun hp hq z hz ↦ by rw [map_add, hp z hz, hq z hz, add_zero]
      smul_mem' := fun p q hq z hz ↦ by rw [smul_eq_mul, map_mul, hq z hz, mul_zero] }
  obtain ⟨k, eqn, heqn⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  let r : HodgeLean.Foundations.Analytic.f4_RawChart X :=
    ⟨⟨chartOpen 𝔓 i, isAffineOpen_chartOpen 𝔓 i⟩, N + 1, chartRatio 𝔓 i, k, eqn⟩
  have hgen : r.Generates := fun s ↦ chart_generates 𝔓 i s
  have hpres : r.IsPresentation := ⟨hgen, fun p ↦ by
    change p ∈ I ↔ p ∈ Ideal.span (Set.range eqn)
    rw [← heqn]⟩
  exact ⟨k, eqn, hgen, HodgeLean.Foundations.Analytic.f4_isEmbedding_of_generates r hgen,
    HodgeLean.Foundations.Analytic.f4_image_eq_of_isPresentation r hpres⟩

/-- **The cover is open (step I1).** `u.cover` is an open map: `Λu` is a full lattice (D1), so a
compact set (the closed fundamental parallelotope) surjects onto `X(ℂ)`; the complement of the image
of an open `O` is the image of the closed lattice-invariant complement of `O + Λu`, i.e. of its
compact part, hence closed in the Hausdorff space `X(ℂ)`. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text); Bourbaki, *General
Topology*, I §9.4 (a continuous bijection from a compact space onto a Hausdorff space is a
homeomorphism; citation not checked against the text). -/
theorem isOpenMap_cover_aux (u : MarkedUniformization X) : IsOpenMap u.cover := by
  have : T2Space (ComplexPoint X) := HodgeLean.Foundations.Analytic.f4_t2Space X
  obtain ⟨c, hc⟩ := exists_basis_lattice_eq_span u
  intro O hO
  let S : Set (b5_V (Fin u.rank → ℤ) u.filtration) :=
    ⋃ l : Fin u.rank → ℤ, (fun v ↦ v + b5_lattice (Fin u.rank → ℤ) u.filtration l) ⁻¹' O
  have hS : IsOpen S := isOpen_iUnion fun l ↦ hO.preimage (continuous_id.add continuous_const)
  have hK : IsCompact (closure (ZSpan.fundamentalDomain c)) :=
    (ZSpan.fundamentalDomain_isBounded c).isCompact_closure
  have key : (u.cover '' O)ᶜ = u.cover '' (closure (ZSpan.fundamentalDomain c) ∩ Sᶜ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := u.surjective_cover x
      have hfl : ((ZSpan.floor c v : _) : b5_V (Fin u.rank → ℤ) u.filtration) ∈ u.lattice := by
        rw [hc]
        exact (ZSpan.floor c v).2
      obtain ⟨l, hl⟩ := LinearMap.mem_range.mp hfl
      have hv : v = ZSpan.fract c v + b5_lattice (Fin u.rank → ℤ) u.filtration l := by
        rw [hl, ZSpan.fract_apply, sub_add_cancel]
      have hcov : u.cover (ZSpan.fract c v) = u.cover v := (u.fibres _ _).2 ⟨l, hv⟩
      refine ⟨ZSpan.fract c v,
        ⟨subset_closure (ZSpan.fract_mem_fundamentalDomain c v), fun hS' ↦ ?_⟩, hcov⟩
      obtain ⟨l', hl'⟩ := Set.mem_iUnion.mp hS'
      exact hx ⟨_, hl', (u.cover_add_lattice _ l').trans hcov⟩
    · rintro ⟨f, ⟨-, hfS⟩, rfl⟩ hx
      obtain ⟨o, ho, hof⟩ := hx
      obtain ⟨l, hl⟩ := (u.fibres f o).1 hof.symm
      refine hfS (Set.mem_iUnion.mpr ⟨l, ?_⟩)
      show f + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ O
      rw [← hl]
      exact ho
  rw [← isClosed_compl_iff, key]
  exact ((hK.inter_right hS.isClosed_compl).image u.continuous_cover).isClosed

/-- **Local linear coordinates descend (step I2).** If `u.cover` is open, every complex-linear
functional `φ` on the cover agrees near any point `z` with the pullback along `u.cover` of a
holomorphic function on an open neighbourhood of `u.cover z`: `u.cover` is injective near `z`
modulo `Λu` (discreteness, D1), and the lattice-invariant extension of `φ` over the translates of a
small ball, whose image is open, is holomorphic by `u.holomorphic_iff`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (the uniformization is
a local biholomorphism; citation not checked against the text). -/
theorem exists_isHolFun_comp_cover_eq_aux (u : MarkedUniformization X) (hopen : IsOpenMap u.cover)
    (z : b5_V (Fin u.rank → ℤ) u.filtration)
    (φ : b5_V (Fin u.rank → ℤ) u.filtration →L[ℂ] ℂ) :
    ∃ (W : Opens (ComplexPoint X)) (g : ComplexPoint X → ℂ), u.cover z ∈ W ∧
      (HodgeLean.Foundations.Analytic.f4_analytification X).IsHolFun (fun x : W ↦ g x) ∧
      ∀ᶠ w in 𝓝 z, g (u.cover w) = φ w := by
  classical
  obtain ⟨t, ht, ht0⟩ := isOpen_induced_iff.mp
    (discreteTopology_iff_isOpen_singleton_zero.mp (discreteTopology_lattice u))
  have h0t : (0 : b5_V (Fin u.rank → ℤ) u.filtration) ∈ t := by
    have h0 : (0 : u.lattice) ∈ (Subtype.val ⁻¹' t : Set u.lattice) := by
      rw [ht0]
      exact Set.mem_singleton _
    exact h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht 0 h0t
  have hinj : ∀ a ∈ Metric.ball z (ε / 2), ∀ b ∈ Metric.ball z (ε / 2),
      u.cover a = u.cover b → a = b := by
    intro a ha b hb hab
    obtain ⟨l, hl⟩ := (u.fibres a b).1 hab
    have hlab : b5_lattice (Fin u.rank → ℤ) u.filtration l = b - a := by
      rw [hl, add_sub_cancel_left]
    have hlt : b5_lattice (Fin u.rank → ℤ) u.filtration l ∈
        Metric.ball (0 : b5_V (Fin u.rank → ℤ) u.filtration) ε := by
      rw [Metric.mem_ball, dist_zero_right, hlab, ← dist_eq_norm]
      calc dist b a ≤ dist b z + dist a z := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hb ha
        _ = ε := add_halves ε
    have hmem : b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ t := hball hlt
    have h1 : u.latticePoint l ∈ (Subtype.val ⁻¹' t : Set u.lattice) := hmem
    rw [ht0] at h1
    have h2 : b5_lattice (Fin u.rank → ℤ) u.filtration l = 0 :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp h1)
    rw [hl, h2, add_zero]
  let W : Opens (ComplexPoint X) := ⟨u.cover '' Metric.ball z (ε / 2), hopen _ Metric.isOpen_ball⟩
  let g : ComplexPoint X → ℂ := fun x ↦
    if h : ∃ b ∈ Metric.ball z (ε / 2), u.cover b = x then φ h.choose else 0
  have hg : ∀ b ∈ Metric.ball z (ε / 2), g (u.cover b) = φ b := by
    intro b hb
    have h : ∃ b' ∈ Metric.ball z (ε / 2), u.cover b' = u.cover b := ⟨b, hb, rfl⟩
    have hgb : g (u.cover b) = φ h.choose := dite_eq_left h
    rw [hgb]
    exact congrArg φ (hinj _ h.choose_spec.1 b hb h.choose_spec.2)
  refine ⟨W, g, show u.cover z ∈ u.cover '' Metric.ball z (ε / 2) from
    ⟨z, Metric.mem_ball_self (half_pos hε), rfl⟩, ?_, ?_⟩
  · refine (u.holomorphic_iff W (fun x : W ↦ g x)).2 ⟨fun w ↦ g (u.cover w), ?_, fun _ ↦ rfl⟩
    intro w hw
    have hw' : u.cover w ∈ u.cover '' Metric.ball z (ε / 2) := hw
    obtain ⟨b, hb, hbw⟩ := hw'
    obtain ⟨l, hl⟩ := (u.fibres b w).1 hbw
    have hopen' : IsOpen ((fun w' ↦ w' - b5_lattice (Fin u.rank → ℤ) u.filtration l) ⁻¹'
        Metric.ball z (ε / 2)) :=
      Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)
    have hwmem : w ∈ (fun w' ↦ w' - b5_lattice (Fin u.rank → ℤ) u.filtration l) ⁻¹'
        Metric.ball z (ε / 2) := by
      show w - b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ Metric.ball z (ε / 2)
      rw [hl, add_sub_cancel_right]
      exact hb
    have hev : (fun w' ↦ g (u.cover w')) =ᶠ[𝓝 w]
        fun w' ↦ φ (w' - b5_lattice (Fin u.rank → ℤ) u.filtration l) := by
      filter_upwards [hopen'.mem_nhds hwmem] with w' hw''
      show g (u.cover w') = φ (w' - b5_lattice (Fin u.rank → ℤ) u.filtration l)
      have hc : u.cover w' = u.cover (w' - b5_lattice (Fin u.rank → ℤ) u.filtration l) := by
        have h3 := u.cover_add_lattice (w' - b5_lattice (Fin u.rank → ℤ) u.filtration l) l
        rw [sub_add_cancel] at h3
        exact h3
      rw [hc]
      exact hg _ hw''
    have hd : DifferentiableAt ℂ
        (fun w' ↦ φ (w' - b5_lattice (Fin u.rank → ℤ) u.filtration l)) w :=
      φ.differentiableAt.comp w (differentiableAt_id.sub_const _)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hε))] with w hw
    exact hg w hw

/-- **Holomorphic functions factor through the chart lift (step I3).** Near a point of the cover over
the chart `chartOpen 𝔓 i` of a closed immersion by sections, the pullback of a holomorphic function
on `X` is an analytic function of the affine chart coordinates `chartLift 𝔓 i`: the closed embedding
`X → ℙᴺ` makes `X(ℂ)` near the point a complex submanifold of the affine chart, whose holomorphic
functions are locally restrictions of holomorphic functions of the ambient coordinates. Source:
Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 0 §2 (submanifolds and their local
coordinates; citation not checked against the text); Serre, GAGA (1956), §2 (citation not checked
against the text). -/
theorem exists_analyticAt_comp_chartLift_aux (u : MarkedUniformization X) {M : X.left.Modules}
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.chartDomain 𝔓 i)
    (W : Opens (ComplexPoint X)) (g : ComplexPoint X → ℂ) (hzW : u.cover z ∈ W)
    (hg : (HodgeLean.Foundations.Analytic.f4_analytification X).IsHolFun (fun x : W ↦ g x)) :
    ∃ G : (Fin (N + 1) → ℂ) → ℂ, AnalyticAt ℂ G (u.chartLift 𝔓 i z) ∧
      ∀ᶠ w in 𝓝 z, g (u.cover w) = G (u.chartLift 𝔓 i w) := by
  obtain ⟨k, eqn, hr⟩ := exists_isAdmissible_chart 𝔓 i
  let j : (HodgeLean.Foundations.Analytic.f4_analytification X).atlas.ι :=
    (⟨_, hr⟩ : HodgeLean.Foundations.Analytic.f4_AdmChart X)
  have hzU : u.cover z ∈ Point.overOpen (chartOpen 𝔓 i) := hz
  obtain ⟨O, hO, hzO, G, hG, hGg⟩ := hg ⟨u.cover z, hzW⟩ j hzU
  refine ⟨G, hG, ?_⟩
  have hopen : IsOpen (u.cover ⁻¹'
      ((W : Set (ComplexPoint X)) ∩ O ∩ Point.overOpen (chartOpen 𝔓 i))) :=
    ((W.isOpen.inter hO).inter (Point.isOpen_overOpen _)).preimage u.continuous_cover
  filter_upwards [hopen.mem_nhds (show u.cover z ∈
    (W : Set (ComplexPoint X)) ∩ O ∩ Point.overOpen (chartOpen 𝔓 i) from ⟨⟨hzW, hzO⟩, hzU⟩)]
    with w hw
  exact hGg ⟨u.cover w, hw.1.1⟩ ⟨hw.1.2, hw.2⟩

/-- The chart domains are open. -/
private theorem isOpen_chartDomain (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) : IsOpen (u.chartDomain 𝔓 i) :=
  (Point.isOpen_overOpen _).preimage u.continuous_cover

/-- Every point of the cover lies in some chart domain. -/
private theorem exists_mem_chartDomain (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (p : b5_V (Fin u.rank → ℤ) u.filtration) :
    ∃ i, p ∈ u.chartDomain 𝔓 i := by
  have h : 𝔓.toProj (u.cover p).underlying ∈
      (⊤ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens) := trivial
  rw [← (ProjSpace.stdCover ℂ N).iSup_eq_top] at h
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨j.down, hj⟩

/-- Each entry of a chart lift is analytic on its domain. -/
private theorem analyticOnNhd_chartLift_apply (u : MarkedUniformization X) {M : X.left.Modules}
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) (i k : Fin (N + 1)) :
    AnalyticOnNhd ℂ (fun z ↦ u.chartLift 𝔓 i z k) (u.chartDomain 𝔓 i) := by
  let O : Opens (ComplexPoint X) := ⟨Point.overOpen (chartOpen 𝔓 i), Point.isOpen_overOpen _⟩
  have h1 := HodgeLean.Foundations.Analytic.f4_isHolFun_evaluate X (chartOpen 𝔓 i) (chartRatio 𝔓 i k)
  have h2 := (u.holomorphic_iff O
    (fun x : O ↦ Point.evaluate (chartOpen 𝔓 i) (chartRatio 𝔓 i k) (x : ComplexPoint X))).1 h1
  obtain ⟨G, hG, hval⟩ := h2
  have hopen := u.isOpen_chartDomain 𝔓 i
  exact (AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn hopen hG).congr hopen
    (fun z hz ↦ (hval ⟨z, hz⟩).symm)

/-- A chart lift is analytic on its domain. -/
private theorem analyticOnNhd_chartLift (u : MarkedUniformization X) {M : X.left.Modules}
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) :
    AnalyticOnNhd ℂ (u.chartLift 𝔓 i) (u.chartDomain 𝔓 i) :=
  AnalyticOnNhd.pi (f := fun k z ↦ u.chartLift 𝔓 i z k)
    (fun k ↦ u.analyticOnNhd_chartLift_apply 𝔓 i k)

/-- **The chart lifts are immersive.** The derivative of a chart lift is injective: a linear
coordinate that is nonzero on a kernel direction would factor through the lift (steps I2 and I3).
Source: Griffiths–Harris, *Principles of Algebraic Geometry* (1978), Ch. 0 §2 (citation not checked
against the text). -/
theorem chartLift_fderiv_injective_aux (u : MarkedUniformization X) {M : X.left.Modules}
    {N : ℕ} (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.chartDomain 𝔓 i) :
    Function.Injective (fderiv ℂ (u.chartLift 𝔓 i) z) := by
  have hker : ∀ v, fderiv ℂ (u.chartLift 𝔓 i) z v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    let φ : b5_V (Fin u.rank → ℤ) u.filtration →L[ℂ] ℂ := ContinuousLinearMap.proj j
    obtain ⟨W, g, hzW, hg, hgφ⟩ := u.exists_isHolFun_comp_cover_eq_aux u.isOpenMap_cover_aux z φ
    obtain ⟨G, hG, hgG⟩ := u.exists_analyticAt_comp_chartLift_aux 𝔓 i z hz W g hzW hg
    have heq : (fun w ↦ φ w) =ᶠ[𝓝 z] fun w ↦ G (u.chartLift 𝔓 i w) := by
      filter_upwards [hgφ, hgG] with w h1 h2
      rw [← h1, h2]
    have hdiff : DifferentiableAt ℂ (u.chartLift 𝔓 i) z :=
      (u.analyticOnNhd_chartLift 𝔓 i z hz).differentiableAt
    have hd : fderiv ℂ (fun w ↦ φ w) z v = fderiv ℂ (fun w ↦ G (u.chartLift 𝔓 i w)) z v := by
      rw [heq.fderiv_eq]
    rw [ContinuousLinearMap.fderiv, fderiv_comp' z hG.differentiableAt hdiff,
      ContinuousLinearMap.comp_apply, hv, map_zero] at hd
    exact hj hd
  intro v₁ v₂ h
  have h0 := hker (v₁ - v₂) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp h0

/-- The `i`-th entry of the `i`-th chart lift is `1`. -/
private theorem chartLift_self (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) {z : b5_V (Fin u.rank → ℤ) u.filtration}
    (hz : z ∈ u.chartDomain 𝔓 i) : u.chartLift 𝔓 i z i = 1 := by
  simp only [chartLift, chartRatio, ProjSpace.ratio_self, map_one]
  exact evaluate_one hz

/-- A chart lift does not vanish on its domain. -/
private theorem chartLift_ne_zero (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (i : Fin (N + 1)) {z : b5_V (Fin u.rank → ℤ) u.filtration}
    (hz : z ∈ u.chartDomain 𝔓 i) : u.chartLift 𝔓 i z ≠ 0 := fun h ↦ by
  have h1 := congrFun h i
  rw [u.chartLift_self 𝔓 i hz] at h1
  exact one_ne_zero h1

/-- On the overlap of two chart domains the lifts differ by a coordinate ratio. -/
private theorem chartLift_cocycle (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) (a b : Fin (N + 1)) {w : b5_V (Fin u.rank → ℤ) u.filtration}
    (ha : w ∈ u.chartDomain 𝔓 a) (hb : w ∈ u.chartDomain 𝔓 b) :
    u.chartLift 𝔓 b w = u.chartLift 𝔓 b w a • u.chartLift 𝔓 a w := by
  obtain ⟨-, hco⟩ := RelativeAmpleCocycle.affineCover_cocycle_of_isFrameOn (q := N + 1) (E := M)
    (fun i ↦ chartOpen 𝔓 i) 𝔓.σ (fun i j ↦ chartRatio 𝔓 i j)
    (fun i ↦ fun ⦃W⦄ _ hWV ↦ 𝔓.frame i W hWV) (fun i j ↦ (𝔓.app_ratio_smul i j).symm)
  funext k
  have hx : u.cover w ∈ Point.overOpen (chartOpen 𝔓 b ⊓ chartOpen 𝔓 a) := ⟨hb, ha⟩
  change Point.evaluate (chartOpen 𝔓 b) (chartRatio 𝔓 b k) (u.cover w) =
    Point.evaluate (chartOpen 𝔓 b) (chartRatio 𝔓 b a) (u.cover w) *
      Point.evaluate (chartOpen 𝔓 a) (chartRatio 𝔓 a k) (u.cover w)
  rw [Point.evaluate_res (inf_le_left : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 b)
      (chartRatio 𝔓 b k) _ hx,
    Point.evaluate_res (inf_le_left : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 b)
      (chartRatio 𝔓 b a) _ hx,
    Point.evaluate_res (inf_le_right : chartOpen 𝔓 b ⊓ chartOpen 𝔓 a ≤ chartOpen 𝔓 a)
      (chartRatio 𝔓 a k) _ hx, ← evaluate_mul hx]
  exact congrArg (fun t ↦ Point.evaluate _ t (u.cover w)) (hco b a k)

/-- The derivative of a chart lift has no radial direction. -/
private theorem chartLift_immersion (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] (i : Fin (N + 1))
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (hz : z ∈ u.chartDomain 𝔓 i)
    (v : b5_V (Fin u.rank → ℤ) u.filtration) (c : ℂ)
    (h : fderiv ℂ (u.chartLift 𝔓 i) z v = c • u.chartLift 𝔓 i z) : v = 0 := by
  have hdiff : DifferentiableAt ℂ (u.chartLift 𝔓 i) z :=
    (u.analyticOnNhd_chartLift 𝔓 i z hz).differentiableAt
  have hconst : (fun w ↦ u.chartLift 𝔓 i w i) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
    Filter.eventually_of_mem ((u.isOpen_chartDomain 𝔓 i).mem_nhds hz)
      fun w hw ↦ u.chartLift_self 𝔓 i hw
  have hcomp : fderiv ℂ (u.chartLift 𝔓 i) z v i = 0 := by
    have h1 := congrArg (fun L : _ →L[ℂ] ℂ ↦ L v) (fderiv_apply hdiff i)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.proj_apply] at h1
    rw [← h1, hconst.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  have hc : c = 0 := by
    have h2 := congrFun h i
    rw [hcomp, Pi.smul_apply, u.chartLift_self 𝔓 i hz, smul_eq_mul, mul_one] at h2
    exact h2.symm
  rw [hc, zero_smul] at h
  exact u.chartLift_fderiv_injective_aux 𝔓 i z hz (h.trans (map_zero _).symm)

theorem exists_sectionAtlas_aux (u : MarkedUniformization X) {M : X.left.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation X.hom N) [IsClosedImmersion 𝔓.toProj] :
    ∃ (A : bh8_ProjectiveAtlas u.dim u.lattice)
      (i : b5_V (Fin u.rank → ℤ) u.filtration → Fin (N + 1)), u.IsSectionAtlas 𝔓 A i := by
  choose i hi using u.exists_mem_chartDomain 𝔓
  refine ⟨{
    N := N
    U := fun p ↦ u.chartDomain 𝔓 (i p)
    s := fun p ↦ u.chartLift 𝔓 (i p)
    open_U := fun p ↦ u.isOpen_chartDomain 𝔓 (i p)
    anchor := hi
    analytic := fun p ↦ u.analyticOnNhd_chartLift 𝔓 (i p)
    nonzero := fun p _ hz ↦ u.chartLift_ne_zero 𝔓 (i p) hz
    immersion := fun p _ hz v c h ↦ u.chartLift_immersion 𝔓 (i p) hz v c h
    transition := fun l p q z hz hzl ↦ ?_ }, i, ⟨rfl, fun _ _ hz ↦ hz, fun _ _ _ _ ↦ rfl⟩⟩
  obtain ⟨l', hl'⟩ := LinearMap.mem_range.mp l.2
  have hcov : ∀ w, u.cover (w + (l : b5_V (Fin u.rank → ℤ) u.filtration)) = u.cover w :=
    fun w ↦ ((u.fibres w _).2 ⟨l', by rw [hl']⟩).symm
  have hid : ∀ w, w ∈ u.chartDomain 𝔓 (i p) →
      w + (l : b5_V (Fin u.rank → ℤ) u.filtration) ∈ u.chartDomain 𝔓 (i q) →
      u.chartLift 𝔓 (i q) (w + l) = u.chartLift 𝔓 (i q) (w + l) (i p) • u.chartLift 𝔓 (i p) w := by
    intro w hw hwl
    have hwq : w ∈ u.chartDomain 𝔓 (i q) := by
      have h1 : u.cover (w + (l : b5_V (Fin u.rank → ℤ) u.filtration)) ∈
          Point.overOpen (chartOpen 𝔓 (i q)) := hwl
      rw [hcov w] at h1
      exact h1
    have hlift : u.chartLift 𝔓 (i q) (w + l) = u.chartLift 𝔓 (i q) w := by
      funext k
      simp only [chartLift, hcov]
    rw [hlift]
    exact u.chartLift_cocycle 𝔓 (i p) (i q) hw hwq
  refine ⟨fun w ↦ u.chartLift 𝔓 (i q) (w + l) (i p), ?_, ?_, ?_⟩
  · exact AnalyticAt.comp_of_eq (g := fun y ↦ u.chartLift 𝔓 (i q) y (i p))
      (f := fun w ↦ w + (l : b5_V (Fin u.rank → ℤ) u.filtration))
      (u.analyticOnNhd_chartLift_apply 𝔓 (i q) (i p) (z + l) hzl)
      (analyticAt_id.add analyticAt_const) rfl
  · intro h0
    apply u.chartLift_ne_zero 𝔓 (i q) hzl
    rw [hid z hz hzl]
    rw [show u.chartLift 𝔓 (i q) (z + l) (i p) = 0 from h0, zero_smul]
  · have hcont : Continuous fun w : b5_V (Fin u.rank → ℤ) u.filtration ↦
        w + (l : b5_V (Fin u.rank → ℤ) u.filtration) := continuous_id.add continuous_const
    have hopen : IsOpen (u.chartDomain 𝔓 (i p) ∩
        (fun w ↦ w + (l : b5_V (Fin u.rank → ℤ) u.filtration)) ⁻¹' u.chartDomain 𝔓 (i q)) :=
      (u.isOpen_chartDomain 𝔓 (i p)).inter ((u.isOpen_chartDomain 𝔓 (i q)).preimage hcont)
    have hmem : z ∈ u.chartDomain 𝔓 (i p) ∩
        (fun w ↦ w + (l : b5_V (Fin u.rank → ℤ) u.filtration)) ⁻¹' u.chartDomain 𝔓 (i q) :=
      ⟨hz, hzl⟩
    exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun w hw ↦ hid w hw.1 hw.2

end MarkedUniformization

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
