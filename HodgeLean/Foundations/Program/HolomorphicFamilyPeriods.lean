module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicFamilyPeriodsProofs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesBasic
public import HodgeLean.Foundations.Program.CurveJacobianAFiniteDim

/-! # Holomorphy of periods on flat cycles

Implication from a holomorphic family atlas of curves, a relative holomorphic `1`-form `θ` on it
(unit 3) and the period lattice local system of the family, built from covering-space moves that are
conjugates of product-chart walks (unit 2, `AtlasPeriodTransport`), to holomorphy in the base point
of the periods `b ↦ ∫_{s(b)} θ_b` over every flat section `s` of the complexified local system on a
simply connected open set: the last clause of `HasLocalHolomorphicPeriodForms`, in the general form.
Also the assembly of a local frame of relative forms from a pointwise extension input. Stated for
any family of compact connected curves over an open subset of a complex vector space; the G34
instance is `PrintedWindowPeriodForms`. The analytic core, the topological comparison, their local
assembly, the flat-section comparison and the analytic-to-holomorphic bridge have separate proofs
(`HolomorphicFamilyPeriodsProofs`); the assemblies below carry their own proofs. -/

public section

noncomputable section

open Filter Topology
open scoped Manifold ContDiff TensorProduct
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames
open HodgeLean.Foundations.Program.AtlasPeriodTransport
open HodgeLean.Foundations.Program.G34Native (GaloisCurveCover curvePeriodContinuation)

namespace HodgeLean.Foundations.Program.HolomorphicFamilyPeriods

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HolomorphicFamilyPeriodsProofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## 4a. Periods of a relative form along moved loops -/

/-- The chart segments of a moving loop give a finite integral formula for its period.
The integrands extend analytically in the complex base and segment variables at every point
of the central integration interval.
Source: `b63e_exists_chartCover`, `b63e_floorLoop_pathIntegral`, and
`b66m_moving_period_integrals` (checked against source, which implements the product-total
version of the segment formula). -/
theorem exists_moving_loop_integral_model [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) (θ : relForm A U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ (N : Set B) (Γ : ∀ b, b3_SmoothLoop ℂ (C b)) (n : ℕ)
      (Φ : Fin n → E × ℂ → ℂ),
      IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U ∧
      b6m_loopClass (C b₀) (Γ b₀) = b6m_loopClass (C b₀) γ ∧
      ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ) ∧
      (∀ i : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (Φ i) (β b₀, (s : ℂ))) ∧
      ∀ b ∈ N, b3_period ℂ (C b) (Γ b) (relFormAt θ b) =
        ∑ i : Fin n, ∫ s in (0 : ℝ)..1, Φ i (β b, (s : ℂ)) :=
  HolomorphicFamilyPeriodsProofs.exists_moving_loop_integral_model_aux A hβ hU θ hb₀ γ

example [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) (θ : relForm A U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ N : Set B, IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U := by
  obtain ⟨N, -, -, -, hN, hbN, hNU, -⟩ :=
    exists_moving_loop_integral_model A hβ hU θ hb₀ γ
  exact ⟨N, hN, hbN, hNU⟩

/-- **Analytic core (4a.1).** For a relative holomorphic form `θ` over an open `U` of a holomorphic
family atlas and a smooth loop `γ` on the fibre over `b₀ ∈ U`, there are an open `N ∋ b₀` inside `U`
and smooth loops `Γ b` on the fibres, with `Γ b₀` in the class of `γ`, moving continuously in the
total space over `N`, whose periods `∫_{Γ b} θ_b` are an analytic function of the base coordinate
`β b` near `β b₀`. (Cover `γ` by finitely many fibred charts; keep the fibre coordinates of the
pieces fixed and join them inside the charts; on each piece the period is a difference of values of
a primitive `F(t, z)` of `a(t, z) dz`, analytic in `(t, z)`, at points analytic in `t`.) Source:
Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1 (citation
not checked against the text); Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 2 §3,
periods of a family of curves (section level; citation not checked against the text); Voisin, *Hodge
Theory I*, §10.1.2, Theorem 10.9 (holomorphy of the period map; citation not checked against the
text); `b63e_fibre_period_analyticAt` (`PrymVariationFramesMoving.lean`), the same fact on the G32
product total. -/
theorem exists_analytic_moving_loops [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) (θ : relForm A U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ (N : Set B) (Γ : ∀ b, b3_SmoothLoop ℂ (C b)) (f : E → ℂ),
      IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U ∧ AnalyticAt ℂ f (β b₀) ∧
      b6m_loopClass (C b₀) (Γ b₀) = b6m_loopClass (C b₀) γ ∧
      ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ) ∧
      ∀ b ∈ N, b3_period ℂ (C b) (Γ b) (relFormAt θ b) = f (β b) :=
  exists_analytic_moving_loops_aux A hβ hU θ hb₀ γ

/-- For the zero relative form the analytic function can be taken to be `0` (the conclusion is
consistent at the trivial frame). -/
example [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} (hb₀ : b₀ ∈ U) (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ N : Set B, IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U := by
  obtain ⟨N, -, -, hN, hb, hNU, -⟩ := exists_analytic_moving_loops A hβ hU 0 hb₀ γ
  exact ⟨N, hN, hb, hNU⟩

/-- **Topological comparison (4a.2).** A family of loops `Γ b` on the fibres that moves
continuously in the total space over `N`, inside the domain `V` of a compact product chart `Ψ`,
has at the end of every path in `N` from `b₀` to `b` the class of the chart move of `Γ b₀`: read
through `Ψ`, the loops form a free homotopy in the model fibre.
Source: Hatcher, *Algebraic Topology*, §1.1 and §2.1 (freely homotopic loops are homologous; the
induced map of a homeomorphism on `H₁`; checked against the local Hatcher text only at section
level, citation not checked against the text); `chartMove`, `b6m_H1Equiv`, `b6m_loopClass`. -/
theorem loopClass_chartMove_of_continuousOn {B X M : Type} [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] (e : ∀ b, C b ≃ₜ {x // π x = b})
    {V : Set B} (Ψ : CompactFamilyChart π V M) {N : Set B} (hNV : N ⊆ V)
    (Γ : ∀ b, b3_SmoothLoop ℂ (C b))
    (hΓ : ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ))
    (b₀ b : V) (p : Path b₀.val b.val) (hp : ∀ s, p s ∈ N) :
    b6m_loopClass (C b) (Γ b) =
      b6m_H1Equiv (chartMove e Ψ b₀ b) (b6m_loopClass (C b₀) (Γ b₀)) :=
  loopClass_chartMove_of_continuousOn_aux e Ψ hNV Γ hΓ b₀ b p hp

/-- At the constant path the statement compares the class of `Γ b₀` with its chart move to the
same fibre. -/
example {B X M : Type} [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] (e : ∀ b, C b ≃ₜ {x // π x = b})
    {V : Set B} (Ψ : CompactFamilyChart π V M) (Γ : ∀ b, b3_SmoothLoop ℂ (C b))
    (hΓ : ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (V ×ˢ Set.univ))
    (b₀ : V) :
    b6m_loopClass (C b₀) (Γ b₀) =
      b6m_H1Equiv (chartMove e Ψ b₀ b₀) (b6m_loopClass (C b₀) (Γ b₀)) :=
  loopClass_chartMove_of_continuousOn e Ψ subset_rfl Γ hΓ b₀ b₀ (Path.refl _)
    (fun _ ↦ b₀.property)

/-- **Local assembly (4a.3).** On a family over an open subset `S` of `E` whose holomorphic atlas
lives over an open `W ⊆ S`, for a relative form `θ` over an open `U ⊆ W`, a compact product chart
`Ψ` of the topological family over an open `V`, a point `b₀ ∈ V ∩ U` and a class `y` on the fibre
over `b₀`, the period of `θ_b` over the chart move of `y` to `b` is an analytic function of `b`
near `b₀`. (Write `y` as an integral combination of smooth loop classes, `b6m_smooth_loops_span`;
move each loop by 4a.1 and identify its class with the chart move by 4a.2 along a segment in a
ball around `b₀`.)
Source: `exists_analytic_moving_loops`, `loopClass_chartMove_of_continuousOn`,
`b6m_smooth_loops_span`, `b63e_analytic_on_span` (`PrymVariationFramesPeriods.lean`); Griffiths,
*Periods of integrals on algebraic manifolds I*, §1 (citation not checked against the text). -/
theorem chart_period_analyticAt [FiniteDimensional ℂ E] {S : TopologicalSpace.Opens E}
    {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → S}
    {C : S → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {W : Set S}
    (A : HolomorphicFamilyAtlas E (fun b : W ↦ (b.val : E)) (restrictProjection π W)
      (fun b : W ↦ C b.val) (fun b ↦ restrictFibre π W b (e b.val)))
    (hW : IsOpen W) {U : Set S} (hU : IsOpen U) (hUW : U ⊆ W)
    (θ : relForm A (Subtype.val ⁻¹' U))
    (P : ∀ b, b6m_H1 (C b) ≃ₗ[ℤ] b3_periodLattice ℂ (C b))
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (C b)),
      P b (b6m_loopClass (C b) γ) = b3_latticePeriod ℂ (C b) γ)
    {V : Set S} (hV : IsOpen V) (Ψ : CompactFamilyChart π V M) (b₀ : V) (hb₀ : b₀.val ∈ U)
    (y : b6m_H1 (C b₀)) :
    ∃ g : E → ℂ, AnalyticAt ℂ g (b₀.val : E) ∧
      ∀ᶠ b in 𝓝 b₀.val, ∀ (hbV : b ∈ V) (hbU : b ∈ U),
        (P b (b6m_H1Equiv (chartMove e Ψ b₀ ⟨b, hbV⟩) y) : b3_HolForm ℂ (C b) → ℂ)
          (relFormAt θ ⟨b, hUW hbU⟩) = g b :=
  chart_period_analyticAt_aux A hW hU hUW θ P hP hV Ψ b₀ hb₀ y

/-- For the zero class the period is the constant `0`, and the conclusion holds with `g = 0`. -/
example [FiniteDimensional ℂ E] {S : TopologicalSpace.Opens E}
    {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → S}
    {C : S → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {W : Set S}
    (A : HolomorphicFamilyAtlas E (fun b : W ↦ (b.val : E)) (restrictProjection π W)
      (fun b : W ↦ C b.val) (fun b ↦ restrictFibre π W b (e b.val)))
    {U : Set S} (hUW : U ⊆ W) (θ : relForm A (Subtype.val ⁻¹' U))
    (P : ∀ b, b6m_H1 (C b) ≃ₗ[ℤ] b3_periodLattice ℂ (C b))
    {V : Set S} (Ψ : CompactFamilyChart π V M) (b₀ : V) :
    ∀ b (hbV : b ∈ V) (hbU : b ∈ U),
      (P b (b6m_H1Equiv (chartMove e Ψ b₀ ⟨b, hbV⟩) 0) : b3_HolForm ℂ (C b) → ℂ)
        (relFormAt θ ⟨b, hUW hbU⟩) = (fun _ : E ↦ (0 : ℂ)) b := by
  intro b hbV hbU
  simp

/-! ## 4b. Flat sections of the period local system -/

/-- **Flat sections are chart moves near each point (4b.1).** For the period local system
`curvePeriodContinuation D P move` of a family whose moves are conjugates of product-chart walks
(`IsChartWalkMove`, unit 2), on a simply connected open `U`, and a compact product chart `Ψ` over an
open `V ∋ b₀` with `b₀ ∈ U`: there is a class `y` on the fibre over `b₀` such that, near `b₀`, the
flat section through `1 ⊗ x` at `c` is `1 ⊗` the period of the chart move of `y`. (Join `c` to `b₀`
in `U` and `b₀` to `b` by a segment in a ball inside `V ∩ U`; the walk ends with one step in `Ψ`,
and `curvePeriodContinuation_transport_eq_atlas` identifies the transport.) Source:
`curvePeriodContinuation_transport_eq_atlas`, `atlasTransport_append`, `atlasTransport_step`,
`flatTransport_tmul` (`AtlasPeriodTransport.lean`); Voisin, *Hodge Theory I*, §9.2.1 (flat sections
are locally constant in a trivialisation; citation not checked against the text). -/
theorem flatSection_eq_chartMove {S : TopologicalSpace.Opens E} {X M : Type}
    [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M]
    {G : Type} [Group G] {n : ℕ} {π : X → S} (D : S → GaloisCurveCover G n)
    (e : ∀ b, (D b).C ≃ₜ {x // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {U : Set S} (hUo : IsOpen U) (hU : IsSimplyConnected U) {c : S} (hc : c ∈ U)
    (x : (curvePeriodContinuation D P (@move) hid (@hcomp)).fiber c)
    {V : Set S} (hV : IsOpen V) (Ψ : CompactFamilyChart π V M) (b₀ : V) (hb₀ : b₀.val ∈ U) :
    ∃ y : b6m_H1 (D b₀).C, ∀ᶠ b in 𝓝 b₀.val, ∀ (hbV : b ∈ V) (_hbU : b ∈ U),
      LocalPeriodKernelMatrices.flatSection (curvePeriodContinuation D P (@move) hid (@hcomp))
          U hU ⟨c, hc⟩ ((1 : ℂ) ⊗ₜ[ℤ] x) b =
        (1 : ℂ) ⊗ₜ[ℤ] (show (curvePeriodContinuation D P (@move) hid (@hcomp)).fiber b from
          P b (b6m_H1Equiv (chartMove e Ψ b₀ ⟨b, hbV⟩) y)) :=
  flatSection_eq_chartMove_aux D e P (@move) hid (@hcomp) hmove products hUo hU hc x hV Ψ b₀ hb₀

/-- **Analytic functions in the coordinate are holomorphic (4b.2).** A complex function on an
open subset `S` of `E` that near every point of `U` agrees with a function analytic in the
ambient coordinate is holomorphic on `U` in the sense of `b2_IsHolomorphicOn`.
Source: Mathlib `AnalyticAt.contDiffAt`, `contMDiffAt_iff`, the charts of
`TopologicalSpace.Opens` (restrictions of the identity chart); `b2_coord` is linear. -/
theorem isHolomorphicOn_of_locally_analytic {S : TopologicalSpace.Opens E} (f : S → ℂ)
    (U : Set S)
    (h : ∀ b₀ ∈ U, ∃ g : E → ℂ, AnalyticAt ℂ g (b₀ : E) ∧ ∀ᶠ b in 𝓝 b₀, f b = g b) :
    b2_IsHolomorphicOn E f U :=
  isHolomorphicOn_of_locally_analytic_aux f U h

/-- Constants are holomorphic, through the bridge. -/
example {S : TopologicalSpace.Opens E} (U : Set S) (z : ℂ) :
    b2_IsHolomorphicOn E (fun _ : S ↦ z) U :=
  isHolomorphicOn_of_locally_analytic _ U fun _ _ ↦
    ⟨fun _ ↦ z, analyticAt_const, Filter.Eventually.of_forall fun _ ↦ rfl⟩

private theorem flatSection_period_locally_analytic [FiniteDimensional ℂ E]
    {S : TopologicalSpace.Opens E} {X : Type} [TopologicalSpace X] {G : Type} [Group G] {n : ℕ}
    {π : X → S} (D : S → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {W : Set S} (hW : IsOpen W)
    (A : HolomorphicFamilyAtlas E (fun b : W ↦ (b.val : E)) (restrictProjection π W)
      (fun b : W ↦ (D b.val).C) (fun b ↦ restrictFibre π W b (e b.val)))
    {U : Set S} (hUo : IsOpen U) (hU : IsSimplyConnected U) (hUW : U ⊆ W) {c : S} (hc : c ∈ U)
    (θ : relForm A (Subtype.val ⁻¹' U)) (φ : ∀ b, b3_HolForm ℂ (D b).C)
    (hφ : ∀ b (hb : b ∈ U), φ b = relFormAt θ ⟨b, hUW hb⟩)
    (v : (curvePeriodContinuation D P (@move) hid (@hcomp)).cFiber c) :
    ∀ b₀ ∈ U, ∃ g : E → ℂ, AnalyticAt ℂ g (b₀ : E) ∧
      ∀ᶠ b in 𝓝 b₀, b3_cplxPeriod ℂ (D b).C
        (LocalPeriodKernelMatrices.flatSection (curvePeriodContinuation D P (@move) hid (@hcomp))
          U hU ⟨c, hc⟩ v b) (φ b) = g b := by
  classical
  let L := curvePeriodContinuation D P (@move) hid (@hcomp)
  have hlin : ∀ (a : ℂ) (v w : L.cFiber c) (b : S),
      LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ (a • v + w) b =
        a • LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ v b +
          LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ w b := by
    intro a v w b
    unfold LocalPeriodKernelMatrices.flatSection
    split_ifs <;> simp
  have hzero : ∀ b : S, LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ 0 b = 0 := by
    intro b
    unfold LocalPeriodKernelMatrices.flatSection
    split_ifs <;> simp
  let periodAt (b : S) : L.cFiber b →ₗ[ℂ] ℂ :=
    (LinearMap.proj (φ b)).comp (b3_cplxPeriod ℂ (D b).C)
  have key : ∀ (w : L.cFiber c), ∀ b₀ ∈ U, ∃ g : E → ℂ, AnalyticAt ℂ g (b₀ : E) ∧
      ∀ᶠ b in 𝓝 b₀, b3_cplxPeriod ℂ (D b).C
        (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ w b) (φ b) = g b := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul z x =>
      intro b₀ hb₀
      obtain ⟨V, M, t, k, hVo, hb₀V, ⟨Ψ⟩⟩ := products b₀
      obtain ⟨y, hy⟩ := @flatSection_eq_chartMove E _ _ S X M _ t k G _ n π D e P (@move) hid
        (@hcomp) hmove products U hUo hU c hc x V hVo Ψ ⟨b₀, hb₀V⟩ hb₀
      obtain ⟨g, hg, hgb⟩ := @chart_period_analyticAt E _ _ _ S X M _ t k π (fun b ↦ (D b).C)
        _ _ _ _ _ _ e W A hW U hUo hUW θ P hP V hVo Ψ ⟨b₀, hb₀V⟩ hb₀ y
      refine ⟨fun u ↦ z * g u, analyticAt_const.mul hg, ?_⟩
      filter_upwards [hy, hgb, hVo.mem_nhds hb₀V, hUo.mem_nhds hb₀] with b hyb hgb' hbV hbU
      have h1 : LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ (z ⊗ₜ[ℤ] x) b =
          z • LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ ((1 : ℂ) ⊗ₜ[ℤ] x) b := by
        have h := hlin z ((1 : ℂ) ⊗ₜ[ℤ] x) 0 b
        rw [add_zero, hzero, add_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
        exact h
      change periodAt b
        (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ (z ⊗ₜ[ℤ] x) b) = z * g b
      rw [h1, map_smul]
      have hy' : LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ ((1 : ℂ) ⊗ₜ[ℤ] x) b =
          (1 : ℂ) ⊗ₜ[ℤ] (P b (b6m_H1Equiv (chartMove e Ψ ⟨b₀, hb₀V⟩ ⟨b, hbV⟩) y)) :=
        hyb hbV hbU
      rw [hy']
      let l := P b (b6m_H1Equiv (chartMove e Ψ ⟨b₀, hb₀V⟩ ⟨b, hbV⟩) y)
      change z * (1 * (l : b3_HolForm ℂ (D b).C → ℂ) (φ b)) = z * g b
      rw [one_mul, hφ b hbU]
      exact congrArg (z * ·) (hgb' hbV hbU)
    | add v w hv hw =>
      intro b₀ hb₀
      obtain ⟨g₁, hg₁, h₁⟩ := hv b₀ hb₀
      obtain ⟨g₂, hg₂, h₂⟩ := hw b₀ hb₀
      refine ⟨fun u ↦ g₁ u + g₂ u, hg₁.add hg₂, ?_⟩
      filter_upwards [h₁, h₂] with b hb₁ hb₂
      have h := hlin 1 v w b
      rw [one_smul, one_smul] at h
      change periodAt b
        (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ (v + w) b) = g₁ b + g₂ b
      rw [h, map_add]
      change periodAt b (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ v b) =
        g₁ b at hb₁
      change periodAt b (LocalPeriodKernelMatrices.flatSection L U hU ⟨c, hc⟩ w b) =
        g₂ b at hb₂
      exact congrArg₂ (· + ·) hb₁ hb₂
  exact key v

/-- **Holomorphy of periods on flat cycles (4b.3, the general unit 4 statement).** For a family
of compact connected curves `D b` over an open `S ⊆ E`, with covering-space moves that are
conjugates of product-chart walks (unit 2), a holomorphic family atlas over an open `W ⊆ S`, a
simply connected open `U ⊆ W` containing `c`, and forms `φ b` that on `U` are the restrictions of
one relative holomorphic form `θ` (unit 3): for every `v ∈ ℂ ⊗ Λ_c`, the period of `φ b` over the
flat section through `v` is holomorphic on `U`. This is the last clause of
`HasLocalHolomorphicPeriodForms` for any such family.
Source: `flatSection_eq_chartMove`, `chart_period_analyticAt`,
`isHolomorphicOn_of_locally_analytic`; `b3_cplxPeriod` is `ℂ`-linear and `flatSection` is linear
in `v`; Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1;
Voisin, *Hodge Theory I*, §10.1.2, Theorem 10.9 (citation not checked against the text). -/
theorem flatSection_period_isHolomorphicOn [FiniteDimensional ℂ E]
    {S : TopologicalSpace.Opens E} {X : Type} [TopologicalSpace X] {G : Type} [Group G] {n : ℕ}
    {π : X → S} (D : S → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {W : Set S} (hW : IsOpen W)
    (A : HolomorphicFamilyAtlas E (fun b : W ↦ (b.val : E)) (restrictProjection π W)
      (fun b : W ↦ (D b.val).C) (fun b ↦ restrictFibre π W b (e b.val)))
    {U : Set S} (hUo : IsOpen U) (hU : IsSimplyConnected U) (hUW : U ⊆ W) {c : S} (hc : c ∈ U)
    (θ : relForm A (Subtype.val ⁻¹' U)) (φ : ∀ b, b3_HolForm ℂ (D b).C)
    (hφ : ∀ b (hb : b ∈ U), φ b = relFormAt θ ⟨b, hUW hb⟩)
    (v : (curvePeriodContinuation D P (@move) hid (@hcomp)).cFiber c) :
    b2_IsHolomorphicOn E (fun b ↦ b3_cplxPeriod ℂ (D b).C
      (LocalPeriodKernelMatrices.flatSection (curvePeriodContinuation D P (@move) hid (@hcomp))
        U hU ⟨c, hc⟩ v b) (φ b)) U := by
  refine @isHolomorphicOn_of_locally_analytic E _ _ S _ U ?_
  exact flatSection_period_locally_analytic D e P hP (@move) hid (@hcomp) hmove products hW A
    hUo hU hUW hc θ φ hφ v

/-! ## Frame from a pointwise extension -/

/-- **A local frame of relative forms from pointwise extension.** If every holomorphic form on
the fibre over `c` extends to a relative form over an open neighbourhood of `c` (`hext`, supplied
by `relForm_extension_of_plumbing_of_finrank` on a family with a plumbing datum), and
`dim Ω¹(C b) ≤ dim Ω¹(C c)` near `c`, then finitely many relative forms over an open `U ∋ c` span
`Ω¹(C b)` at every `b ∈ U`. This is `exists_local_relForm_frame` with the extension as an input in
place of the general statement `relForm_extension`.
Source: `exists_local_relForm_frame` (its proof, with `hext` for `relForm_extension`),
`relForm_linearIndependent_eventually`, `b3A_holForm_finiteDimensional`. -/
theorem exists_local_relForm_frame_of_extension
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β) {c : B}
    (hext : ∀ η : b3_HolForm ℂ (C c),
      ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ ∃ θ : relForm A U, relFormAt θ c = η)
    (hrank : ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) ≤ Module.finrank ℂ (b3_HolForm ℂ (C c))) :
    ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ ∃ (g : ℕ) (θ : Fin g → relForm A U),
      ∀ b ∈ U, Submodule.span ℂ (Set.range fun k ↦ relFormAt (θ k) b) = ⊤ := by
  classical
  have : FiniteDimensional ℂ (b3_HolForm ℂ (C c)) :=
    b3A_holForm_finiteDimensional (Module.finrank_self ℂ)
  set n := Module.finrank ℂ (b3_HolForm ℂ (C c))
  let η := Module.finBasis ℂ (b3_HolForm ℂ (C c))
  choose U hUo hcU θ hθ using fun k : Fin n ↦ hext (η k)
  have hU₀ : IsOpen (⋂ k, U k) := isOpen_iInter_of_finite hUo
  have hc₀ : c ∈ ⋂ k, U k := Set.mem_iInter.2 hcU
  let θ₀ : Fin n → relForm A (⋂ k, U k) := fun k ↦
    ⟨(θ k).val, relForm_mono A (Set.iInter_subset _ k) (θ k).property⟩
  have hθ₀ : (fun k ↦ relFormAt (θ₀ k) c) = fun k ↦ η k :=
    funext fun k ↦ Subtype.ext (congrArg Subtype.val (hθ k))
  have hind : LinearIndependent ℂ fun k ↦ relFormAt (θ₀ k) c := by
    rw [hθ₀]
    exact η.linearIndependent
  obtain ⟨V, hV, hVo, hcV⟩ := eventually_nhds_iff.1
    ((relForm_linearIndependent_eventually A hβ hU₀ hc₀ θ₀ hind).and hrank)
  refine ⟨V ∩ ⋂ k, U k, hVo.inter hU₀, ⟨hcV, hc₀⟩, n,
    fun k ↦ ⟨(θ₀ k).val, relForm_mono A Set.inter_subset_right (θ₀ k).property⟩,
    fun b hb ↦ ?_⟩
  obtain ⟨hli, hle⟩ := hV b hb.1
  have : FiniteDimensional ℂ (b3_HolForm ℂ (C b)) :=
    b3A_holForm_finiteDimensional (Module.finrank_self ℂ)
  refine hli.span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_fin]
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact le_antisymm hcard hle

/-- At the centre the frame spans `Ω¹(C c)`. -/
example
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β) {c : B}
    (hext : ∀ η : b3_HolForm ℂ (C c),
      ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ ∃ θ : relForm A U, relFormAt θ c = η)
    (hrank : ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) ≤ Module.finrank ℂ (b3_HolForm ℂ (C c))) :
    ∃ (U : Set B) (g : ℕ) (θ : Fin g → relForm A U), c ∈ U ∧
      Submodule.span ℂ (Set.range fun k ↦ relFormAt (θ k) c) = ⊤ := by
  obtain ⟨U, _, hc, g, θ, h⟩ := exists_local_relForm_frame_of_extension A hβ hext hrank
  exact ⟨U, g, θ, hc, h c hc⟩

end HodgeLean.Foundations.Program.HolomorphicFamilyPeriods
