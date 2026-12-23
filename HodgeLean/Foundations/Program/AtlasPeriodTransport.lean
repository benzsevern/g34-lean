module
-- shake: keep-all

public import HodgeLean.Foundations.Program.AtlasPeriodTransportProofs

/-! Implication from chart-walk moves of a topological family of compact curves to agreement of
the integral period transport with the transport of any other chart atlas of the same family.
For the Ehresmann atlas of a smooth proper family (Voisin, *Hodge Theory I*, §9.1.1) the atlas
transport is the Gauss–Manin flat transport of the period lattice, so the transport built from
covering-space moves is the Gauss–Manin transport. The general layer is stated once for any
continuation `curvePeriodContinuation`; the G34 instance is `MarkedFullBaseGaussManinTransport`.
Existence of an Ehresmann atlas (a smooth total space) is not claimed here. -/

public section

noncomputable section

open scoped TensorProduct
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native (GaloisCurveCover curvePeriodContinuation)
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.AtlasPeriodTransport

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

/-- Subdivide a path lying in `S` into segments, each inside the domain of one atlas chart,
whose walk traverses the class of the path.
Source: Hatcher, *Algebraic Topology*, §1.2, proof of Theorem 1.20 (Lebesgue number of the
cover `γ⁻¹(dom a)` of `[0, 1]`); Munkres, *Topology*, Lemma 27.5. -/
theorem atlasWalk_exists {π : X → B} {S : Set B} (A : ChartAtlas π S) {b c : B}
    (γ : Path b c) (hγ : ∀ t, γ t ∈ S) :
    ∃ w : AtlasWalk A b c, pathClass w.toWalk = Path.Homotopic.Quotient.mk γ :=
  atlasWalk_exists_aux A γ hγ

example {π : X → B} {S : Set B} (A : ChartAtlas π S) {b c : B}
    (γ : Path b c) (hγ : ∀ t, γ t ∈ S) :
    ∃ w : AtlasWalk A b c, pathClass w.toWalk = Path.Homotopic.Quotient.mk γ :=
  atlasWalk_exists A γ hγ

/-- **The transport of a period lattice along covering-space moves is the atlas transport.**
If every move is the conjugate of a chart walk of `π` in its class, then the integral period
transport along `p` equals `atlasTransport` of any walk of any atlas of `π` in the class `p`;
for the Ehresmann atlas this is the Gauss–Manin transport. The moves enter only through
`chartWalk_homotopy_invariant` (chart independence of the `H₁` map).
Source: Voisin, *Hodge Theory I*, §9.1.1 (Ehresmann) and §9.2.1 (the flat connection of
`R¹π_*ℤ ⊗ 𝒪`, flat sections locally constant on trivialisations); Hatcher, *Algebraic Topology*,
§§1.2, 2.1; `chartWalk_homotopy_invariant`.
Paper: weil-qsqrt3 v1.5, §6 (l. 369: H₁ transported over a simply connected D, defining Φ) and
§8.2, paragraph before Lemma 8.3 (l. 494: the lifted period map on the punctured polydisc, via
Schmid (4.12)/CKS (1.15)); general lemma, no paper quantifier. -/
theorem curvePeriodContinuation_transport_eq_atlas
    {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {S : Set B} (A : ChartAtlas π S) {b c : B} (p : Path.Homotopic.Quotient b c)
    (w : AtlasWalk A b c) (hw : pathClass w.toWalk = p) (x : b3_periodLattice ℂ (D b).C) :
    (curvePeriodContinuation D P (@move) hid (@hcomp)).transport p x = atlasTransport D e P w x :=
  curvePeriodContinuation_transport_eq_atlas_aux D e P (@move) hid (@hcomp) hmove products A p w hw x

example
    {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {S : Set B} (A : ChartAtlas π S) {b c : B} (p : Path.Homotopic.Quotient b c)
    (w : AtlasWalk A b c) (hw : pathClass w.toWalk = p) (x : b3_periodLattice ℂ (D b).C) :
    (curvePeriodContinuation D P (@move) hid (@hcomp)).transport p x = atlasTransport D e P w x :=
  curvePeriodContinuation_transport_eq_atlas D e P (@move) hid (@hcomp) hmove products A p w hw x

/-- Inside a simply connected `U`, the class `classIn U hU b c` is traversed by a walk of any
atlas over `U`.
Source: `atlasWalk_exists` on the path defining `b2_LatticeLocalSystem.classIn`. -/
theorem atlasWalk_exists_classIn {π : X → B} {U : Set B} (A : ChartAtlas π U)
    (hU : IsSimplyConnected U) (b c : U) :
    ∃ w : AtlasWalk A b c, pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c := by
  haveI := hU.simplyConnectedSpace
  exact atlasWalk_exists A ((PathConnectedSpace.somePath b c).map continuous_subtype_val)
    (fun t ↦ ((PathConnectedSpace.somePath b c) t).property)

example {π : X → B} {U : Set B} (A : ChartAtlas π U) (hU : IsSimplyConnected U) (b c : U) :
    ∃ w : AtlasWalk A b c, pathClass w.toWalk = b2_LatticeLocalSystem.classIn U hU b c :=
  atlasWalk_exists_classIn A hU b c

/-- The complexified flat transport inside a simply connected `U` acts on pure tensors through
the integral transport along `classIn`.
Source: `b2_LatticeLocalSystem.flatTransport`, `LinearEquiv.baseChange`. -/
theorem flatTransport_tmul {B' : Type*} [TopologicalSpace B'] (L : b2_LatticeLocalSystem B')
    (U : Set B') (hU : IsSimplyConnected U) (b c : U) (z : ℂ) (x : L.fiber b) :
    L.flatTransport U hU b c (z ⊗ₜ[ℤ] x) =
      z ⊗ₜ[ℤ] L.transport (b2_LatticeLocalSystem.classIn U hU b c) x :=
  rfl

example {B' : Type*} [TopologicalSpace B'] (L : b2_LatticeLocalSystem B')
    (U : Set B') (hU : IsSimplyConnected U) (b c : U) (z : ℂ) (x : L.fiber b) :
    L.flatTransport U hU b c (z ⊗ₜ[ℤ] x) =
      z ⊗ₜ[ℤ] L.transport (b2_LatticeLocalSystem.classIn U hU b c) x :=
  flatTransport_tmul L U hU b c z x

/-- The walk through a single fibre transports nothing.
Source: `b6m_H1Equiv_refl_aux` and `fibreMove` of `CompactChartWalk.nil`. -/
theorem atlasTransport_nil {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} (A : ChartAtlas π S) (b : B) (x : b3_periodLattice ℂ (D b).C) :
    atlasTransport D e P (AtlasWalk.nil (A := A) b) x = x := by
  have h : walkMove D e (CompactChartWalk.nil (π := π) b) = Homeomorph.refl _ :=
    Homeomorph.ext fun y ↦ (e b).symm_apply_apply y
  change P b (b6m_H1Equiv (walkMove D e (CompactChartWalk.nil (π := π) b)) ((P b).symm x)) = x
  rw [h, b6m_H1Equiv_refl_aux, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]

example {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} (A : ChartAtlas π S) (b : B) (x : b3_periodLattice ℂ (D b).C) :
    atlasTransport D e P (AtlasWalk.nil (A := A) b) x = x :=
  atlasTransport_nil D e P A b x

/-- **Non-vacuity: a sign-twisted transport is not the atlas transport.** At the explicit pair
`(b, b)` with the constant walk, a transport that differs from the atlas transport by the sign
`-1` fails the conclusion of `curvePeriodContinuation_transport_eq_atlas` at every nonzero
period `x` (the period lattice is torsion free: `-x = x` forces `x = 0`).
Source: `atlasTransport_nil`; `b3_periodLattice` is a subgroup of the `ℂ`-vector space
`b3_HolForm ℂ C → ℂ`. -/
theorem sign_twist_ne_atlasTransport {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} (A : ChartAtlas π S) (b : B) (x : b3_periodLattice ℂ (D b).C) (hx : x ≠ 0) :
    -x ≠ atlasTransport D e P (AtlasWalk.nil (A := A) b) x := by
  rw [atlasTransport_nil]
  intro h
  apply hx
  apply Subtype.ext
  funext ω
  have h' : -((x : b3_HolForm ℂ (D b).C → ℂ) ω) = (x : b3_HolForm ℂ (D b).C → ℂ) ω :=
    congrFun (congrArg Subtype.val h) ω
  change (x : b3_HolForm ℂ (D b).C → ℂ) ω = 0
  linear_combination (-1 / 2 : ℂ) * h'

example {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} (A : ChartAtlas π S) (b : B) (x : b3_periodLattice ℂ (D b).C) (hx : x ≠ 0) :
    -x ≠ atlasTransport D e P (AtlasWalk.nil (A := A) b) x :=
  sign_twist_ne_atlasTransport D e P A b x hx

/-- An atlas over any subset from open products: choose one product chart at each point.
Source: `HasOpenProducts`. -/
theorem ChartAtlas.nonempty_of_products {π : X → B} (h : HasOpenProducts π) (S : Set B) :
    Nonempty (ChartAtlas π S) := by
  choose U F t k hU hb hc using fun a : S ↦ h a.val
  exact ⟨{
    dom := U
    model := F
    modelTop := t
    modelCompact := k
    isOpen_dom := hU
    mem_dom := hb
    chart := fun a ↦ (hc a).some }⟩

example {π : X → B} (h : HasOpenProducts π) (S : Set B) : Nonempty (ChartAtlas π S) :=
  ChartAtlas.nonempty_of_products h S

/-- Forgetting the atlas commutes with joining walks.
Source: `AtlasWalk.append`, `CompactChartContinuation.append`. -/
theorem AtlasWalk.toWalk_append {π : X → B} {S : Set B} {A : ChartAtlas π S} :
    ∀ {b c d : B} (w₁ : AtlasWalk A b c) (w₂ : AtlasWalk A c d),
      (w₁.append w₂).toWalk = CompactChartContinuation.append w₁.toWalk w₂.toWalk
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .step a segment tail, w₂ => by
      change CompactChartWalk.step (A.chart a) segment (tail.append w₂).toWalk = _
      rw [AtlasWalk.toWalk_append tail w₂]
      rfl

example {π : X → B} {S : Set B} {A : ChartAtlas π S} {b c d : B} (w₁ : AtlasWalk A b c)
    (w₂ : AtlasWalk A c d) :
    (w₁.append w₂).toWalk = CompactChartContinuation.append w₁.toWalk w₂.toWalk :=
  AtlasWalk.toWalk_append w₁ w₂

/-- The walk move of a joined walk is the composite of the walk moves.
Source: `fibreMove_append`. -/
theorem walkMove_append {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    {b c d : B} (w₁ : CompactChartWalk π b c) (w₂ : CompactChartWalk π c d) :
    walkMove D e (CompactChartContinuation.append w₁ w₂) = (walkMove D e w₁).trans (walkMove D e w₂) := by
  apply Homeomorph.ext
  intro y
  change (e d).symm (fibreMove (CompactChartContinuation.append w₁ w₂) (e b y)) =
    (e d).symm (fibreMove w₂ (e c ((e c).symm (fibreMove w₁ (e b y)))))
  rw [fibreMove_append, Homeomorph.apply_symm_apply]
  rfl

example {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    {b c d : B} (w₁ : CompactChartWalk π b c) (w₂ : CompactChartWalk π c d) :
    walkMove D e (CompactChartContinuation.append w₁ w₂) = (walkMove D e w₁).trans (walkMove D e w₂) :=
  walkMove_append D e w₁ w₂

/-- **The atlas transport of a joined walk is the composite of the atlas transports.**
Source: `fibreMove_append`, `b6m_H1Equiv_trans_aux`; Voisin, *Hodge Theory I*, §9.2.1
(transport of a local system along a composite path). -/
theorem atlasTransport_append {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} {b c d : B} (w₁ : AtlasWalk A b c) (w₂ : AtlasWalk A c d) :
    atlasTransport D e P (w₁.append w₂) =
      (atlasTransport D e P w₁).trans (atlasTransport D e P w₂) := by
  apply LinearEquiv.ext
  intro x
  change P d (b6m_H1Equiv (walkMove D e (w₁.append w₂).toWalk) ((P b).symm x)) =
    P d (b6m_H1Equiv (walkMove D e w₂.toWalk) ((P c).symm
      (P c (b6m_H1Equiv (walkMove D e w₁.toWalk) ((P b).symm x)))))
  rw [AtlasWalk.toWalk_append, walkMove_append, ← b6m_H1Equiv_trans_aux,
    LinearEquiv.symm_apply_apply]
  rfl

example {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} {b c d : B} (w₁ : AtlasWalk A b c) (w₂ : AtlasWalk A c d) :
    atlasTransport D e P (w₁.append w₂) =
      (atlasTransport D e P w₁).trans (atlasTransport D e P w₂) :=
  atlasTransport_append D e P w₁ w₂

/-- **One chart segment transports by the `H₁` map of the chart's fibre comparison.** A walk
that starts with a segment in the chart at `a` transports as the period marking of the `H₁` map
of `fibreCoordinate b` followed by `(fibreCoordinate c)⁻¹` (conjugated by `e`), and then as the
rest of the walk.
Source: `fibreMove` of `CompactChartWalk.step`, `b6m_H1Equiv_trans_aux`; Hatcher, *Algebraic
Topology*, §4.2, local trivializations. -/
theorem atlasTransport_step {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} (a : S) {b c : A.dom a} {d : B} (segment : Path b c)
    (tail : AtlasWalk A c.val d) :
    atlasTransport D e P (AtlasWalk.step a segment tail) =
      (((P b.val).symm.trans (b6m_H1Equiv (((e b.val).trans
        (((A.chart a).fibreCoordinate b).trans ((A.chart a).fibreCoordinate c).symm)).trans
          (e c.val).symm))).trans (P c.val)).trans (atlasTransport D e P tail) := by
  have h : AtlasWalk.step a segment tail = (AtlasWalk.step a segment (.nil c.val)).append tail :=
    rfl
  rw [h, atlasTransport_append]
  rfl

example {G : Type} [Group G] {n : ℕ} {π : X → B}
    (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} (a : S) {b c : A.dom a} {d : B} (segment : Path b c)
    (tail : AtlasWalk A c.val d) :
    atlasTransport D e P (AtlasWalk.step a segment tail) =
      (((P b.val).symm.trans (b6m_H1Equiv (((e b.val).trans
        (((A.chart a).fibreCoordinate b).trans ((A.chart a).fibreCoordinate c).symm)).trans
          (e c.val).symm))).trans (P c.val)).trans (atlasTransport D e P tail) :=
  atlasTransport_step D e P a segment tail

end HodgeLean.Foundations.Program.AtlasPeriodTransport
