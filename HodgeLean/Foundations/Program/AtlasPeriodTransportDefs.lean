module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartContinuation
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationDefs

@[expose] public section

/-! Chart atlases of a topological family over a subset of the base, walks subordinate to an
atlas, and the integral period transport they induce. For the Ehresmann atlas of a proper
submersion (local smooth trivialisations) this transport is the Gauss–Manin flat transport. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native (GaloisCurveCover curvePeriodContinuation)
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.AtlasPeriodTransport

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

/-- An atlas of compact product charts of `π` over `S`: at each point `a ∈ S`, a product chart
of `π` over an open neighbourhood of `a`. The Ehresmann atlas of a proper submersion is one.
Source: Hatcher, *Algebraic Topology*, §4.2, local trivializations; Voisin, *Hodge Theory I*,
§9.1.1, Ehresmann's theorem. -/
structure ChartAtlas (π : X → B) (S : Set B) : Type 1 where
  dom : S → Set B
  model : S → Type
  [modelTop : ∀ a, TopologicalSpace (model a)]
  [modelCompact : ∀ a, CompactSpace (model a)]
  isOpen_dom : ∀ a, IsOpen (dom a)
  mem_dom : ∀ a : S, a.val ∈ dom a
  chart : ∀ a, CompactFamilyChart π (dom a) (model a)

attribute [instance] ChartAtlas.modelTop ChartAtlas.modelCompact

example [CompactSpace X] (chart : CompactFamilyChart (fun _ : X ↦ ()) (Set.univ : Set Unit) X)
    (S : Set Unit) : ChartAtlas (fun _ : X ↦ ()) S :=
  { dom := fun _ ↦ Set.univ, model := fun _ ↦ X, isOpen_dom := fun _ ↦ isOpen_univ,
    mem_dom := fun _ ↦ Set.mem_univ _, chart := fun _ ↦ chart }

/-- Path segments, each inside the domain of one chart of the atlas, joined at shared endpoints.
Source: Hatcher, *Algebraic Topology*, §1.2, subdivision of paths; `CompactChartWalk`. -/
inductive AtlasWalk {π : X → B} {S : Set B} (A : ChartAtlas π S) : B → B → Type
  | nil (b : B) : AtlasWalk A b b
  | step (a : S) {b c : A.dom a} {d : B} (segment : Path b c) (tail : AtlasWalk A c.val d) :
      AtlasWalk A b.val d

/-- Forget that the charts of a walk come from the atlas.
Source: `CompactChartWalk.step` with the atlas chart. -/
def AtlasWalk.toWalk {π : X → B} {S : Set B} {A : ChartAtlas π S} :
    {b c : B} → AtlasWalk A b c → CompactChartWalk π b c
  | _, _, .nil b => .nil b
  | _, _, .step a segment tail => .step (A.chart a) segment tail.toWalk

example {π : X → B} {S : Set B} (A : ChartAtlas π S) (b : B) :
    (AtlasWalk.nil (A := A) b).toWalk = .nil b := rfl

/-- Join two atlas walks at their common point.
Source: `CompactChartContinuation.append`; Hatcher, *Algebraic Topology*, §1.1, composition of paths. -/
def AtlasWalk.append {π : X → B} {S : Set B} {A : ChartAtlas π S} :
    {b c d : B} → AtlasWalk A b c → AtlasWalk A c d → AtlasWalk A b d
  | _, _, _, .nil _, second => second
  | _, _, _, .step a segment tail, second => .step a segment (tail.append second)

example {π : X → B} {S : Set B} (A : ChartAtlas π S) {b c : B} (w : AtlasWalk A b c) :
    (AtlasWalk.nil (A := A) b).append w = w := rfl

/-- The product charts of an atlas over the whole base give open products.
Source: `HasOpenProducts`. -/
theorem ChartAtlas.products {π : X → B} (A : ChartAtlas π Set.univ) : HasOpenProducts π :=
  fun b ↦ ⟨A.dom ⟨b, Set.mem_univ b⟩, A.model ⟨b, Set.mem_univ b⟩, inferInstance, inferInstance,
    A.isOpen_dom _, A.mem_dom _, ⟨A.chart _⟩⟩

example {π : X → B} (A : ChartAtlas π Set.univ) : HasOpenProducts π := A.products

section curves

variable {G : Type} [Group G] {n : ℕ} {π : X → B}

/-- The curve-fibre homeomorphism of a walk: the composite of its local trivialisations,
conjugated by the fibre identifications `e`. For the Ehresmann atlas this is the flat
(Gauss–Manin) move of the fibres along the walk.
Source: `fibreMove`; Voisin, *Hodge Theory I*, §9.2.1. -/
def walkMove (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    {b c : B} (w : CompactChartWalk π b c) : (D b).C ≃ₜ (D c).C :=
  ((e b).trans (fibreMove w)).trans (e c).symm

example (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b}) (b : B)
    (y : (D b).C) : walkMove D e (.nil b) y = y :=
  (e b).symm_apply_apply y

/-- The integral period transport of a walk of atlas charts: period marking, the `H₁` map of
`walkMove`, period marking back. For the Ehresmann atlas of a smooth proper family of curves this
is the Gauss–Manin transport of the period lattice.
Source: Voisin, *Hodge Theory I*, §9.2.1 (the homology local system `H₁`, dual of `R¹π_*ℤ`,
and its flat connection);
Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1. -/
def atlasTransport (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} {b c : B} (w : AtlasWalk A b c) :
    b3_periodLattice ℂ (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D c).C :=
  ((P b).symm.trans (b6m_H1Equiv (walkMove D e w.toWalk))).trans (P c)

example (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    {S : Set B} {A : ChartAtlas π S} {b c : B} (w : AtlasWalk A b c)
    (x : b3_periodLattice ℂ (D b).C) :
    atlasTransport D e P w x = P c (b6m_H1Equiv (walkMove D e w.toWalk) ((P b).symm x)) := rfl

/-- `move` is a covering-space move: along every base class it is the conjugate, by the fibre
identifications `e`, of the fibre homeomorphism of some chart walk of `π` in that class.
Source: `compactMove`; Hatcher, *Algebraic Topology*, §1.3. -/
def IsChartWalkMove (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b})
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C) : Prop :=
  ∀ {b c : B} (p : Path.Homotopic.Quotient b c),
    ∃ w : CompactChartWalk π b c, pathClass w = p ∧ move p = walkMove D e w

example (D : B → GaloisCurveCover G n) (e : ∀ b, (D b).C ≃ₜ {x : X // π x = b}) {H : Type}
    {act : ∀ b, H → {x : X // π x = b} → {x : X // π x = b}} (walks : HasWalks act) :
    IsChartWalkMove D e (fun p ↦ walkMove D e (selectedWalk walks p)) :=
  fun p ↦ ⟨selectedWalk walks p, selectedWalk_path walks p, rfl⟩

end curves

end HodgeLean.Foundations.Program.AtlasPeriodTransport
