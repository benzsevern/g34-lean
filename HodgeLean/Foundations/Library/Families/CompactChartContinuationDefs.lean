module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartTransport
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.CompactChartContinuation

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}

/-- The base homotopy class traversed by a walk.
Source: CompactChartWalk and Path.Homotopic.Quotient.trans. -/
def pathClass {b c : B} (walk : CompactChartWalk π b c) : Path.Homotopic.Quotient b c := by
  induction walk with
  | nil b => exact .refl b
  | @step U F instF hF chart b c d segment tail ih =>
      exact (Path.Homotopic.Quotient.mk (segment.map (f := Subtype.val) continuous_subtype_val)).trans ih

/-- Compose the genuine fibre homeomorphisms along the walk.
Source: CompactFamilyChart.fibreCoordinate. -/
def fibreMove {b c : B} (walk : CompactChartWalk π b c) :
    {x : X // π x = b} ≃ₜ {x : X // π x = c} := by
  induction walk with
  | nil b => exact Homeomorph.refl _
  | @step U F instF hF chart b c d segment tail ih =>
      exact ((chart.fibreCoordinate b).trans (chart.fibreCoordinate c).symm).trans ih

/-- Join two walks at their common fibre.
Source: CompactChartWalk. -/
def append {b c d : B} (first : CompactChartWalk π b c) (second : CompactChartWalk π c d) :
    CompactChartWalk π b d := by
  induction first with
  | nil b => exact second
  | step chart segment _ ih => exact .step chart segment (ih second)

theorem pathClass_append {b c d : B} (first : CompactChartWalk π b c)
    (second : CompactChartWalk π c d) :
    pathClass (append first second) = (pathClass first).trans (pathClass second) := by
  induction first with
  | nil b => exact (Path.Homotopic.Quotient.refl_trans (pathClass second)).symm
  | @step U F instF hF chart b c d' segment tail ih =>
      change (Path.Homotopic.Quotient.mk (segment.map (f := Subtype.val) continuous_subtype_val)).trans
        (pathClass (append tail second)) = _
      rw [ih, ← Path.Homotopic.Quotient.trans_assoc] <;> rfl

theorem fibreMove_append {b c d : B} (first : CompactChartWalk π b c)
    (second : CompactChartWalk π c d) :
    fibreMove (append first second) = (fibreMove first).trans (fibreMove second) := by
  induction first with
  | nil b => exact Homeomorph.ext fun _ ↦ rfl
  | @step U F instF hF chart b c d' segment tail ih =>
      apply Homeomorph.ext
      intro x
      change fibreMove (append tail second)
        ((chart.fibreCoordinate c).symm (chart.fibreCoordinate b x)) = _
      rw [ih] <;> rfl

example (b : B) : append (.nil (π := π) b) (.nil b) = .nil b := rfl

/-- Every base point has an open genuine product chart.
Source: Hatcher, Algebraic Topology, §4.2, local triviality. -/
def HasOpenProducts (π : X → B) : Prop :=
  ∀ b : B, ∃ (U : Set B) (F : Type) (t : TopologicalSpace F) (k : @CompactSpace F t),
    IsOpen U ∧ b ∈ U ∧ Nonempty (@CompactFamilyChart B X _ _ π U F t k)

/-- Each elementary move intertwines the specified actions on its two fibres.
Source: Hatcher, Algebraic Topology, §1.3, equivariant transport. -/
def PreservesDeck {G : Type} (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b})
    {b c : B} (walk : CompactChartWalk π b c) : Prop := by
  induction walk with
  | nil _ => exact True
  | @step U F instF hF chart b c d segment tail ih =>
      exact (∀ g x, (chart.fibreCoordinate c).symm (chart.fibreCoordinate b (act b.val g x)) =
        act c.val g ((chart.fibreCoordinate c).symm (chart.fibreCoordinate b x))) ∧ ih

/-- Subdivisions by compatible chart segments realize each base homotopy class.
Source: Hatcher, Algebraic Topology, §1.2, subdivision of paths. -/
def HasWalks {G : Type} (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}) : Prop :=
  ∀ {b c : B} (p : Path.Homotopic.Quotient b c),
    ∃ w : CompactChartWalk π b c, pathClass w = p ∧ PreservesDeck act w

/-- The chosen subdivision of a base class into compatible chart segments.
Source: HasWalks. -/
def selectedWalk {G : Type} {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}
    (h : HasWalks act) {b c : B} (p : Path.Homotopic.Quotient b c) :
    CompactChartWalk π b c :=
  Classical.choose (h p)

theorem selectedWalk_path {G : Type}
    {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}
    (h : HasWalks act) {b c : B} (p : Path.Homotopic.Quotient b c) :
    pathClass (selectedWalk h p) = p :=
  (Classical.choose_spec (h p)).1

theorem selectedWalk_deck {G : Type}
    {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}
    (h : HasWalks act) {b c : B} (p : Path.Homotopic.Quotient b c) :
    PreservesDeck act (selectedWalk h p) :=
  (Classical.choose_spec (h p)).2

example [CompactSpace X] (chart : CompactFamilyChart π (Set.univ : Set B) X) : HasOpenProducts π :=
  fun b ↦ ⟨Set.univ, X, inferInstance, inferInstance, isOpen_univ, Set.mem_univ b, ⟨chart⟩⟩

example {G : Type} {Y : Type} [TopologicalSpace Y] {projection : Y → Empty}
    (act : ∀ b, G → {x : Y // projection x = b} → {x : Y // projection x = b}) :
    HasWalks act := fun {b} _ ↦ b.elim

example (b : B) : pathClass (.nil (π := π) b) = .refl b := rfl

example (b : B) : fibreMove (.nil (π := π) b) = Homeomorph.refl _ := rfl

example {G : Type} (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}) (b : B) :
    PreservesDeck act (.nil b) := True.intro

example {G : Type} {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}
    (h : HasWalks act) {b c : B} (p : Path.Homotopic.Quotient b c) :
    pathClass (selectedWalk h p) = p := selectedWalk_path h p

end HodgeLean.Foundations.Library.Families.CompactChartContinuation
