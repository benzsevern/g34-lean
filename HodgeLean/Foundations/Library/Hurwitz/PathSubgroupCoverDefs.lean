module
-- shake: keep-all

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

namespace HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

open Set

variable {X : Type*} [TopologicalSpace X] {o : X}

/-- A homotopy class from the common source with its endpoint.
Source: Hatcher, Algebraic Topology, §1.3, path construction. -/
abbrev BasedPath (o : X) := Σ x : X, Path.Homotopic.Quotient o x

/-- Paths with the same endpoint related by a source loop in the chosen subgroup.
Source: Hatcher, Algebraic Topology, §1.3, subgroup path equivalence. -/
def related (H : Subgroup (FundamentalGroup X o)) (p q : BasedPath o) : Prop :=
  ∃ (h : q.1 = p.1) (l : FundamentalGroup X o), l ∈ H ∧
    q.2.cast rfl h.symm = l.toPath.trans p.2

/-- Sheets are path classes with insertion of a source loop in the given subgroup.
Source: Hatcher, Algebraic Topology, §1.3, construction of a covering from a subgroup. -/
def Total (H : Subgroup (FundamentalGroup X o)) := Quot (related H)

/-- Represent a sheet by its path class from the common source.
Source: Hatcher, Algebraic Topology, §1.3, path construction. -/
def sheet (H : Subgroup (FundamentalGroup X o)) {x : X}
    (p : Path.Homotopic.Quotient o x) : Total H :=
  Quot.mk (related H) ⟨x, p⟩

/-- The global projection reads the endpoint of a representing path.
Source: Hatcher, Algebraic Topology, §1.3, path construction. -/
def projection (H : Subgroup (FundamentalGroup X o)) : Total H → X :=
  Quot.lift (fun p : BasedPath o ↦ p.1) (fun _ _ ⟨h, _⟩ ↦ h.symm)

-- Checks the quotient, sheet constructor and projection at the endpoint of an arbitrary path.
example (H : Subgroup (FundamentalGroup X o)) {x : X} (p : Path o x) :
    projection H (sheet H (Path.Homotopic.Quotient.mk p)) = x := rfl

/-- Sheets obtained by extending a fixed representative along paths in the same open set.
Source: Hatcher, Algebraic Topology, §1.3, neighbourhoods in the path construction. -/
def continuation (H : Subgroup (FundamentalGroup X o)) {x : X}
    (p : Path.Homotopic.Quotient o x) (U : Set X) : Set (Total H) :=
  {s | ∃ (y : X) (γ : Path x y), Set.range γ ⊆ U ∧
    s = sheet H (p.trans (Path.Homotopic.Quotient.mk γ))}

/-- Generate the topology by continuation of a path class within an open set.
Source: Hatcher, Algebraic Topology, §1.3, neighbourhoods in the path construction. -/
instance totalTopology (H : Subgroup (FundamentalGroup X o)) : TopologicalSpace (Total H) :=
  TopologicalSpace.generateFrom
    {S | ∃ (x : X) (p : Path.Homotopic.Quotient o x) (U : Set X),
      IsOpen U ∧ x ∈ U ∧ S = continuation H p U}

-- Checks that the generating set over the whole base is open.
example (H : Subgroup (FundamentalGroup X o)) :
    IsOpen (continuation H (Path.Homotopic.Quotient.refl o) Set.univ) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨o, _, Set.univ, isOpen_univ, Set.mem_univ _, rfl⟩

end HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover
