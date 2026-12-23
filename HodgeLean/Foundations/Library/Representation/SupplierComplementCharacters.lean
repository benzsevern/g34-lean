module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleConstituent
public import Mathlib.LinearAlgebra.Projection

/-! Character addition for actual complementary invariant subspaces. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Complementary invariant subspaces give the literal sum of their restricted characters.
Source: Serre, Linear Representations of Finite Groups, §2.1, characters of direct sums. -/
theorem supplier_complement_characters {k G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) (S T : Subrepresentation V.ρ)
    (hc : IsCompl S.toSubmodule T.toSubmodule) (g : G) :
    V.character g = (FDRep.of S.toRepresentation).character g +
      (FDRep.of T.toRepresentation).character g := by
  let e := Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule hc
  have he : e.conj (LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g)) = V.ρ g := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective v
    change e ((LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g))
      (e.symm (e (s, t)))) = V.ρ g (e (s, t))
    rw [e.symm_apply_apply]
    change V.ρ g (s : V) + V.ρ g (t : V) = V.ρ g ((s : V) + (t : V))
    exact (map_add (V.ρ g) _ _).symm
  change LinearMap.trace k V (V.ρ g) =
    LinearMap.trace k S.toSubmodule (S.toRepresentation g) +
    LinearMap.trace k T.toSubmodule (T.toRepresentation g)
  rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']

end HodgeLean.Foundations.Program.G34Native
