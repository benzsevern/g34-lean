module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section


/-!
# Pullback transport for boundary variations

The local-system part of unit A1, with its marking retained pointwise.
-/

noncomputable section
open CategoryTheory

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]

/-- Pullback of a rational local system by a continuous map.
Source: Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, I.1.
-/
def pullback (L : d1_LocalSystem B) (f : C(C, B)) : d1_LocalSystem C where
  functor := FundamentalGroupoid.map f ⋙ L.functor
  finite _ := L.finite _

/-- Pullback transport is transport along the image path, with no change of fibre marking.
Source: Deligne, LNM 163, I.1 (inverse image of local systems).
-/
theorem pullback_transport (L : d1_LocalSystem B) (f : C(C, B))
    {c d : C} (γ : Path.Homotopic.Quotient c d) :
    (L.pullback f).transport γ = L.transport (γ.map f) := by
  ext x
  rfl

/-- A fibrewise integral lattice is retained by inverse image at every point.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem pullback_lattice_transport (L : d1_LocalSystem B) (f : C(C, B))
    (Λ : ∀ b, Submodule ℤ (L.fiber b))
    (hΛ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (v : L.fiber b),
      v ∈ Λ b ↔ L.transport γ v ∈ Λ d)
    {c d : C} (γ : Path.Homotopic.Quotient c d) (v : (L.pullback f).fiber c) :
    v ∈ Λ (f c) ↔ (L.pullback f).transport γ v ∈ Λ (f d) :=
  hΛ (γ.map f) v

/-- Pullback retains a flat rational bilinear pairing.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem pullback_pairing (L : d1_LocalSystem B) (f : C(C, B))
    (Q : ∀ b, LinearMap.BilinForm ℚ (L.fiber b))
    (hQ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x y : L.fiber b),
      Q d (L.transport γ x) (L.transport γ y) = Q b x y)
    {c d : C} (γ : Path.Homotopic.Quotient c d)
    (x y : (L.pullback f).fiber c) :
    Q (f d) ((L.pullback f).transport γ x) ((L.pullback f).transport γ y) =
      Q (f c) x y := hQ (γ.map f) x y

/-- Pullback retains every flat endomorphism, hence each operator in a flat field action.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem pullback_flatEnd (L : d1_LocalSystem B) (f : C(C, B))
    (J : ∀ b, Module.End ℚ (L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : L.fiber b),
      L.transport γ (J b x) = J d (L.transport γ x))
    {c d : C} (γ : Path.Homotopic.Quotient c d) (x : (L.pullback f).fiber c) :
    (L.pullback f).transport γ (J (f c) x) =
      J (f d) ((L.pullback f).transport γ x) := hJ (γ.map f) x

end d1_LocalSystem
end HodgeLean.Foundations.Program
