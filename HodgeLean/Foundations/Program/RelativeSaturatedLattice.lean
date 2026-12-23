module

public import HodgeLean.Foundations.Program.RelativeSaturatedLatticeProofs

/-! # A flat operator on the saturated homology factor

Implication from two commuting flat integral operators on the ambient lattice
system. The transport and the second operator on the saturated image both use
the ambient lattice inclusion. Fibrewise Hodge and polarization comparisons
require geometric period data.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

/-- The saturation of the image of a flat integral operator inherits any
commuting flat integral operator.
Source: Bourbaki, Algebra, Ch. VII, §1 (saturation);
`latticeLocalSystem_saturatedImage` and `b63l_saturation`. -/
theorem latticeLocalSystem_saturatedImage_withOperator
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (a j : ∀ b, Module.End ℤ (L.fiber b))
    (ha : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x))
    (hj : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (j b x) = j c (L.transport path x))
    (hcomm : ∀ b x, a b (j b x) = j b (a b x)) :
    ∃ (H : b2_LatticeLocalSystem B)
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
      (J : ∀ b, Module.End ℤ (H.fiber b)),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : L.fiber b) = j b (e b x : L.fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) :=
  latticeLocalSystem_saturatedImage_withOperator_aux L a j ha hj hcomm

example
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (a j : ∀ b, Module.End ℤ (L.fiber b))
    (ha : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x))
    (hj : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (j b x) = j c (L.transport path x))
    (hcomm : ∀ b x, a b (j b x) = j b (a b x)) :
    ∃ (H : b2_LatticeLocalSystem B)
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
      (J : ∀ b, Module.End ℤ (H.fiber b)),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : L.fiber b) = j b (e b x : L.fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) :=
  latticeLocalSystem_saturatedImage_withOperator L a j ha hj hcomm

end HodgeLean.Foundations.Program
