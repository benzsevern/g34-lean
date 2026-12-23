module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelVanishingProofs

/-! # Positive Čech vanishing for the complex restriction kernel

Implication from native regularity of the saturated presentation to
positive Čech vanishing of the twisted restriction kernel on ordered
affine covers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

/-- At and above the native regularity index, the twisted restriction kernel
has zero positive Čech cohomology on every ordered affine cover.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, Lemma 2.1(b) (checked against source). -/
theorem complexProj_kernel_vanishes_of_native_regularity {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i))
    (d : ℕ) (hd : m ≤ d) (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    Subsingleton ((toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom (kernel q)).HSucc
      C i) :=
  ComplexProjKernelVanishingProofs.complexProj_kernel_vanishes_of_native_regularity_aux
    hIJ m hreg d hd C i

#print axioms complexProj_kernel_vanishes_of_native_regularity

end HodgeLean.Foundations.Library.Hilbert
