module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimNativeWitnessProofs

/-! # G34 C1.3: the native witness at every centre

Statement only: for marked fibres `D` at a level `n ≥ 3`, B4's inputs exist at every period `b`
(`CTrimNativeWitness D b`): A3's pivots and A6's flat chart near `b`, framed fibres with the
polarised parts of `D.obj` and frames from the cube chart at `b`, their identifications with the
universal fibres, holomorphic evaluations and a theta-adapted frame index. This is the piece of
the (III) path that is not one step from main. No instance of `MarkedFibres n` is claimed. -/

@[expose] public noncomputable section

open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperHmwc G34CTrimNativeWitnessProofs

/-- The C1.3 native witness at the period `b`: B4's inputs for the marked fibres `D` on an open
of the cube chart's domain around `b`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX lines 149–150: the moduli
of the polarized fibres with level structure) and §6 (thm:transfer, TeX lines 369–371: the
fibres over the polydisc), checked against source. -/
theorem cTrimNativeWitness_nonempty {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (b : wtr_Domain 4) : Nonempty (CTrimNativeWitness D b) :=
  cTrimNativeWitness_nonempty_aux hn D b

example {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4} (W : CTrimNativeWitness D b) :
    Nonempty (CTrimNativeWitness D b) :=
  ⟨W⟩

#print axioms cTrimNativeWitness_nonempty

end HodgeLean.Foundations.Program.G34Native
