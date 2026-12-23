module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentProofs

/-! # Cotangent dual at the marked Weil moduli origin

The marked point of the retained level moduli has the first-order directions
of the rank-four unitary graph chart.
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli

/-- The cotangent dual at the actual marked origin has the linear coordinates of
the unitary graph chart over the residue field.
Source: G34 v1.5, §2.1 and proof of `thm:transfer` (checked against source);
van Geemen, *An introduction to the Hodge conjecture for abelian varieties* (1994),
§§5.10–5.11 (checked against source). The identification with the cotangent dual
of the retained fine model uses its first-order deformation functor. -/
theorem WeilModel.paperOrigin_cotangentDual_equiv_matrix
    {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let x₀ : K.K :=
      (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
    let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
    let R := (K.paper D).left.presheaf.stalk x
    let k := IsLocalRing.ResidueField R
    Nonempty ((IsLocalRing.CotangentSpace R →ₗ[k] k) ≃ₗ[k] Matrix (Fin 4) (Fin 4) k) :=
  K.paperOrigin_cotangentDual_equiv_matrix_aux D hn

#print axioms WeilModel.paperOrigin_cotangentDual_equiv_matrix

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
