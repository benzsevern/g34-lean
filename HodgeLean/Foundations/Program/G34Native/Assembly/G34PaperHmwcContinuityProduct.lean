module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityProductProofs

/-! # Normalized product for the G34 cover

The marking is an implication from smoothness of the cover base, continuity of the lift,
and multiplicativity of the origin comparison.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers (wtr_Domain wtr_zero_mem)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : wtr_Domain 4)

/-- This auxiliary Lean bridge gives a multiplicative product with integral periods over
the full domain `wtr_Domain 4`, normalized to the given comparison at the origin.
Source: Severn, G34 v1.5, §6, proof of Theorem `thm:transfer`, TeX lines 369–371
(geometric source, checked against source). Line 369 chooses a `small polydisc $D\ni C_1$`
and gives a `$K$-isometry $\mu\colon H_1(A_\sigma(C_1),\Q)\to(V,H)$, which we transport over $D$`.
Line 371 identifies `$H_1(A_z,\Z)=\Lambda$` for the fibres over the period ball. -/
theorem exists_normalizedMarkedProduct_of_originMonHom
    {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) [Smooth C.base.hom]
    (hq : Continuous C.lift)
    [IsMonHom (C.fibreIso origin).hom] :
    Nonempty (MarkedProduct C) :=
  ProductProofs.exists_normalizedMarkedProduct_of_originMonHom_aux C hq

#print axioms exists_normalizedMarkedProduct_of_originMonHom

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
