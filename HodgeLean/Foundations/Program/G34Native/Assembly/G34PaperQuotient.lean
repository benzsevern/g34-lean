module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperQuotientProofs

/-! # The origin component of the retained G34 fine moduli

The local inverse statement supplies the analytic charts for the exact marked point map.
The implication uses analytic uniformization of the symmetric-line PEL functor. The full
congruence quotient forgets the symmetric line. The comparison reads the same algebraic base
and marked paper point as the Hilbert-word consumer.
-/

public section

open AlgebraicGeometry HodgeLean.Papers HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperQuotient

open G34PaperHmwc G34PaperModuli

local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

end HodgeLean.Foundations.Program.G34Native.G34PaperQuotient

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuli

open G34PaperHmwc G34PaperQuotient

local notation "B" => wtr_Domain 4

variable {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
  (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
  [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom] [IsSeparated (K.paper D).hom]

end HodgeLean.Foundations.Program.G34Native.G34PaperModuli
