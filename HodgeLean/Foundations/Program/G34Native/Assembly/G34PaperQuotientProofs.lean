module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperQuotientDefs
public import HodgeLean.Foundations.Library.Analytic.HolomorphicPullback

/-! # Analytic uniformization of the symmetric-line PEL component -/

public section

open AlgebraicGeometry HodgeLean.Papers HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperQuotient

open G34PaperHmwc G34PaperModuli

local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

end HodgeLean.Foundations.Program.G34Native.G34PaperQuotient
