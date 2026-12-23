module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertKernelRecoveryProofs

/-! # Relative Hilbert kernel recovery

Implication from relative generation and a line twist to detection of embedded
subschemes by their relative section quotient. The uniform generation bound is
a later input.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- Relative sections determine an ambient quotient when both kernels are relatively generated.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, diagram (**)
and the reconstruction immediately following it. -/
theorem quotIso_of_pushforward_of_kernel_generated {Y T : Scheme.{0}} (p : Y ⟶ T)
    {M F F' : Y.Modules} (q : M ⟶ F) (q' : M ⟶ F') [Epi q] [Epi q']
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)))
    (hgen' : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q')))
    (degreeCompat : f5sheaf_QuotIso ((Scheme.Modules.pushforward p).map q)
      ((Scheme.Modules.pushforward p).map q')) :
    f5sheaf_QuotIso q q' :=
  quotIso_of_pushforward_of_kernel_generated_aux p q q' hgen hgen' degreeCompat

example {Y T : Scheme.{0}} (p : Y ⟶ T)
    {M F F' : Y.Modules} (q : M ⟶ F) (q' : M ⟶ F') [Epi q] [Epi q']
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)))
    (hgen' : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q')))
    (degreeCompat : f5sheaf_QuotIso ((Scheme.Modules.pushforward p).map q)
      ((Scheme.Modules.pushforward p).map q')) :
    f5sheaf_QuotIso q q' :=
  quotIso_of_pushforward_of_kernel_generated p q q' hgen hgen' degreeCompat

/-- The restriction quotient of a line module determines the defining ideal.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, Hilbert-to-Quot
construction, and the identification of a closed immersion with its kernel ideal. -/
theorem ideal_eq_of_lineRestriction_quotIso {Y : Scheme.{0}} (I J : Y.IdealSheafData)
    (M : Y.Modules) (hM : f5_IsLocallyFreeOfRank 1 M)
    (compat : f5sheaf_QuotIso
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app M)) :
    I = J :=
  ideal_eq_of_lineRestriction_quotIso_aux I J M hM compat

example {Y : Scheme.{0}} (I J : Y.IdealSheafData)
    (M : Y.Modules) (hM : f5_IsLocallyFreeOfRank 1 M)
    (compat : f5sheaf_QuotIso
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app M)) :
    I = J :=
  ideal_eq_of_lineRestriction_quotIso I J M hM compat

end HodgeLean.Foundations.Library.Hilbert
