module

public import HodgeLean.Papers.G32TransportDefs
public import HodgeLean.Papers.PrymTransportProofsInterfaces

@[expose] public section

/-! # Proof obligations for G32 isogeny transport -/

noncomputable section

set_option maxRecDepth 2000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations

namespace HodgeLean.Papers

@[simp] private theorem g32tr_exteriorCast_symm {V : Type*} [AddCommGroup V] [Module ℚ V]
    {m n : ℕ} (h : m = n) (w : ⋀[ℚ]^m V) :
    g32tr_exteriorCast h.symm (g32tr_exteriorCast h w) = w := by
  subst n
  rfl

end HodgeLean.Papers
