module

public import HodgeLean.Foundations.Program.G34Native.PeripheralArcTransport

@[expose] public section

/-! # Naturality for a commuting square at retained base points -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A commuting square of actual maps retains the induced based homomorphism,
including both equalities used to fix the base points. -/
theorem peripheral_based_map_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(X, X)) (h : C(Y, Y)) (x : X)
    (hg : g x = x) (hh : h (f x) = f x) (hc : ∀ z, h (f z) = f (g z)) :
    (FundamentalGroup.mapOfEq h hh).comp (FundamentalGroup.map f x) =
      (FundamentalGroup.map f x).comp (FundamentalGroup.mapOfEq g hg) := by
  apply MonoidHom.ext
  intro p
  simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p.asHom f) h).cast hh.symm hh.symm =
    Path.Homotopic.Quotient.map ((Path.Homotopic.Quotient.map p.asHom g).cast hg.symm hg.symm) f
  rw [Path.Homotopic.Quotient.map_cast]
  obtain ⟨a, ha⟩ := Quotient.exists_rep p.asHom
  rw [← ha]
  apply congrArg (fun a : Path (f x) (f x) => (⟦a⟧ : Path.Homotopic.Quotient (f x) (f x)))
  apply Path.ext
  funext t
  exact hc (a t)

end HodgeLean.Foundations.Program.G34Native
