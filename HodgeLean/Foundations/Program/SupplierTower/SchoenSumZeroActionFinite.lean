module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenSumZeroActionFinite
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroActionGroup

/-! # Supplier-chart retype of `SchoenSumZeroActionFinite`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenSumZeroActionFinite` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The actual zero-sum product action subgroup is finite, including nonfaithful actions. -/
theorem s2_sumZeroActionGroup_finite {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    Finite (s2_sumZeroActionGroup S Y a e ha1 hamul h) := by
  let A : ((Fin h → ZMod S.m) × Equiv.Perm (Fin h)) →
      (g3_power Y h ⟶ g3_power Y h) := fun p => supplierChart_s2_action S Y a e h p.1 p.2
  letI : Finite (Set.range A) := (Set.finite_range A).to_subtype
  let F : s2_sumZeroActionGroup S Y a e ha1 hamul h → Set.range A := fun g =>
    ⟨g.val.asIso.hom, by
      obtain ⟨v, σ, _, hg⟩ := g.property
      exact ⟨(v, σ), hg.symm⟩⟩
  apply Finite.of_injective F
  intro f g hfg
  apply Subtype.ext
  apply Aut.ext
  apply Iso.ext
  exact congrArg Subtype.val hfg

end HodgeLean.Foundations.Program.SupplierTower
