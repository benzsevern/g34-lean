module

public import HodgeLean.Foundations.Program.PrymSelectedRealizationAgesInterfaces
public import HodgeLean.Papers.PapersArithmeticDefs
public import HodgeLean.Papers.PapersSupplyDefs
public import HodgeLean.Papers.PapersSupplyProofs

@[expose] public section



noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

theorem g32y_supplier_residue_sum {G : Type*} [Group G] [Finite G]
    {m : ℕ} [NeZero m] (H : Subgroup G) (χ : H →* Multiplicative (ZMod m))
    (gs : List G) (hs : IsSimpleExps m (papersExpsList H χ gs)) (u : (ZMod m)ˣ) :
    2 * ((papersExpsList H χ gs).map fun a : ℕ ↦
      ((((u : ZMod m) * (a : ZMod m)).val : ℚ) / m)).sum =
        (papersExpsList H χ gs).length := by
  apply g32y_simple_residue_sum _ _ hs u
  intro a ha
  rw [papersExpsList, Multiset.mem_toList, Multiset.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  simpa only [ZMod.natCast_zmod_val] using papersExpsTuple_ne_zero H χ gs b hb

end HodgeLean.Foundations.Program
