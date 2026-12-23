module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootOrbitSeparation
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicMonodromy
public import HodgeLean.Foundations.Program.G34Native.EquivariantCellularCharacterEquiv

@[expose] public section

/-! # The retained root coordinate of actual equivariant cellular classes -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The first printed root functional over the original coefficient field.
Source: G34 v1.5, Appendix A. -/
def printedRootFunctional : (Fin 6 → ParabolicK) →ₗ[ParabolicK] ParabolicK where
  toFun x := g34h_root (-1 - g34b_ω) 0 ⬝ᵥ x
  map_add' x y := dotProduct_add _ x y
  map_smul' a x := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

/-- Evaluation in the fixed complex embedding preserves the root functional.
Source: G34 v1.5, Appendix A; `parabolic_root_map`. -/
theorem printedRootFunctional_embedding (x : Fin 6 → ParabolicK) :
    hp_embed (printedRootFunctional x) =
      printedComplexRootFunctional (fun i => hp_embed (x i)) := by
  change hp_embed (g34h_root (-1 - g34b_ω) 0 ⬝ᵥ x) =
    g34h_root (-1 - skelg34_omega) 0 ⬝ᵥ (fun i => hp_embed (x i))
  simp only [dotProduct,
    map_sum, map_mul, parabolic_root_map, map_sub, map_neg, map_one,
    parabolic_embedding_omega]

/-- The same root coordinate detects every vector through the original field-level orbit.
Source: `printedComplexRootFunctional_orbit_separates` and the fixed field embedding. -/
theorem printedRootFunctional_orbit_separates (x : Fin 6 → ParabolicK)
    (hx : ∀ h : PrintedReflectionGroup,
      printedRootFunctional (printedParabolicRepresentation h *ᵥ x) = 0) : x = 0 := by
  have hz : (fun i => hp_embed (x i)) = 0 := by
    apply printedComplexRootFunctional_orbit_separates
    intro h
    have hh := congrArg hp_embed (hx h)
    rw [printedRootFunctional_embedding, map_zero] at hh
    have he : (fun i => hp_embed ((printedParabolicRepresentation h *ᵥ x) i)) =
        printedRepresentation h (fun i => hp_embed (x i)) := by
      funext i
      have hm : (printedParabolicRepresentation h).map hp_embed = printedMatrix h :=
        printedParabolicRepresentation_evaluation h
      rw [RingHom.map_mulVec, hm]
      rfl
    rwa [he] at hh
  funext i
  apply hp_embed.injective
  exact (congrFun hz i).trans (map_zero hp_embed).symm

/-- Extract the specified root coordinate after evaluation on the actual integral cycles.
Source: G34 v1.5, Proposition 7.1, the primitive reflection coordinate. -/
def printedRootCharacter {r : ℕ} (g : Fin r → PrintedReflectionGroup) :
    hg_eqH1 printedParabolicRepresentation g →ₗ[ParabolicK]
      (hg2_H1 ℤ g →ₗ[ℤ] ParabolicK) where
  toFun c := (printedRootFunctional.restrictScalars ℤ).comp
    (equivariantCellularCharacters printedParabolicRepresentation g c)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    change printedRootFunctional (equivariantCellularCharacters printedParabolicRepresentation g
      (a + b) z) = _
    simp only [map_add, LinearMap.add_apply]
    rfl
  map_smul' a b := by
    apply LinearMap.ext
    intro z
    change printedRootFunctional (equivariantCellularCharacters printedParabolicRepresentation g
      (a • b) z) = _
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rfl

/-- The retained root coordinate loses no equivariant cohomology class.
Source: Brown, Cohomology of Groups, Ch. III, §5;
`printedRootFunctional_orbit_separates`. -/
theorem printedRootCharacter_injective {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (hp : (List.ofFn g).prod = 1) : Function.Injective (printedRootCharacter g) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro c hc
  apply equivariantCellularCharacters_injective printedParabolicRepresentation g hp
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [map_zero]
  apply LinearMap.ext
  intro z
  change equivariantCellularCharacters printedParabolicRepresentation g c z = 0
  apply printedRootFunctional_orbit_separates
  intro h
  rw [← equivariantCellularCharacters_act]
  exact LinearMap.congr_fun hc (hg2_H1act ℤ g h z)

#print axioms printedRootFunctional
#print axioms printedRootFunctional_embedding
#print axioms printedRootFunctional_orbit_separates
#print axioms printedRootCharacter
#print axioms printedRootCharacter_injective
end HodgeLean.Foundations.Program.G34Native
