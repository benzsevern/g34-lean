module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicUnitary
public import HodgeLean.Foundations.Program.G34Native.PrintedIrreducible

@[expose] public section

/-! # Schur scalars for the retained reflection representation -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Every complex matrix commuting with the actual printed representation is scalar.
Source: Serre, Linear Representations of Finite Groups, §2.2, Schur's lemma;
`printedRepresentation_irreducible`. -/
theorem printedMatrix_commutant_scalar (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : ∀ g : PrintedReflectionGroup, M * printedMatrix g = printedMatrix g * M) :
    M = M 0 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  letI := printedRepresentation_irreducible
  let f : Representation.IntertwiningMap printedRepresentation printedRepresentation :=
    { Matrix.toLin' M with
      isIntertwining' g := by
        change (Matrix.toLin' M).comp (Matrix.toLin' (printedMatrix g)) =
          (Matrix.toLin' (printedMatrix g)).comp (Matrix.toLin' M)
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
        exact congrArg Matrix.toLin' (hM g) }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := printedRepresentation)).surjective f
  have he : Matrix.toLin' M = c • LinearMap.id :=
    (congrArg Representation.IntertwiningMap.toLinearMap hc).symm
  have hm : M = c • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    apply Matrix.toLin'.injective
    simpa only [map_smul, Matrix.toLin'_one] using he
  have h00 : M 0 0 = c := by rw [hm]; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rwa [← h00] at hm

/-- The commutant of the conjugated coefficient-field representation is scalar over that
same field. Descent uses the fixed complex embedding, entry by entry.
Source: Serre, §2.2; `printedMatrix_commutant_scalar`. -/
theorem printedParabolic_commutant_conj (M : Matrix (Fin 6) (Fin 6) ParabolicK)
    (hM : ∀ g : PrintedReflectionGroup,
      M * (printedParabolicRepresentation g).map star =
        (printedParabolicRepresentation g).map star * M) :
    M = M 0 0 • (1 : Matrix (Fin 6) (Fin 6) ParabolicK) := by
  let R : ParabolicK →+* ℂ := (starRingEnd ℂ).comp hp_embed
  have hR : ∀ x, R (star x) = hp_embed x := fun x => by
    simp only [R, RingHom.comp_apply, hp_embed_star, starRingEnd_apply, star_star]
  have hmap : ∀ g, ((printedParabolicRepresentation g).map star).map R = printedMatrix g := by
    intro g
    rw [Matrix.map_map, ← printedParabolicRepresentation_evaluation]
    congr 1
    funext x
    exact hR x
  have hc : ∀ g, M.map R * printedMatrix g = printedMatrix g * M.map R := by
    intro g
    rw [← hmap, ← Matrix.map_mul, ← Matrix.map_mul, hM g]
  have hs := printedMatrix_commutant_scalar (M.map R) hc
  apply Matrix.ext
  intro i j
  apply R.injective
  have h := congrFun (congrFun hs i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  split_ifs at h ⊢ <;> simp_all

#print axioms printedMatrix_commutant_scalar
#print axioms printedParabolic_commutant_conj
end HodgeLean.Foundations.Program.G34Native
