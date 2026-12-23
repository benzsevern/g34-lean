module

public import HodgeLean.Foundations.Motives.CorrespondenceEtaleFibreRank
public import HodgeLean.Foundations.Motives.CorrespondenceOpenCycles
public import HodgeLean.Foundations.Program.SchoenCycleC1FibreCardTransportHelpers

@[expose] public section

/-! # Finite etale fibre cardinality and the original generic cycle degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual complex fibre counts the original residue-field degree
of an integral finite etale map.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.7. -/
theorem finite_etale_complex_fibre_card_eq_generic_degree
    (X Y : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsIntegral Y.left]
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] (y : ComplexPoint Y) :
    Nat.card ((Point.map f) ⁻¹' {y}) = a1p_degree f.left (genericPoint X.left) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y.left) (x := y.underlying) (U := ⊤) (by trivial)
  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
    have h := flat_image_mem_genericPoints f.left (genericPoint X.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have hygen : genericPoint Y.left ∈ U :=
    (genericPoint_specializes y.underlying).mem_open U.isOpen hy
  letI : Nonempty U := ⟨⟨_, hy⟩⟩
  letI : Nonempty (f.left ⁻¹ᵁ U) := ⟨⟨genericPoint X.left, by
    change f.left (genericPoint X.left) ∈ U
    rwa [hgen]⟩⟩
  let A := openScheme X (f.left ⁻¹ᵁ U)
  let B := openScheme Y U
  let g := HodgeLean.Foundations.Program.s2e_c11_restricted_over_morphism X Y f U
  letI : IsAffine B.left := hU
  letI : IsAffine A.left := hU.preimage f.left
  letI : Nonempty A.left := inferInstanceAs (Nonempty (f.left ⁻¹ᵁ U).toScheme)
  letI : Nonempty B.left := inferInstanceAs (Nonempty U.toScheme)
  letI : IsIntegral A.left := isIntegral_of_isOpenImmersion (f.left ⁻¹ᵁ U).ι
  letI : IsIntegral B.left := isIntegral_of_isOpenImmersion U.ι
  letI : IsFinite g.left := inferInstanceAs (IsFinite (f.left ∣_ U))
  letI : Etale g.left := inferInstanceAs (Etale (f.left ∣_ U))
  let yU := (openHomeomorph Y U).symm ⟨y, hy⟩
  have hyU : Point.map (openInclusion Y U) yU = y :=
    congrArg Subtype.val ((openHomeomorph Y U).apply_symm_apply ⟨y, hy⟩)
  have hg : g.left (genericPoint A.left) = genericPoint B.left := by
    have h := flat_image_mem_genericPoints g.left (genericPoint A.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have hc := HodgeLean.Foundations.Program.s2e_c1_restricted_complex_fibre_card X Y f U yU
  rw [hyU] at hc
  exact hc.symm.trans ((finite_etale_rank_eq_complex_fibre_card A B g yU).symm.trans
    ((affine_finrank_eq_degree g.left hg yU.underlying).trans
      (generic_degree_morphismRestrict f.left U)))

#print axioms finite_etale_complex_fibre_card_eq_generic_degree
end HodgeLean.Foundations.Motives
