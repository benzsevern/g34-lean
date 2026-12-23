module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsChecksProofs

/-! The selected period marking follows from the supplied ambient equivalence and operator compatibility. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Characterize the selected period marking by its inclusion into the ambient lattice.
Source: `saturatedImageEquivProjectorLattice` and `saturatedFactorMark`. -/
public theorem selectedFactorPeriodsOfAmbient_mark
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
        (markedPrintedGeometricPrymFamily.factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
    let k := s ⟨_, hmem b hb⟩
    let C := markedPrintedGeometricPrymFamily.cover k
    let P := markedPrintedGeometricPrymFamily.factor k
    letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
      b3_periodLattice_finite (Module.finrank_self ℂ)
    letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
    ∃ e : b63l_saturation (LinearMap.range (a b)) ≃+ P.lattice C,
      (∀ l, (e l : b3_periodLattice ℂ C.C) = ambient b hb (l : L.fiber b)) ∧
      ∀ l, selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb l =
        saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
          P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (by simp))
          (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
          (b3_intersectionForm_isRiemannForm (by simp) P.intersection P.intersection_spec)
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) (e l) :=
  selectedFactorPeriodsOfAmbient_mark_aux s r hmem L a ambient ha b hb

example := @selectedFactorPeriodsOfAmbient_mark

private def twiceInt : Module.End ℤ ℤ := LinearMap.id + LinearMap.id

private theorem twiceInt_apply (x : ℤ) : twiceInt x = x + x := rfl

example :
    (1 : ℤ) ∉ LinearMap.range twiceInt ∧
      ∃ (x : b63l_saturation (LinearMap.range twiceInt))
        (e : b63l_saturation (LinearMap.range twiceInt) ≃ₗ[ℤ]
          projectorLattice twiceInt.toAddMonoidHom 2),
        (x : ℤ) = 1 ∧ (e x : ℤ) = -1 := by
  have hsat : (1 : ℤ) ∈ b63l_saturation (LinearMap.range twiceInt) := by
    refine ⟨2, by decide, 1, ?_⟩
    rfl
  have hsq (y : ℤ) :
      twiceInt.toAddMonoidHom (twiceInt.toAddMonoidHom y) =
        2 • twiceInt.toAddMonoidHom y := by
    change twiceInt (twiceInt y) = 2 • twiceInt y
    exact twiceInt_apply _ |>.trans (two_nsmul _).symm
  let ambient : ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.neg ℤ
  have hcomm (x : ℤ) : ambient (twiceInt x) = twiceInt.toAddMonoidHom (ambient x) := by
    change -(twiceInt x) = twiceInt (-x)
    exact (map_neg twiceInt x).symm
  obtain ⟨e, he⟩ :=
    saturatedImageEquivProjectorLattice twiceInt twiceInt.toAddMonoidHom 2
      (by decide) hsq ambient hcomm
  refine ⟨?_, ⟨1, hsat⟩, e, rfl, he ⟨1, hsat⟩⟩
  rintro ⟨y, hy⟩
  rw [twiceInt_apply] at hy
  omega

#print axioms saturatedImageEquivProjectorLattice_aux
#print axioms saturatedImageEquivProjectorLattice
#print axioms selectedFactorPeriodsOfAmbient

end HodgeLean.Foundations.Program.G34Native
