module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingFieldComparison
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalE1Adapter

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped Matrix UpperHalfPlane TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_smoothing_oriented_printed_logarithms_aux
    (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (A : Module.End ℂ (V.L.cFiber (boundary_cover 17 (fun _ ↦ z₀))))
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace (2 * hp_embed g34b_ω + 1))
    {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (positive meridian : Fin 17 → G)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j) (rev : Bool)
    (hpositive : ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed)
    (horiented : ∀ j, meridian j = (if rev then (positive j)⁻¹ else positive j) ^ c j)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1))
    (htransport : ∀ j,
      ((e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ)
        ∘ₗ ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) =
      -(((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ∘ₗ
        Matrix.toLin' (ρ (meridian j) - 1))) :
    let ε : ℤ := if rev then -1 else 1
    (ε = 1 ∨ ε = -1) ∧ (∀ j, 0 < c j) ∧
      (∀ j, ρ (meridian j) - 1 = g34b_Mlog hp_embed ε c j) ∧
      (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j))).map
        ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ≤
        LinearMap.range ((e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ) ∧
      (∀ x, ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)
        (Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j) x) =
        (-1 : ℂ) • ((e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ)
          (((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) x)) := by
  let ε : ℤ := if rev then -1 else 1
  let E := (A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap
  let M := Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j)
  let N := (e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ
  let L := fun j : Fin 17 ↦
    e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap
  have hsign : ε = 1 ∨ ε = -1 := by
    cases rev
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlogs (j : Fin 17) : ρ (meridian j) - 1 = g34b_Mlog hp_embed ε c j := by
    have hsq : (g34b_N j).map hp_embed * (g34b_N j).map hp_embed = 0 := by
      change hp_embed.mapMatrix (g34b_N j) * hp_embed.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 j j, map_zero]
    rw [horiented j]
    simpa only [ε, g34b_Mlog, Int.cast_smul_eq_zsmul ℂ] using
      oriented_pow_sub_one_of_sq_zero ρ (positive j) _ (hpositive j) hsq (c j) rev
  have hdiag : N = ∑ j, (L j).baseChange ℂ :=
    (congrArg (fun T ↦ T.baseChange ℂ) (boundary_diagonal_N V hw h0 z₀ hu)).trans
      (map_sum (Module.End.baseChangeHom ℚ ℂ _) _ _)
  have hcoord (j : Fin 17) (x : Fin 4 ⊕ Fin 4 → ℂ) :
      E (Matrix.toLin' (g34b_Mlog hp_embed ε c j) x) = -((L j).baseChange ℂ (E x)) := by
    have hj := congrArg (fun T : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] _ ↦ T x) (htransport j)
    rw [hlogs j] at hj
    change (L j).baseChange ℂ (E x) = -(E (Matrix.toLin' (g34b_Mlog hp_embed ε c j) x)) at hj
    exact neg_eq_iff_eq_neg.mp hj.symm
  have hsigned (x : Fin 4 ⊕ Fin 4 → ℂ) : E (M x) = (-1 : ℂ) • N (E x) := by
    rw [neg_one_smul, hdiag]
    calc
      E (M x) = ∑ j, E (Matrix.toLin' (g34b_Mlog hp_embed ε c j) x) := by
        simp only [M, map_sum, LinearMap.sum_apply]
      _ = ∑ j, -((L j).baseChange ℂ (E x)) :=
        Finset.sum_congr rfl (fun j _ ↦ hcoord j x)
      _ = -((∑ j, (L j).baseChange ℂ) (E x)) := by
        rw [LinearMap.sum_apply, Finset.sum_neg_distrib]
  change (ε = 1 ∨ ε = -1) ∧ (∀ j, 0 < c j) ∧
    (∀ j, ρ (meridian j) - 1 = g34b_Mlog hp_embed ε c j) ∧
    (LinearMap.range M).map E ≤ LinearMap.range N ∧
    (∀ x, E (M x) = (-1 : ℂ) • N (E x))
  refine ⟨hsign, hc, hlogs, ?_, hsigned⟩
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
  have hpreimage : N (-(E x)) = E (M x) :=
    (map_neg N (E x)).trans
      ((neg_one_smul ℂ (N (E x))).symm.trans (hsigned x).symm)
  exact (LinearMap.mem_range (f := N)).mpr ⟨-(E x), hpreimage⟩

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.marked_smoothing_oriented_printed_logarithms_aux
