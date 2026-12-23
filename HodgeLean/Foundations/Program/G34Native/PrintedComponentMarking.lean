module

public import HodgeLean.Foundations.Program.G34Native.PrintedMonodromy
public import HodgeLean.Foundations.Program.G34Native.NielsenComponentCovers

@[expose] public section

/-! # The matrix Nielsen marking throughout the printed component -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Membership of every realized group element in the matrix group.
Source: `printedMatrix_range`. -/
theorem printedMatrix_mem (g : PrintedReflectionGroup) : printedMatrix g ∈ g34h_G := by
  change printedMatrix g ∈ (g34h_G : Set _)
  rw [← printedMatrix_range]
  exact ⟨g, rfl⟩

/-- The matrix conjugacy relation is the actual group conjugacy relation.
Source: G34 v1.5, Section 9; faithfulness and the exact image of `printedMatrix`. -/
theorem printedMatrix_conjugacy (a b : PrintedReflectionGroup) :
    g34h_ConjIn (printedMatrix a) (printedMatrix b) ↔ IsConj a b := by
  constructor
  · rintro ⟨M, hM, N, hN, hMN, he⟩
    have hMr : M ∈ Set.range printedMatrix := by rw [printedMatrix_range]; exact hM
    obtain ⟨x, rfl⟩ := hMr
    have hNr : N ∈ Set.range printedMatrix := by rw [printedMatrix_range]; exact hN
    obtain ⟨y, rfl⟩ := hNr
    have hxy : x * y = 1 := printedMatrix_injective (by rw [map_mul, map_one]; exact hMN)
    have hy : y = x⁻¹ := by
      calc
        y = (x⁻¹ * x) * y := by simp
        _ = x⁻¹ := by rw [mul_assoc, hxy, mul_one]
    apply isConj_iff.mpr
    refine ⟨x, printedMatrix_injective ?_⟩
    rw [map_mul, map_mul, ← hy]
    exact he.symm
  · intro h
    obtain ⟨x, hx⟩ := isConj_iff.mp h
    refine ⟨printedMatrix x, printedMatrix_mem x, printedMatrix x⁻¹,
      printedMatrix_mem x⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel, map_one]
    · rw [← map_mul, ← map_mul, hx]

/-- A group Nielsen tuple of involutions generates exactly the matrix monoid.
Source: Völklein, Ch. 2; closure induction through the faithful realization. -/
theorem printedMatrix_generation (g : Fin 20 → PrintedReflectionGroup)
    (hg : b4_Nielsen g) (hinv : ∀ j, (g j)⁻¹ = g j) :
    Submonoid.closure (Set.range (fun j ↦ printedMatrix (g j))) = g34h_G := by
  apply le_antisymm
  · exact Submonoid.closure_le.mpr (by rintro _ ⟨j, rfl⟩; exact printedMatrix_mem _)
  · intro M hM
    have hMr : M ∈ Set.range printedMatrix := by rw [printedMatrix_range]; exact hM
    obtain ⟨a, rfl⟩ := hMr
    have both : ∀ x ∈ Subgroup.closure (Set.range g),
        printedMatrix x ∈ Submonoid.closure (Set.range (fun j ↦ printedMatrix (g j))) ∧
        printedMatrix x⁻¹ ∈ Submonoid.closure (Set.range (fun j ↦ printedMatrix (g j))) := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [hinv]
        exact ⟨Submonoid.subset_closure ⟨j, rfl⟩, Submonoid.subset_closure ⟨j, rfl⟩⟩
      | one => simp only [inv_one, map_one]; exact ⟨one_mem _, one_mem _⟩
      | mul x y hx hy ihx ihy =>
        rw [map_mul, mul_inv_rev, map_mul]
        exact ⟨mul_mem ihx.1 ihy.1, mul_mem ihy.2 ihx.2⟩
      | inv x hx ih => simpa only [inv_inv] using And.symm ih
    exact (both a (by rw [hg.2]; trivial)).1

/-- Each based generator is conjugate to the first printed reflection.
Source: G34 v1.5, Section 9; `g34h_tuple_nielsen`. -/
theorem printedMonodromy_conjugacy (j : Fin 20) :
    IsConj (printedGenerator 0) (printedMonodromy j) := by
  apply (printedMatrix_conjugacy _ _).mp
  change g34h_ConjIn (g34h_classRep skelg34_omega j) (g34h_tuple skelg34_omega j)
  exact g34h_tuple_nielsen.1 j

/-- Conjugacy to the first reflection persists on the tuple component.
Source: Völklein, Ch. 10; `component_entry_isConj`. -/
theorem printedComponent_conjugacy (g : Fin 20 → PrintedReflectionGroup)
    (h : b4_SameComponent printedMonodromy g) (j : Fin 20) :
    IsConj (printedGenerator 0) (g j) := by
  obtain ⟨k, hk⟩ := component_entry_isConj h j
  exact (printedMonodromy_conjugacy k).trans hk

/-- Every element conjugate to the first reflection is its own inverse.
Source: G34 v1.5, Section 9, order-two reflections. -/
theorem printedReflectionClass_inverse (a : PrintedReflectionGroup)
    (ha : IsConj (printedGenerator 0) a) : a⁻¹ = a := by
  have hs : printedGenerator 0 ^ 2 = 1 := by
    apply printedMatrix_injective
    rw [pow_two, map_mul, map_one, printedGenerator_matrix]
    exact g34h_refl_sq skelg34_omega g34h_omega_sq_add 0
  have hj := ha.pow 2
  rw [hs] at hj
  have hj' : a * a = 1 := by simpa only [pow_two] using isConj_one_right.mp hj
  calc
    a⁻¹ = a⁻¹ * (a * a) := by rw [hj', mul_one]
    _ = a := by rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- The matrix marking stays in the printed Nielsen class on the whole tuple component.
Source: G34 v1.5, Section 9; Völklein, Ch. 10, invariance of Nielsen classes. -/
theorem printedComponent_matrix_nielsen (g : Fin 20 → PrintedReflectionGroup)
    (h : b4_SameComponent printedMonodromy g) :
    g34h_Nielsen (fun j ↦ printedMatrix (g j)) := by
  have hg := b4_nielsen_of_sameComponent h printedMonodromy_nielsen
  have hc := printedComponent_conjugacy g h
  refine ⟨?_, ?_, printedMatrix_generation g hg (fun j ↦
    printedReflectionClass_inverse (g j) (hc j))⟩
  · intro j
    change g34h_ConjIn (printedMatrix (printedGenerator 0)) (printedMatrix (g j))
    exact (printedMatrix_conjugacy _ _).mpr (hc j)
  · simpa only [map_list_prod, List.map_ofFn, map_one, Function.comp_def] using congrArg printedMatrix hg.1

#print axioms printedMatrix_conjugacy
#print axioms printedMatrix_generation
#print axioms printedComponent_matrix_nielsen
end HodgeLean.Foundations.Program.G34Native
