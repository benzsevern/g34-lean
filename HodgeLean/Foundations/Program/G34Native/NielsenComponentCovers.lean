module

public import HodgeLean.Foundations.Program.G34Native.NielsenCurveCovers

public import HodgeLean.Foundations.Program.G34Native.OrderedBranchPresentationData

@[expose] public section

/-! # Cover records over a specified tuple component and branch configurations

This is a family of individual marked covers. No analytic total space is asserted here.
-/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every entry on a tuple component is conjugate to an entry of the original tuple.
Source: Völklein, Groups as Galois Groups, Ch. 10; invariance of the class multiset. -/
theorem component_entry_isConj {G : Type} [Group G] {r : ℕ}
    {g g' : Fin r → G} (h : b4_SameComponent g g') (i : Fin r) :
    ∃ j, IsConj (g j) (g' i) := by
  have hc := b4_classes_of_sameComponent h
  have hm : ConjClasses.mk (g' i) ∈ b4_classes g' := by
    simp only [b4_classes, Multiset.mem_coe, List.mem_map, List.mem_ofFn]
    exact ⟨g' i, ⟨i, rfl⟩, rfl⟩
  rw [hc] at hm
  simp only [b4_classes, Multiset.mem_coe, List.mem_map, List.mem_ofFn] at hm
  obtain ⟨x, ⟨j, rfl⟩, hx⟩ := hm
  exact ⟨j, ConjClasses.mk_eq_mk_iff_isConj.mp hx⟩

/-- Nontrivial branch generators remain nontrivial throughout a tuple component.
Source: Völklein, Groups as Galois Groups, Ch. 10; invariance of the class multiset. -/
theorem component_root_nontrivial {G : Type} [Group G] {r : ℕ}
    {g g' : Fin r → G} (h : b4_SameComponent g g')
    (hne : ∀ j, g j ≠ 1) (i : Fin r) : g' i ≠ 1 := by
  intro hi
  have hc := b4_classes_of_sameComponent h
  have hm : ConjClasses.mk (g' i) ∈ b4_classes g' := by
    simp only [b4_classes, Multiset.mem_coe, List.mem_map, List.mem_ofFn]
    exact ⟨g' i, ⟨i, rfl⟩, rfl⟩
  rw [hc, hi] at hm
  simp only [b4_classes, Multiset.mem_coe, List.mem_map, List.mem_ofFn] at hm
  obtain ⟨x, ⟨j, rfl⟩, hx⟩ := hm
  exact hne j (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx))

/-- An index retains a tuple in the specified component and ordered distinct sphere points.
Source: Fried–Völklein, Math. Ann. 290 (1991), §1; Völklein, Ch. 10. -/
structure NielsenCoverIndex {G : Type} [Group G] {r : ℕ} (g : Fin r → G) where
  tuple : Fin r → G
  component : b4_SameComponent g tuple
  branch : Fin r → OnePoint ℂ
  distinct : Function.Injective branch
  presentation : Option (OrderedBranchPresentation branch) := none

/-- Select the B4 cover at the retained tuple and branch values.
Source: Forster, Theorem 8.4; `GaloisCurveCover.exists_of_nielsen`. -/
def NielsenCoverIndex.cover {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) : GaloisCurveCover G r :=
  Classical.choose (GaloisCurveCover.exists_of_nielsen hr s.tuple
    (b4_nielsen_of_sameComponent s.component hg)
    (component_root_nontrivial s.component hne) s.branch s.distinct)

/-- The selection retains the specified based generators and ordered branch values together.
Source: `GaloisCurveCover.exists_of_nielsen`. -/
theorem NielsenCoverIndex.cover_marking {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) :
    (s.cover hr hg hne).root = s.tuple ∧ (s.cover hr hg hne).branch = s.branch :=
  Classical.choose_spec (GaloisCurveCover.exists_of_nielsen hr s.tuple
    (b4_nielsen_of_sameComponent s.component hg)
    (component_root_nontrivial s.component hne) s.branch s.distinct)

end HodgeLean.Foundations.Program.G34Native
