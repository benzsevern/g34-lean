module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateResolution

@[expose] public section

/-! # The coordinate-word resolution on native Čech cochains -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

variable {n : ℕ} (D : GradedModule ℂ n)

/-- Alternating coordinate deletion on words of Čech cochains. -/
abbrev wordHorizontal (t : ℤ) (k i : ℕ) :=
  wordDifferential (coordinateCochain D i) t k

/-- The Čech differential applied to every word coefficient. -/
abbrev wordVertical (t : ℤ) (k i : ℕ) :=
  CoordinateWords.map (ι := Fin (n + 1)) (GradedModule.d (D.shift t) i) k

/-- Čech restriction and coordinate deletion commute. -/
theorem word_square_commutes (t : ℤ) (k i : ℕ)
    (a : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift t) i) (k + 1)) :
    wordVertical D (t + 1) k i (wordHorizontal D t k i a) =
      wordHorizontal D t k (i + 1) (wordVertical D t (k + 1) i a) := by
  exact wordDifferential_natural (coordinateCochain D i) (coordinateCochain D (i + 1))
    (fun t => GradedModule.d (D.shift t) i)
    (fun t j => GradedModule.Hom.cochainMap_comm (coordinateTwistHom D t j) i) t k a

/-- Evaluation on a chart commutes with coordinate deletion. -/
theorem wordHorizontal_evaluate (t : ℤ) (k i : ℕ) (s : Idx n i)
    (a : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift t) i) (k + 1)) :
    CoordinateWords.evaluate (ι := Fin (n + 1))
      (V := fun s : Idx n i => GradedModule.sec (D.shift (t + 1)) (Idx.img n s)) s k
      (wordHorizontal D t k i a) =
    wordDifferential (fun t j => coordinateSection D t (Idx.img n s) j) t k
      (CoordinateWords.evaluate (ι := Fin (n + 1))
        (V := fun s : Idx n i => GradedModule.sec (D.shift t) (Idx.img n s)) s (k + 1) a) := by
  exact wordDifferential_natural (coordinateCochain D i)
    (fun t j => coordinateSection D t (Idx.img n s) j)
    (fun _ => LinearMap.proj s) (fun _ _ => rfl) t k a

/-- Every coordinate-word relation lifts on the full Čech cochain space.
Source: the local insertion contraction on the standard affine cover;
Hartshorne III.4–5, the coordinate Koszul argument. -/
theorem wordHorizontal_exact (t : ℤ) (k i : ℕ)
    (b : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift (t + 1)) i) (k + 1))
    (hb : wordHorizontal D (t + 1) k i b = 0) :
    ∃ a, wordHorizontal D t (k + 1) i a = b := by
  classical
  have hlift : ∀ s : Idx n i, ∃ a,
      wordDifferential (fun t j => coordinateSection D t (Idx.img n s) j) t (k + 1) a =
        CoordinateWords.evaluate (ι := Fin (n + 1))
          (V := fun s : Idx n i => GradedModule.sec (D.shift (t + 1)) (Idx.img n s))
          s (k + 1) b := by
    intro s
    have hp : s.1 0 ∈ Idx.img n s :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    apply wordDifferential_exact _ (fun t j l => by
      apply LinearMap.ext; intro a; exact coordinateSection_commute D t _ j l a) t k (s.1 0)
      (fun t => ⟨coordinateTwist_sec_injective D t _ hp,
        coordinateTwist_sec_surjective D t _ hp⟩)
    rw [← wordHorizontal_evaluate, hb, map_zero]
  choose a ha using hlift
  refine ⟨CoordinateWords.assemble (ι := Fin (n + 1))
    (V := fun s : Idx n i => GradedModule.sec (D.shift t) (Idx.img n s)) (k + 2) a, ?_⟩
  apply CoordinateWords.evaluate_ext (ι := Fin (n + 1))
    (V := fun s : Idx n i => GradedModule.sec (D.shift (t + 1)) (Idx.img n s)) (k + 1)
  intro s
  rw [wordHorizontal_evaluate, CoordinateWords.evaluate_assemble, ha]

theorem wordHorizontal_sq (t : ℤ) (k i : ℕ)
    (a : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift t) i) (k + 2)) :
    wordHorizontal D (t + 1) k i (wordHorizontal D t (k + 1) i a) = 0 :=
  wordDifferential_sq (coordinateCochain D i) (coordinateCochain_commute D i) t k a

namespace CoordinateWords
theorem map_zero_operator {ι V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (k : ℕ) (a : CoordinateWords ι V k) :
    map (ι := ι) (0 : V →ₗ[ℂ] W) k a = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact funext fun j => ih (a j)

theorem subsingleton_of_subsingleton {ι V : Type} [Subsingleton V] (k : ℕ) :
    Subsingleton (CoordinateWords ι V k) := by
  induction k with
  | zero => exact inferInstanceAs (Subsingleton V)
  | succ k ih =>
    haveI := ih
    exact inferInstanceAs (Subsingleton (ι → CoordinateWords ι V k))
end CoordinateWords

theorem wordVertical_sq (t : ℤ) (k i : ℕ)
    (a : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift t) i) k) :
    wordVertical D t k (i + 1) (wordVertical D t k i a) = 0 := by
  dsimp only [wordVertical]
  rw [CoordinateWords.map_comp, GradedModule.d_sq, CoordinateWords.map_zero_operator]

/-- Vanishing cohomology gives primitives for every closed word of cochains. -/
theorem wordPrimitive (t : ℤ) (k i : ℕ)
    [Subsingleton (GradedModule.H (D.shift t) (i + 1))]
    (a : CoordinateWords (Fin (n + 1)) (GradedModule.cochain (D.shift t) (i + 1)) k)
    (ha : wordVertical D t k (i + 1) a = 0) :
    ∃ b, wordVertical D t k i b = a := by
  induction k with
  | zero =>
    have hac : GradedModule.d (D.shift t) (i + 1) a = 0 := ha
    have hz : cechClass (D.shift t) (i + 1) ⟨a, hac⟩ = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  | succ k ih =>
    have hlift : ∀ j : Fin (n + 1), ∃ b, wordVertical D t k i b = a j := by
      intro j
      apply ih (a j)
      exact congrFun ha j
    choose b hb using hlift
    exact ⟨b, funext hb⟩

#print axioms word_square_commutes
#print axioms wordHorizontal_evaluate
#print axioms wordHorizontal_exact
#print axioms wordPrimitive
end HodgeLean.Foundations.Library.Hilbert
