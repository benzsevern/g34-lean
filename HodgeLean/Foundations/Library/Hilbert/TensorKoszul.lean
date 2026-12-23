module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

@[expose] public section

/-! # Tensor-word resolution for commuting coordinate multiplications

The unnormalized tensor-word complex has the usual insertion contraction
wherever one coordinate is invertible. It supplies every higher coordinate
relation, with no exterior-power identifications needed.
-/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert

/-- Coefficients indexed by coordinate words of the indicated length.
Source: the unnormalized Koszul resolution, insertion contraction. -/
@[reducible] def CoordinateWords (ι : Type) (V : Type) : ℕ → Type
  | 0 => V
  | k + 1 => ι → CoordinateWords ι V k

namespace CoordinateWords
variable {ι V W U : Type}
@[reducible] instance acg [AddCommGroup V] : (k : ℕ) → AddCommGroup (CoordinateWords ι V k)
  | 0 => inferInstanceAs (AddCommGroup V)
  | k + 1 => by
    letI := acg k
    exact Pi.addCommGroup
@[reducible] instance mod [AddCommGroup V] [Module ℂ V] : (k : ℕ) → Module ℂ (CoordinateWords ι V k)
  | 0 => inferInstanceAs (Module ℂ V)
  | k + 1 => by
    letI := mod k
    exact Pi.module _ _ _

/-- Apply a linear map to every word coefficient. -/
@[reducible] def map [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) : (k : ℕ) → CoordinateWords ι V k →ₗ[ℂ] CoordinateWords ι W k
  | 0 => f
  | k + 1 => LinearMap.pi fun j => (map f k).comp (LinearMap.proj j)

@[simp] theorem map_succ [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (k : ℕ) (x : CoordinateWords ι V (k + 1)) (j : ι) :
    map f (k + 1) x j = map (ι := ι) f k (x j) := rfl

@[simp] theorem map_comp [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] U) (k : ℕ)
    (x : CoordinateWords ι V k) : map (ι := ι) g k (map (ι := ι) f k x) = map (ι := ι) (g.comp f) k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact funext fun j => ih (x j)

theorem map_injective [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (k : ℕ) :
    Function.Injective (map (ι := ι) f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fun x y h => funext fun j => ih (congrFun h j)

theorem map_surjective [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f) (k : ℕ) :
    Function.Surjective (map (ι := ι) f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro y
    choose x hx using fun j => ih (y j)
    exact ⟨x, funext hx⟩
end CoordinateWords

section Differential
variable {ι : Type} [Fintype ι]
variable {V : ℤ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
variable (X : ∀ t, ι → V t →ₗ[ℂ] V (t + 1))

/-- The coordinate-word differential, alternating deletion of one letter.
Source: the Koszul differential for commuting coordinates. -/
@[reducible] def wordDifferential (X : ∀ t, ι → V t →ₗ[ℂ] V (t + 1)) (t : ℤ) : (k : ℕ) →
    CoordinateWords ι (V t) (k + 1) →ₗ[ℂ] CoordinateWords ι (V (t + 1)) k
  | 0 => ∑ j, (X t j).comp (LinearMap.proj j)
  | k + 1 => LinearMap.pi fun j =>
      (∑ l, (CoordinateWords.map (ι := ι) (X t l) k).comp
        ((LinearMap.proj (R := ℂ) (φ := fun _ : ι => CoordinateWords ι (V t) k) j).comp
          (LinearMap.proj (R := ℂ) (φ := fun _ : ι => CoordinateWords ι (V t) (k + 1)) l))) -
      (wordDifferential X t k).comp (LinearMap.proj j)

@[simp] theorem wordDifferential_zero (t : ℤ) (a : CoordinateWords ι (V t) 1) :
    wordDifferential X t 0 a = ∑ j, X t j (a j) := by
  simp only [wordDifferential, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

@[simp] theorem wordDifferential_succ (t : ℤ) (k : ℕ)
    (a : CoordinateWords ι (V t) (k + 1 + 1)) (j : ι) :
    wordDifferential X t (k + 1) a j =
      (∑ l, CoordinateWords.map (ι := ι) (X t l) k (a l j)) - wordDifferential X t k (a j) := by
  simp only [wordDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

variable (hcomm : ∀ t i j, (X (t + 1) i).comp (X t j) = (X (t + 1) j).comp (X t i))
include hcomm in
theorem wordDifferential_coordinate (t : ℤ) (k : ℕ) (j : ι)
    (a : CoordinateWords ι (V t) (k + 1)) :
    CoordinateWords.map (ι := ι) (X (t + 1) j) k (wordDifferential X t k a) =
      wordDifferential X (t + 1) k (CoordinateWords.map (ι := ι) (X t j) (k + 1) a) := by
  induction k with
  | zero =>
    simp only [CoordinateWords.map, wordDifferential, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact LinearMap.congr_fun (hcomm t j l) (a l)
  | succ k ih =>
    funext l
    simp only [CoordinateWords.map, wordDifferential, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, map_sub, map_sum]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [CoordinateWords.map_comp, hcomm]

theorem wordDifferential_succ_eq (t : ℤ) (k : ℕ)
    (a : CoordinateWords ι (V t) (k + 1 + 1)) :
    wordDifferential X t (k + 1) a =
      (∑ l, CoordinateWords.map (ι := ι) (X t l) (k + 1) (a l)) -
        (fun j => wordDifferential X t k (a j)) := by
  funext j
  simp only [wordDifferential, CoordinateWords.map, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply]

include hcomm in
theorem wordDifferential_sq (t : ℤ) (k : ℕ)
    (a : CoordinateWords ι (V t) (k + 1 + 1)) :
    wordDifferential X (t + 1) k (wordDifferential X t (k + 1) a) = 0 := by
  induction k with
  | zero =>
    rw [wordDifferential_succ_eq X t, map_sub, map_sum]
    simp_rw [← wordDifferential_coordinate X hcomm]
    simp only [CoordinateWords.map, wordDifferential, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, sub_self]
  | succ k ih =>
    rw [wordDifferential_succ_eq X t, map_sub, map_sum]
    simp_rw [← wordDifferential_coordinate X hcomm]
    apply sub_eq_zero.mpr
    funext j
    rw [wordDifferential_succ]
    have hz : wordDifferential X (t + 1) k (wordDifferential X t (k + 1) (a j)) = 0 :=
      ih (a j)
    rw [hz, sub_zero]
    rw [Finset.sum_apply]
    rfl
include hcomm in
/-- An invertible coordinate contracts every positive tensor-word relation.
Source: the insertion contraction of the Koszul resolution on a coordinate chart. -/
theorem wordDifferential_exact (t : ℤ) (k : ℕ) (p : ι)
    (hp : ∀ t, Function.Bijective (X t p))
    (b : CoordinateWords ι (V (t + 1)) (k + 1))
    (hb : wordDifferential X (t + 1) k b = 0) :
    ∃ a, wordDifferential X t (k + 1) a = b := by
  classical
  obtain ⟨a, ha⟩ := CoordinateWords.map_surjective (ι := ι) (X t p) (hp t).2 (k + 1) b
  have hda : wordDifferential X t k a = 0 := by
    apply CoordinateWords.map_injective (ι := ι) (X (t + 1) p) (hp (t + 1)).1 k
    rw [map_zero, wordDifferential_coordinate X hcomm, ha, hb]
  refine ⟨Pi.single (M := fun _ : ι => CoordinateWords ι (V t) (k + 1)) p a, ?_⟩
  rw [wordDifferential_succ_eq]
  have hs : (∑ l, CoordinateWords.map (ι := ι) (X t l) (k + 1) (Pi.single (M := fun _ : ι => CoordinateWords ι (V t) (k + 1)) p a l)) = b := by
    rw [Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, ha]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · intro h; exact (h (Finset.mem_univ p)).elim
  rw [hs]
  have hz : (fun j => wordDifferential X t k (Pi.single (M := fun _ : ι => CoordinateWords ι (V t) (k + 1)) p a j)) = 0 := by
    funext j
    by_cases hj : j = p
    · subst j; rw [Pi.single_eq_same, hda]; rfl
    · rw [Pi.single_eq_of_ne hj, map_zero]; rfl
  rw [hz, sub_zero]

#print axioms CoordinateWords
#print axioms CoordinateWords.map
#print axioms wordDifferential
#print axioms wordDifferential_coordinate
#print axioms wordDifferential_sq
#print axioms wordDifferential_exact
end Differential
end HodgeLean.Foundations.Library.Hilbert
