module

public import HodgeLean.Foundations.Library.Hilbert.RegularityCoordinateLift
public import HodgeLean.Foundations.Library.Hilbert.CechExactSequence
public import HodgeLean.Foundations.Library.Hilbert.NextToTop
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneExactness

@[expose] public section

/-! # One-step native regularity statements

Checked: hyperplane exactness on fractions, its cohomology sequence, persistence,
and multiplication. The quotient below is an actual graded module.
-/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Restriction of a native module to the coordinate hyperplane X_j = 0.
Source: Mumford, Lectures on Curves on an Algebraic Surface, Lecture 14. -/
def coordinateHyperplane {n : ℕ} (D : GradedModule ℂ n) (j : Fin (n + 1)) :
    GradedModule ℂ n :=
  D.quot (LinearMap.range (D.xMul j)) (by
    intro k a ha
    obtain ⟨b, rfl⟩ := ha
    refine ⟨D.xMul k b, ?_⟩
    exact LinearMap.congr_fun (D.xMul_comm j k) b)

/-- The actual quotient map onto the hyperplane restriction.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2. -/
def coordinateHyperplaneMap {n : ℕ} (D : GradedModule ℂ n) (j : Fin (n + 1)) :
    GradedModule.Hom D (coordinateHyperplane D j) where
  toLinearMap := (LinearMap.range (D.xMul j)).mkQ
  mem_grade _ a ha := ⟨a, ha, rfl⟩
  xMul_comm _ := rfl

/-- Multiplication by a linear equation with the displayed coefficients.
Source: Mumford, Lecture 14, a general hyperplane equation. -/
def linearEquationOperator {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) : D.M →ₗ[ℂ] D.M :=
  ∑ j, v j • D.xMul j

/-- Multiplication by the linear equation between adjacent twists.
Source: Nitsure §2, the hyperplane sequence. -/
def linearEquationTwistHom {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (t : ℤ) :
    GradedModule.Hom (D.shift t) (D.shift (t + 1)) where
  toLinearMap := linearEquationOperator D v
  mem_grade d a ha := by
    dsimp only [GradedModule.shift] at a ha ⊢
    change linearEquationOperator D v a ∈ D.grade (d + (t + 1))
    simp only [linearEquationOperator, LinearMap.sum_apply, LinearMap.smul_apply]

    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    change D.xMul j a ∈ D.grade (d + (t + 1))
    rw [← add_assoc]
    exact D.xMul_mem_grade j (d + t) a ha
  xMul_comm k := by
    change (linearEquationOperator D v).comp (D.xMul k) =
      (D.xMul k).comp (linearEquationOperator D v)
    apply LinearMap.ext
    intro a
    simp only [linearEquationOperator, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x => v j • x) (LinearMap.congr_fun (D.xMul_comm j k) a)

/-- The actual quotient by a general linear equation.
Source: Mumford, Lecture 14; Nitsure §2. -/
def linearHyperplane {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) : GradedModule ℂ n :=
  D.quot (LinearMap.range (linearEquationOperator D v)) (by
    intro k a ha
    obtain ⟨b, rfl⟩ := ha
    refine ⟨D.xMul k b, ?_⟩
    exact LinearMap.congr_fun ((linearEquationTwistHom D v 0).xMul_comm k) b)

/-- The quotient homomorphism for a general linear hyperplane.
Source: Nitsure §2, the hyperplane sequence. -/
def linearHyperplaneMap {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) : GradedModule.Hom D (linearHyperplane D v) where
  toLinearMap := (LinearMap.range (linearEquationOperator D v)).mkQ
  mem_grade _ a ha := ⟨a, ha, rfl⟩
  xMul_comm _ := rfl

/-- Checked: the hyperplane short exact sequence on every native cochain degree.
The strictness hypothesis says that a homogeneous multiple has a homogeneous
preimage, as holds for the homogeneous ideal modules used here.
Source: Mumford, Lecture 14, hyperplane sequence; Hartshorne III.4. -/
theorem hyperplane_cochain_exact_aux {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) (i : ℕ) :
    Function.Injective (GradedModule.Hom.cochainMap (linearEquationTwistHom D v t) i) ∧
    Function.Surjective (GradedModule.Hom.cochainMap
      ((linearHyperplaneMap D v).shift (t + 1)) i) ∧
    LinearMap.range (GradedModule.Hom.cochainMap (linearEquationTwistHom D v t) i) =
      LinearMap.ker (GradedModule.Hom.cochainMap
        ((linearHyperplaneMap D v).shift (t + 1)) i) := by
  classical
  let A := D.shift t
  let B := D.shift (t + 1)
  let C := (linearHyperplane D v).shift (t + 1)
  let f := linearEquationTwistHom D v t
  let g := (linearHyperplaneMap D v).shift (t + 1)
  have hfi : ∀ S, Function.Injective (GradedModule.Hom.secMap f S) := by
    intro S
    rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨c, hc, he⟩ := (GradedModule.sec_mk_eq B S).mp hxy
    apply (GradedModule.sec_mk_eq A S).mpr
    refine ⟨c, hc, hinj ?_⟩
    change f.toLinearMap _ = f.toLinearMap _
    rw [GradedModule.Hom.map_monMul, GradedModule.Hom.map_monMul]
    exact he
  have hgs : ∀ S, Function.Surjective (GradedModule.Hom.secMap g S) := by
    intro S
    rintro ⟨x⟩
    obtain ⟨a, ha, he⟩ := x.hnum
    refine ⟨GradedModule.sec.mk B S ⟨x.denExp, x.hden, a, ha⟩, ?_⟩
    apply (GradedModule.sec_mk_eq C S).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul C (0 + x.denExp) (g.toLinearMap a) =
      GradedModule.monMul C (0 + x.denExp) x.num
    exact congrArg _ he
  have hzero : ∀ a : A.M, g.toLinearMap (f.toLinearMap a) = 0 := by
    intro a
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  have hker : ∀ S (z : GradedModule.sec B S),
      GradedModule.Hom.secMap g S z = 0 →
      ∃ w, GradedModule.Hom.secMap f S w = z := by
    intro S
    rintro ⟨x⟩ hx
    obtain ⟨c, hc, he⟩ := (GradedModule.sec_mk_eq C S).mp hx
    change GradedModule.monMul C (c + 0) (g.toLinearMap x.num) =
      GradedModule.monMul C (c + x.denExp) 0 at he
    rw [add_zero, map_zero, ← GradedModule.Hom.map_monMul] at he
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    have hgr : a ∈ D.grade ((∑ j, ((c + x.denExp) j : ℤ)) + t) := by
      apply hstrict
      rw [ha]
      have hm := GradedModule.monMul_mem_grade B c _ x.num x.hnum
      change GradedModule.monMul B c x.num ∈ D.grade
        (((∑ j, (x.denExp j : ℤ)) + ∑ j, (c j : ℤ)) + (t + 1)) at hm
      convert hm using 1 <;>
        simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] <;> ring_nf <;> rfl
    refine ⟨GradedModule.sec.mk A S
      ⟨c + x.denExp, GradedModule.Frac.supp_add S hc x.hden, a, hgr⟩, ?_⟩
    apply (GradedModule.sec_mk_eq B S).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul B (0 + x.denExp) (linearEquationOperator D v a) =
      GradedModule.monMul B (0 + (c + x.denExp)) x.num
    rw [ha, zero_add, zero_add, ← GradedModule.monMul_add_apply, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact funext fun s => hfi _ (congrFun hab s)
  · intro z
    choose w hw using fun s => hgs (Idx.img n s) (z s)
    exact ⟨w, funext hw⟩
  · apply le_antisymm
    · rintro z ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext s
      obtain ⟨x, hx⟩ := Quotient.exists_rep (w s)
      change GradedModule.Hom.secMap g _ (GradedModule.Hom.secMap f _ (w s)) = 0
      rw [← hx]
      apply (GradedModule.sec_mk_eq C _).mpr
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul C (0 + 0) (g.toLinearMap (f.toLinearMap x.num)) =
        GradedModule.monMul C _ 0
      rw [hzero, map_zero, map_zero]
    · intro z hz
      have hs : ∀ s, ∃ w, GradedModule.Hom.secMap f (Idx.img n s) w = z s :=
        fun s => hker _ (z s) (congrFun (LinearMap.mem_ker.mp hz) s)
      choose w hw using hs
      exact ⟨w, funext hw⟩

/-- Checked: the connecting maps and the three exact positions of the native
hyperplane long exact sequence, including H⁰.
Source: Hartshorne III.4; Mumford, Lecture 14, hyperplane sequence. -/
theorem hyperplane_long_exact_aux {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) :
    ∃ δ : ∀ i, GradedModule.H ((linearHyperplane D v).shift (t + 1)) i →ₗ[ℂ]
        GradedModule.H (D.shift t) (i + 1),
      ∀ i,
        LinearMap.range (GradedModule.Hom.HMap (linearEquationTwistHom D v t) i) =
          LinearMap.ker (GradedModule.Hom.HMap
            ((linearHyperplaneMap D v).shift (t + 1)) i) ∧
        LinearMap.range (GradedModule.Hom.HMap
            ((linearHyperplaneMap D v).shift (t + 1)) i) = LinearMap.ker (δ i) ∧
        LinearMap.range (δ i) =
          LinearMap.ker (GradedModule.Hom.HMap (linearEquationTwistHom D v t) (i + 1)) := by
  let f := linearEquationTwistHom D v t
  let g := (linearHyperplaneMap D v).shift (t + 1)
  have hf := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).1
  have hg := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).2.1
  have hex := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).2.2
  exact ⟨cechConnecting f g hf hg hex, fun i =>
    ⟨cech_exact_middle f g hf hg hex i,
      cech_exact_connecting_right f g hf hg hex i,
      cech_exact_connecting_left f g hf hg hex i⟩⟩

/-- Checked: restriction to a regular hyperplane preserves m-regularity.
Source: Nitsure §2, Lemma 2.1 proof; Mumford, Lecture 14. -/
theorem hyperplane_restriction_regularity_aux {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (m : ℕ) (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift ((m : ℤ) - i)) i)) :
    ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((linearHyperplane D v).shift ((m : ℤ) - i)) i) := by
  intro i hi
  let t : ℤ := (m : ℤ) - i - 1
  have ht : t + 1 = (m : ℤ) - i := by dsimp [t]; omega
  have hti : t = (m : ℤ) - (i + 1 : ℕ) := by dsimp [t]; omega
  haveI : Subsingleton (GradedModule.H (D.shift (t + 1)) i) := by
    rw [ht]
    exact hreg i hi
  haveI : Subsingleton (GradedModule.H (D.shift t) (i + 1)) := by
    rw [hti]
    exact hreg (i + 1) (by omega)
  obtain ⟨δ, hδ⟩ := hyperplane_long_exact_aux D v hinj hstrict t
  have hsub : Subsingleton
      (GradedModule.H ((linearHyperplane D v).shift (t + 1)) i) := by
    apply subsingleton_of_forall_eq 0
    intro z
    have hz : z ∈ LinearMap.ker (δ i) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← (hδ i).2.1] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  rwa [ht] at hsub

/-- Checked: one-step persistence of native Castelnuovo–Mumford regularity.
Source: Nitsure §2, Lemma 2.1(b); Mumford, Lecture 14. -/
theorem native_regularity_successor_aux {n : ℕ} (D : GradedModule ℂ n)
    (m : ℕ) (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift ((m : ℤ) - i)) i)) :
    ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift (((m + 1 : ℕ) : ℤ) - i)) i) := by
  intro i hi
  haveI := hreg i hi
  have hs := (regular_coordinate_cohomology_surjective D (m : ℤ) hreg i).subsingleton
  have he : (((m + 1 : ℕ) : ℤ) - i) = (m : ℤ) - i + 1 := by push_cast; omega
  rwa [he]

/-- Checked: multiplication in the single regular degree. The finite coordinate sum
is the tensor multiplication by the standard basis of H⁰(O(1)).
Source: Nitsure §2, Lemma 2.1(a); Mumford, Lecture 14. -/
theorem native_regular_degree_multiplication_aux {n : ℕ} (D : GradedModule ℂ n)
    (m : ℕ) (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift ((m : ℤ) - i)) i)) :
    Function.Surjective (globalCoordinateSum D (m : ℤ)) := by
  have hs := regular_coordinate_cohomology_surjective D (m : ℤ) hreg 0
  have he : (m : ℤ) - (0 : ℕ) = (m : ℤ) := by omega
  rw [he] at hs
  intro q
  obtain ⟨b, hb⟩ := hs q
  refine ⟨b, ?_⟩
  simpa only [globalCoordinateSum, globalCoordinate, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply] using hb

#print axioms coordinateHyperplane
#print axioms coordinateHyperplaneMap
#print axioms linearEquationOperator
#print axioms linearEquationTwistHom
#print axioms linearHyperplane
#print axioms linearHyperplaneMap
#print axioms hyperplane_cochain_exact_aux
#print axioms hyperplane_long_exact_aux
#print axioms hyperplane_restriction_regularity_aux
#print axioms native_regularity_successor_aux
#print axioms native_regular_degree_multiplication_aux
end HodgeLean.Foundations.Library.Hilbert
