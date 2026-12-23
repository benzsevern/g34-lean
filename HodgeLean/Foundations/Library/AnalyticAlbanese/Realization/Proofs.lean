module

public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.PeriodCoordinates
public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.Algebraization
public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.ProjectorImage

@[expose] public section

/-! # Cross-variety realization: proofs

Seven interfaces retain the two integral lattices and the specified rational action.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open AlgebraicTopology.Singular
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.AnalyticAlbanese.Realization

/-- Finite rational matrices have a positive common integral denominator.
Source: Birkenhake–Lange, Complex Abelian Varieties, §1.2; finite free lattice algebra. -/
theorem positive_denominator_aux {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℚ) :
    ∃ (N : ℕ) (B : Matrix (Fin n) (Fin m) ℤ), 0 < N ∧
      ∀ i j, (B i j : ℚ) = (N : ℚ) * T i j := by
  classical
  let d : Fin n × Fin m → ℕ := fun k ↦ (T k.1 k.2).den
  let N := ∏ k, d k
  have hd (k) : d k ∣ N := Finset.dvd_prod_of_mem d (Finset.mem_univ k)
  choose c hc using hd
  refine ⟨N, fun i j ↦ (c (i, j) : ℤ) * (T i j).num, ?_, ?_⟩
  · exact Finset.prod_pos (fun k _ ↦ (T k.1 k.2).den_pos)
  · intro i j
    have h := hc (i, j)
    change N = (T i j).den * c (i, j) at h
    rw [h, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm ((T i j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

example : ∃ B : Matrix (Fin 4) (Fin 2) ℤ,
    ∀ i j, (B i j : ℚ) = (2 : ℚ) * (if i.val = j.val then (1 / 2 : ℚ) else 0) := by
  refine ⟨fun i j ↦ if i.val = j.val then 1 else 0, ?_⟩
  intro i j
  by_cases h : i.val = j.val <;> simp [h]

/-- The evaluation pairing interchanges the lattice map and its contravariant dual.
Source: Birkenhake–Lange, §1.2 (dual rational representation). -/
theorem dual_action_aux {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℚ)
    (v : Fin m → ℚ) (a : Fin n → ℚ) :
    ∑ j, dualPullback T a j * v j = ∑ i, a i * (Matrix.toLin' T v) i := by
  classical
  simp only [dualPullback, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  ring

example (a : Fin 2 → ℚ) : dualPullback (1 : Matrix (Fin 2) (Fin 2) ℚ) a = a := by
  simp [dualPullback]

variable (X Y : Over (Spec ↧ℂ)) [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- A rational Hodge map yields a positive integral lattice map and its complex-linear lift.
Source: Birkenhake–Lange, §2.4; Theorem 1.4.1. -/
theorem complex_lift_aux (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (hT : (complexHolomorphicH1 Y).map ((periodAction X Y T).baseChange ℂ) ≤
      complexHolomorphicH1 X) :
    ∃ (N : ℕ) (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ)
      (A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ)),
      0 < N ∧ (∀ i j, (B i j : ℚ) = (N : ℚ) * T i j) ∧
      (∀ l : abelianPeriodLattice X,
        A l = (periodLatticeMap X Y B l : Fin (dim Y.left) → ℂ)) ∧
      ∀ v, A (Complex.I • v) = Complex.I • A v := by
  obtain ⟨N, B, hN, hB⟩ := positive_denominator_aux T
  have hU : (complexHolomorphicH1 Y).map
      (((N : ℚ) • periodAction X Y T).baseChange ℂ) ≤ complexHolomorphicH1 X := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.baseChange_smul, LinearMap.smul_apply]
    simpa only [IsScalarTower.algebraMap_smul] using
      (complexHolomorphicH1 X).smul_mem (algebraMap ℚ ℂ (N : ℚ)) (hT ⟨w, hw, rfl⟩)
  obtain ⟨A, hA⟩ := cross_hodge_lift X Y ((N : ℚ) • periodAction X Y T)
    (periodLatticeMap X Y B)
    (fun x l ↦ (integral_period_action X Y T N B hB x l).symm) hU
  exact ⟨N, B, A, hN, hB, hA, fun v ↦ map_smul A _ _⟩

example (A : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (v : Fin 1 → ℂ) :
    A (Complex.I • v) = Complex.I • A v := map_smul A _ _

/-- Projectivity algebraizes the specified integral complex-linear cross-variety map. Source: Serre, GAGA
(1956), §3, Proposition 13; `gagam_algebraize`; stage-one `faithful_group_reflection`. -/
theorem algebraize_integral_aux (A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ))
    (hA : ∀ l : abelianPeriodLattice X, A l ∈ abelianPeriodLattice Y) :
    ∃! f : X ⟶ Y, IsMonHom f ∧ ∀ v,
      Point.map f (Additive.toMul (complexExponential X (dim X.left) v)) =
        Additive.toMul (complexExponential Y (dim Y.left) (A v)) := by
  exact exponential_algebraization X Y A hA

example : IsMonHom (𝟙 X) := inferInstance

/-- The algebraized map has the exact loop, singular and rational H¹ normalization.
Source: Hatcher, Algebraic Topology, §3.1; Birkenhake–Lange, §1.2 and §2.4; `cupComparison`. -/
theorem singular_HQ_square_aux (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (N : ℕ) (hN : 0 < N)
    (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ)
    (hB : ∀ i j, (B i j : ℚ) = (N : ℚ) * T i j)
    (A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ))
    (hA : ∀ l : abelianPeriodLattice X,
      A l = (periodLatticeMap X Y B l : Fin (dim Y.left) → ℂ))
    (f : X ⟶ Y) (hf : ∀ v,
      Point.map f (Additive.toMul (complexExponential X (dim X.left) v)) =
        Additive.toMul (complexExponential Y (dim Y.left) (A v))) :
    (∀ (l : abelianPeriodLattice X) (t : UnitAddCircle),
      Point.map f (abelianLatticeLoop X l t) =
        abelianLatticeLoop Y (periodLatticeMap X Y B l) t) ∧
    homPullback f 1 = (N : ℚ) • periodAction X Y T ∧
    ∀ x : HQ Y 1,
      cohomologyMap ℚ 1 (TopCat.ofHom (Point.continuousMap f)) (cupComparison Y 1 x) =
        cupComparison X 1 ((N : ℚ) • periodAction X Y T x) := by
  have hloop (l : abelianPeriodLattice X) :
      (Point.continuousMap f).comp (abelianLatticeLoop X l) =
        abelianLatticeLoop Y (periodLatticeMap X Y B l) := by
    apply ContinuousMap.ext
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H t =>
      change Point.map f (Additive.toMul (oneParameterSubgroup X (dim X.left)
          (l : Fin (dim X.left) → ℂ) t)) =
        Additive.toMul (oneParameterSubgroup Y (dim Y.left)
          (periodLatticeMap X Y B l : Fin (dim Y.left) → ℂ) t)
      rw [← complexExponential_smul, ← complexExponential_smul, hf,
        LinearMap.map_smul_of_tower, hA]
  have hp : homPullback f 1 = (N : ℚ) • periodAction X Y T := by
    apply LinearMap.ext
    intro x
    apply abelianPeriod_injective X
    funext l
    rw [LinearMap.smul_apply, ← integral_period_action X Y T N B hB]
    change loopPeriod (abelianLatticeLoop X l) (cupComparison X 1 (homPullback f 1 x)) =
      loopPeriod (abelianLatticeLoop Y (periodLatticeMap X Y B l)) (cupComparison Y 1 x)
    have hc : cupComparison X 1 (homPullback f 1 x) =
        cohomologyMap ℚ 1 (TopCat.ofHom (Point.continuousMap f)) (cupComparison Y 1 x) := by
      simp [homPullback]
    rw [hc, ← loopPeriod_comp, hloop]
  refine ⟨fun l t ↦ ContinuousMap.congr_fun (hloop l) t, hp, ?_⟩
  intro x
  rw [← LinearMap.smul_apply, ← hp]
  simp [homPullback]

example (f : X ⟶ Y) (x : HQ Y 1) :
    cupComparison X 1 (homPullback f 1 x) =
      cohomologyMap ℚ 1 (TopCat.ofHom (Point.continuousMap f)) (cupComparison Y 1 x) := by
  simp [homPullback]

/-- Realize an arbitrary specified rational Hodge map, with its positive multiplier and actual dual matrix.
Source: Birkenhake–Lange, §2.4 (rational Hodge realization), §1.2 (dual representation). -/
theorem rational_realization_aux (E : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (hE : (complexHolomorphicH1 Y).map (E.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    ∃ (N : ℕ) (f : X ⟶ Y)
      (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ),
      0 < N ∧ IsMonHom f ∧ periodAction X Y T = E ∧
      homPullback f 1 = (N : ℚ) • E := by
  obtain ⟨T, hT⟩ := exists_period_matrix X Y E
  obtain ⟨N, B, A, hN, hB, hA, _⟩ := complex_lift_aux X Y T (by simpa only [hT] using hE)
  obtain ⟨f, ⟨hmon, hf⟩, _⟩ := algebraize_integral_aux X Y A
    (fun l ↦ by rw [hA]; exact (periodLatticeMap X Y B l).property)
  have hp := (singular_HQ_square_aux X Y T N hN B hB A hA f hf).2.1
  exact ⟨N, f, T, hN, hmon, hT, by simpa only [hT] using hp⟩

example : homPullback (𝟙 X) 1 = (1 : ℚ) • (LinearMap.id : Module.End ℚ (HQ X 1)) := by
  rw [spec_homPullback_id, one_smul]

omit [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] in
/-- A rank-two rational Hodge projector selects an elliptic subvariety and a scaled algebraic retraction. Source:
Birkenhake–Lange, §2.4 and §5.3 (rational Hodge substructures and abelian subvarieties); Mumford, Abelian Varieties,
§19. -/
theorem selected_elliptic_aux (P : Module.End ℚ (HQ X 1)) (hP : P.comp P = P)
    (hrank : Module.finrank ℚ P.range = 2)
    (hH : (complexHolomorphicH1 X).map (P.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    ∃ (Z : Over (Spec ↧ℂ)) (gZ : GrpObj Z)
      (hInt : IsIntegral Z.left) (hSm : Smooth Z.hom) (hPr : IsProjective Z.hom),
      letI := gZ
      letI := hInt
      letI := hSm
      letI := hPr
      ∃ (i : Z ⟶ X) (p : X ⟶ Z) (N : ℕ),
        dim Z.left = 1 ∧ 0 < N ∧ IsMonHom i ∧ IsMonHom p ∧
        IsClosedImmersion i.left ∧ i ≫ p = (𝟙 Z) ^ N ∧
        homPullback (p ≫ i) 1 = (N : ℚ) • P := by
  obtain ⟨N, f, _, hN, hmon, _, hf⟩ := rational_realization_aux X X P hH
  letI : IsMonHom f := hmon
  exact scaled_projector_image X P hP hrank f N hN hf

example (Z : Over (Spec ↧ℂ)) [GrpObj Z] (i : Z ⟶ X) (p : X ⟶ Z)
    (h : i ≫ p = 𝟙 Z) : (i ≫ p) ≫ i = i := by rw [h, Category.id_comp]

end HodgeLean.Foundations.AnalyticAlbanese.Realization
