module

public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.Proofs

@[expose] public section

/-! # Cross-variety realization: basic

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
theorem positive_denominator {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℚ) :
    ∃ (N : ℕ) (B : Matrix (Fin n) (Fin m) ℤ), 0 < N ∧
      ∀ i j, (B i j : ℚ) = (N : ℚ) * T i j := positive_denominator_aux T

example : ∃ B : Matrix (Fin 4) (Fin 2) ℤ,
    ∀ i j, (B i j : ℚ) = (2 : ℚ) * (if i.val = j.val then (1 / 2 : ℚ) else 0) := by
  refine ⟨fun i j ↦ if i.val = j.val then 1 else 0, ?_⟩
  intro i j
  by_cases h : i.val = j.val <;> simp [h]

/-- The evaluation pairing interchanges the lattice map and its contravariant dual.
Source: Birkenhake–Lange, §1.2 (dual rational representation). -/
theorem dual_action {m n : ℕ} (T : Matrix (Fin n) (Fin m) ℚ)
    (v : Fin m → ℚ) (a : Fin n → ℚ) :
    ∑ j, dualPullback T a j * v j = ∑ i, a i * (Matrix.toLin' T v) i := dual_action_aux T v a

example (a : Fin 2 → ℚ) : dualPullback (1 : Matrix (Fin 2) (Fin 2) ℚ) a = a := by
  simp [dualPullback]

variable (X Y : Over (Spec ↧ℂ)) [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

/-- A rational Hodge map yields a positive integral lattice map and its complex-linear lift.
Source: Birkenhake–Lange, §2.4; Theorem 1.4.1. -/
theorem complex_lift (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (hT : (complexHolomorphicH1 Y).map ((periodAction X Y T).baseChange ℂ) ≤
      complexHolomorphicH1 X) :
    ∃ (N : ℕ) (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ)
      (A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ)),
      0 < N ∧ (∀ i j, (B i j : ℚ) = (N : ℚ) * T i j) ∧
      (∀ l : abelianPeriodLattice X,
        A l = (periodLatticeMap X Y B l : Fin (dim Y.left) → ℂ)) ∧
      ∀ v, A (Complex.I • v) = Complex.I • A v := complex_lift_aux X Y T hT

example (A : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (v : Fin 1 → ℂ) :
    A (Complex.I • v) = Complex.I • A v := map_smul A _ _

/-- Projectivity algebraizes the specified integral complex-linear cross-variety map. Source: Serre, GAGA
(1956), §3, Proposition 13; `gagam_algebraize`; stage-one `faithful_group_reflection`. -/
theorem algebraize_integral (A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ))
    (hA : ∀ l : abelianPeriodLattice X, A l ∈ abelianPeriodLattice Y) :
    ∃! f : X ⟶ Y, IsMonHom f ∧ ∀ v,
      Point.map f (Additive.toMul (complexExponential X (dim X.left) v)) =
        Additive.toMul (complexExponential Y (dim Y.left) (A v)) := algebraize_integral_aux X Y A hA

example : IsMonHom (𝟙 X) := inferInstance

/-- The algebraized map has the exact loop, singular and rational H¹ normalization.
Source: Hatcher, Algebraic Topology, §3.1; Birkenhake–Lange, §1.2 and §2.4; `cupComparison`. -/
theorem singular_HQ_square (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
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
        cupComparison X 1 ((N : ℚ) • periodAction X Y T x) := singular_HQ_square_aux X Y T N hN B hB A hA f hf

example (f : X ⟶ Y) (x : HQ Y 1) :
    cupComparison X 1 (homPullback f 1 x) =
      cohomologyMap ℚ 1 (TopCat.ofHom (Point.continuousMap f)) (cupComparison Y 1 x) := by
  simp [homPullback]

/-- Realize an arbitrary specified rational Hodge map, with its positive multiplier and actual dual matrix.
Source: Birkenhake–Lange, §2.4 (rational Hodge realization), §1.2 (dual representation). -/
theorem rational_realization (E : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (hE : (complexHolomorphicH1 Y).map (E.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    ∃ (N : ℕ) (f : X ⟶ Y)
      (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ),
      0 < N ∧ IsMonHom f ∧ periodAction X Y T = E ∧
      homPullback f 1 = (N : ℚ) • E := rational_realization_aux X Y E hE

example : homPullback (𝟙 X) 1 = (1 : ℚ) • (LinearMap.id : Module.End ℚ (HQ X 1)) := by
  rw [spec_homPullback_id, one_smul]

omit [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] in
/-- A rank-two rational Hodge projector selects an elliptic subvariety and a scaled algebraic retraction. Source:
Birkenhake–Lange, §2.4 and §5.3 (rational Hodge substructures and abelian subvarieties); Mumford, Abelian Varieties,
§19. -/
theorem selected_elliptic (P : Module.End ℚ (HQ X 1)) (hP : P.comp P = P)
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
        homPullback (p ≫ i) 1 = (N : ℚ) • P := selected_elliptic_aux X P hP hrank hH

example (Z : Over (Spec ↧ℂ)) [GrpObj Z] (i : Z ⟶ X) (p : X ⟶ Z)
    (h : i ≫ p = 𝟙 Z) : (i ≫ p) ≫ i = i := by rw [h, Category.id_comp]

end HodgeLean.Foundations.AnalyticAlbanese.Realization
