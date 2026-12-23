module

public import HodgeLean.Foundations.HodgeGroupAlgebraicConnected
public import HodgeLean.Foundations.Program.G32Native.PELGenericTangentBaseChange
public import Mathlib.Analysis.Analytic.Basic
import HodgeLean.Foundations.HodgeGroupAlgebraic
import HodgeLean.Foundations.HodgeGroupAlgebraicBridge
import HodgeLean.Foundations.Program.G32Native.PELFullLieContainment
import HodgeLean.Foundations.Program.G32Native.PELGenericBaire
import HodgeLean.Foundations.Program.G32Native.PELHodgeTensorContainment
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

public section

/-! # Selection of a member with the full PEL group: body

The parameters whose circle matrices all lie in a rational algebraic group form a
closed set, with empty interior when the group misses some member. The Baire
argument then selects a member whose Hodge group contains every other one. The
form and the operators bound that group from above, and the grading operators
bound its tangent space from below. -/

open scoped TensorProduct Topology
open HodgeLean.Foundations.Abdulali (skewCentralizerOfFamily)

namespace HodgeLean.Foundations.Program.GeneralTypeIII.PELAnalyticFamilySelectionProofs

/-- For a real-analytic family of circle matrices, the parameters at which every
matrix lies in a rational algebraic group form a closed set. If some parameter
fails, the set has empty interior. -/
private theorem analyticFamily_containment_locus {n m : ℕ}
    (C : (Fin m → ℝ) → Circle → Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hC : ∀ z ij, AnalyticOnNhd ℝ (fun t => g1_coords (C t z) ij) Set.univ)
    (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) (hG : g2_IsRatAlgSubgroup G) :
    IsClosed {t | ∀ z, C t z ∈ G} ∧
      ((¬ ∀ t z, C t z ∈ G) → interior {t | ∀ z, C t z ∈ G} = ∅) := by
  obtain ⟨S, rfl⟩ := hG.1
  have hPolynomial (z : Circle) (p : MvPolynomial (Fin n × Fin n) ℚ) :
      AnalyticOnNhd ℝ (fun t => MvPolynomial.aeval (g1_coords (C t z)) p) Set.univ :=
    AnalyticOnNhd.aeval_mvPolynomial (hC z) p
  constructor
  · have hIntersection : {t | ∀ z, C t z ∈ g2_ratZeroSet S} =
        ⋂ z : Circle, ⋂ p : S, {t | MvPolynomial.aeval (g1_coords (C t z)) p.val = 0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, g2_ratZeroSet, Subtype.forall]
    rw [hIntersection]
    exact isClosed_iInter fun z => isClosed_iInter fun p =>
      isClosed_eq (continuousOn_univ.mp (hPolynomial z p.val).continuousOn) continuous_const
  · intro hProper
    refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => hProper ?_
    intro s z p hp
    have hInterior : interior {x | ∀ w, C x w ∈ g2_ratZeroSet S} ∈ 𝓝 t :=
      isOpen_interior.mem_nhds ht
    have hLocal : (fun x => MvPolynomial.aeval (g1_coords (C x z)) p) =ᶠ[𝓝 t] (fun _ => 0) :=
      Filter.mem_of_superset hInterior fun x hx =>
        (show C x z ∈ g2_ratZeroSet S from interior_subset hx z) p hp
    exact congrFun ((hPolynomial z p).eq_of_eventuallyEq analyticOnNhd_const hLocal) s

section Member

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {n k : ℕ}

/-- A rational algebraic group contains the Hodge group exactly when it contains
every circle matrix. -/
private theorem hodgeGroup_subset_iff_circleMat_mem
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (hH : DirectSum.IsInternal H)
    (b : Module.Basis (Fin n) ℚ V) {G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (hG : g2_IsRatAlgSubgroup G) :
    g2_hodgeGroup H hH b ⊆ G ↔ ∀ z, g2h_circleMat H hH b z ∈ G := by
  constructor
  · intro h z
    exact h (g2_circleImage_subset_hodgeGroup H hH b ⟨z, rfl⟩)
  · intro h
    refine Set.sInter_subset_of_mem ⟨hG, ?_⟩
    rw [g2h_circleImage_eq_range]
    rintro _ ⟨z, rfl⟩
    exact h z

/-- Upper inclusion: a member whose pieces are orthogonal for the form and stable
under the operators has its Hodge group in the connected PEL group.
Source: Abdulali, Internat. J. Math. 10 (1999), 667–675, §2.5. -/
private theorem hodgeGroup_subset_pelGenericGroup_baseChange
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (hH : DirectSum.IsInternal H)
    (b : Module.Basis (Fin n) ℚ V) (E : LinearMap.BilinForm ℚ V)
    (F : Fin k → Module.End ℚ V)
    (hE : ∀ p q r s : ℤ, ∀ x ∈ H (p, q), ∀ y ∈ H (r, s),
      p - q + (r - s) ≠ 0 → E.baseChange ℂ x y = 0)
    (hF : ∀ i pq x, x ∈ H pq → (F i).baseChange ℂ x ∈ H pq) :
    g2_hodgeGroup H hH b ⊆ pelGenericGroup
      (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ))
      (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) := by
  have hForm : LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
      (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ) =
      (LinearMap.toMatrix₂ b b E).map (algebraMap ℚ ℂ) := by
    ext i j
    simp only [LinearMap.toMatrix₂_apply, Algebra.TensorProduct.basis_apply,
      LinearMap.BilinForm.baseChange_tmul, Matrix.map_apply, Algebra.smul_def, mul_one]
  have hOperators : (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
      (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) =
      (fun T : Module.End ℚ V =>
        (LinearMap.toMatrix b b T).map (algebraMap ℚ ℂ)) '' Set.range F := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => LinearMap.toMatrix_baseChange ℂ (F i) b b)
  rw [hForm, hOperators]
  refine hodgeGroup_subset_pel_of_tensors H hH b E (Set.range F) hE ?_
  rintro _ ⟨i, rfl⟩
  exact hF i

/-- Lower inclusion: a rational algebraic group whose tangent space contains
operators spanning the complexified skew centralizer contains the connected PEL
group.
Source: bookkeeping: shown here. -/
private theorem pelGenericGroup_subset_of_span_le [FiniteDimensional ℚ V] {I : Type*}
    (b : Module.Basis (Fin n) ℚ V) (E : LinearMap.BilinForm ℚ V)
    (F : Fin k → Module.End ℚ V) (D : I → Module.End ℂ (ℂ ⊗[ℚ] V))
    (hSpan : complexSpan (skewCentralizerOfFamily E F) ≤ Submodule.span ℂ (Set.range D))
    {G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)} (hG : g2_IsRatAlgSubgroup G)
    (hD : ∀ i, LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
      (Algebra.TensorProduct.basis ℂ b) (D i) ∈ g1_lieOfSet G) :
    pelGenericGroup
      (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ))
      (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) ⊆ G := by
  refine pel_identityComponent_subset_of_lie_le _ (g2b_algGroup hG) ?_
  rw [← g1_lie_identityComponent]
  refine (pelGenericGroup_tangent b E F).le.trans ((Submodule.map_mono hSpan).trans ?_)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact hD i

end Member

/-- Body of `exists_hodgeGroup_eq_pelGenericGroup`.
Source: Abdulali, Internat. J. Math. 10 (1999), 667–675, §§2.5 and 4. -/
theorem exists_hodgeGroup_eq_pelGenericGroup_aux
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n m k : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (E : LinearMap.BilinForm ℚ V)
    (F : Fin k → Module.End ℚ V)
    (H : (Fin m → ℝ) → ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hH : ∀ t, DirectSum.IsInternal (H t))
    (hAn : ∀ (z : Circle) (i j : Fin n), AnalyticOnNhd ℝ
      (fun t => (g2h_circleMat (H t) (hH t) b z).val i j) Set.univ)
    (hE : ∀ t, ∀ p q r s : ℤ, ∀ x ∈ H t (p, q), ∀ y ∈ H t (r, s),
      p - q + (r - s) ≠ 0 → E.baseChange ℂ x y = 0)
    (hF : ∀ t i pq x, x ∈ H t pq → (F i).baseChange ℂ x ∈ H t pq)
    (hSpan : complexSpan (skewCentralizerOfFamily E F) ≤
      Submodule.span ℂ (Set.range fun t => gradingOperator (H t) (hH t))) :
    ∃ t, g2_hodgeGroup (H t) (hH t) b = pelGenericGroup
      (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) (E.baseChange ℂ))
      (Set.range fun i => LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b)
        (Algebra.TensorProduct.basis ℂ b) ((F i).baseChange ℂ)) := by
  have hLocus (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) (hG : g2_IsRatAlgSubgroup G) :
      {t | g2_hodgeGroup (H t) (hH t) b ⊆ G} =
        {t | ∀ z, g2h_circleMat (H t) (hH t) b z ∈ G} :=
    Set.ext fun t => hodgeGroup_subset_iff_circleMat_mem (H t) (hH t) b hG
  have hThin (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) (hG : g2_IsRatAlgSubgroup G) :=
    analyticFamily_containment_locus (fun t z => g2h_circleMat (H t) (hH t) b z)
      (fun z ij => hAn z ij.1 ij.2) G hG
  have hDense := pel_dense_family_group (fun t => g2_hodgeGroup (H t) (hH t) b)
    (fun t => g2_isRatAlgSubgroup_hodgeGroup (H t) (hH t) b)
    (fun G hG => by
      rw [hLocus G hG]
      exact (hThin G hG).1)
    (fun G hG hProper => by
      rw [hLocus G hG]
      exact (hThin G hG).2 fun hAll => hProper fun t =>
        (hodgeGroup_subset_iff_circleMat_mem (H t) (hH t) b hG).mpr (hAll t))
  obtain ⟨t, ht⟩ := hDense.nonempty
  have hMember (s : Fin m → ℝ) :
      g2_hodgeGroup (H s) (hH s) b ⊆ g2_hodgeGroup (H t) (hH t) b := by
    intro g hg
    rw [show g2_hodgeGroup (H t) (hH t) b = _ from ht]
    exact fun G hG => hG.2 s hg
  refine ⟨t, (hodgeGroup_subset_pelGenericGroup_baseChange (H t) (hH t) b E F (hE t)
    (hF t)).antisymm ?_⟩
  refine pelGenericGroup_subset_of_span_le b E F _ hSpan
    (g2_isRatAlgSubgroup_hodgeGroup (H t) (hH t) b) fun s => ?_
  refine g1_lieOfSet_mono (hMember s) ?_
  rw [g2_lie_hodgeGroup]
  exact Submodule.mem_map_of_mem (gradingOperator_mem_span_hodgeLieAlgebra (H s) (hH s))

end HodgeLean.Foundations.Program.GeneralTypeIII.PELAnalyticFamilySelectionProofs
