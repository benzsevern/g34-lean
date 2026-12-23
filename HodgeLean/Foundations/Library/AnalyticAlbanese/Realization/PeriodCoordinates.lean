module

public import HodgeLean.Foundations.Library.AnalyticAlbanese.Realization.Defs

@[expose] public section

/-! # Coordinates of the specified period action
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.AnalyticAlbanese.Realization

variable (X Y : Over (Spec ↧ℂ)) [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

theorem periodEquiv_apply (x : HQ X 1) (l : abelianPeriodLattice X) :
    abelianPeriodEquiv X x l = abelianPeriod X x l :=
  Classical.choose_spec (spec_abelianPeriod_equiv X) x l

theorem periodAction_basis
    (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (x : HQ Y 1) (j : Fin (2 * dim X.left)) :
    abelianPeriod X (periodAction X Y T x) (abelianLatticeBasis X j) =
      ∑ i, T i j * abelianPeriod Y x (abelianLatticeBasis Y i) := by
  rw [← periodEquiv_apply]
  change ((abelianPeriodEquiv X) ((abelianPeriodEquiv X).symm _)) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact (abelianLatticeBasis X).constr_basis ℚ _ j

theorem character_sum (χ : abelianPeriodLattice X →+ ℚ) (l : abelianPeriodLattice X) :
    χ l = ∑ i, ((abelianLatticeBasis X).repr l i : ℚ) * χ (abelianLatticeBasis X i) := by
  conv_lhs => rw [← (abelianLatticeBasis X).sum_repr l]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul]

theorem periodLatticeMap_basis
    (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ)
    (j : Fin (2 * dim X.left)) :
    periodLatticeMap X Y B (abelianLatticeBasis X j) =
      ∑ i, B i j • abelianLatticeBasis Y i := by
  classical
  simp [periodLatticeMap, integralMap, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Module.Basis.equivFun_symm_apply, Finsupp.single_apply]

theorem integral_period_action
    (T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ)
    (N : ℕ) (B : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℤ)
    (hB : ∀ i j, (B i j : ℚ) = (N : ℚ) * T i j)
    (x : HQ Y 1) (l : abelianPeriodLattice X) :
    abelianPeriod Y x (periodLatticeMap X Y B l) =
      abelianPeriod X ((N : ℚ) • periodAction X Y T x) l := by
  have hb (j : Fin (2 * dim X.left)) :
      abelianPeriodEquiv Y x (periodLatticeMap X Y B (abelianLatticeBasis X j)) =
        abelianPeriodEquiv X ((N : ℚ) • periodAction X Y T x) (abelianLatticeBasis X j) := by
    rw [periodLatticeMap_basis, map_sum, periodEquiv_apply]
    simp only [map_zsmul, zsmul_eq_mul, periodEquiv_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, periodAction_basis, Finset.mul_sum, hB, mul_assoc]
  rw [← periodEquiv_apply, ← periodEquiv_apply, ← (abelianLatticeBasis X).sum_repr l,
    map_sum, map_sum]
  simp only [map_sum, map_zsmul, hb]

theorem complex_period_dual (U : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (φ : abelianPeriodLattice X →ₗ[ℤ] abelianPeriodLattice Y)
    (hφ : ∀ x l, abelianPeriod X (U x) l = abelianPeriod Y x (φ l))
    (w : ℂ ⊗[ℚ] HQ Y 1) (l : abelianPeriodLattice X) :
    complexAbelianPeriod X (U.baseChange ℂ w) l = complexAbelianPeriod Y w (φ l) := by
  induction w using TensorProduct.inductionOn with
  | tmul c x => simp [complexAbelianPeriod, hφ]
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

theorem cross_hodge_lift (U : HQ Y 1 →ₗ[ℚ] HQ X 1)
    (φ : abelianPeriodLattice X →ₗ[ℤ] abelianPeriodLattice Y)
    (hφ : ∀ x l, abelianPeriod X (U x) l = abelianPeriod Y x (φ l))
    (hU : (complexHolomorphicH1 Y).map (U.baseChange ℂ) ≤ complexHolomorphicH1 X) :
    ∃ A : (Fin (dim X.left) → ℂ) →ₗ[ℂ] (Fin (dim Y.left) → ℂ),
      ∀ l : abelianPeriodLattice X, A l = (φ l : Fin (dim Y.left) → ℂ) := by
  have hper := complex_period_dual X Y U φ hφ
  obtain ⟨Φ, hΦ⟩ := spec_complexAbelianPeriod_restriction Y
  let b := abelianLatticeBasis X
  let R := abelianRealBasis X
  let B : (Fin (dim X.left) → ℂ) →ₗ[ℝ] (Fin (dim Y.left) → ℂ) :=
    R.constr ℝ fun i ↦ ((φ (b i) : abelianPeriodLattice Y) : Fin (dim Y.left) → ℂ)
  have hBb : ∀ i, B (b i) = φ (b i) := by
    intro i
    rw [← abelianRealBasis_apply, Module.Basis.constr_basis]
  have hB : ∀ l : abelianPeriodLattice X, B l = φ l := by
    intro l
    conv_lhs => rw [← b.sum_repr l]
    conv_rhs => rw [← b.sum_repr l]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, hBb]
  have hcomm : ∀ v k, B (Complex.I • v) k = Complex.I * B v k := by
    intro v k
    let F : DegreeOneLatticeDual (dim Y.left) :=
      (LinearMap.proj k : (Fin (dim Y.left) → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ
    have hF : Φ.symm F ∈ complexHolomorphicH1 Y :=
      ⟨F, fun v ↦ by simp [F], by rw [← hΦ, Φ.apply_symm_apply]⟩
    obtain ⟨F', hF', hF'eq⟩ := hU ⟨_, hF, rfl⟩
    have hext : F' = F ∘ₗ B := by
      refine R.ext fun i ↦ ?_
      have h := congrFun hF'eq (b i)
      rw [hper, ← hΦ, Φ.apply_symm_apply] at h
      rw [LinearMap.comp_apply, abelianRealBasis_apply]
      change F' (b i) = F (B (b i))
      rw [hBb]
      exact h
    have h1 : F' (Complex.I • v) = Complex.I * F' v := hF' v
    rw [hext] at h1
    exact h1
  refine ⟨{ toFun := B, map_add' := B.map_add, map_smul' := ?_ }, hB⟩
  intro c v
  have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_comm]
  simp only [RingHom.id_apply]
  rw [hc, map_add, map_smul, map_smul]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, hcomm, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

theorem exists_period_matrix (E : HQ Y 1 →ₗ[ℚ] HQ X 1) :
    ∃ T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ,
      periodAction X Y T = E := by
  classical
  let eY : (Fin (2 * dim Y.left) → ℚ) →ₗ[ℚ] HQ Y 1 :=
    (abelianPeriodEquiv Y).symm.toLinearMap ∘ₗ latticeFunctional (abelianLatticeBasis Y)
  let y (i : Fin (2 * dim Y.left)) := eY (Pi.single i 1)
  have hy (x : HQ Y 1) :
      x = ∑ i, abelianPeriod Y x (abelianLatticeBasis Y i) • y i := by
    apply (abelianPeriodEquiv Y).injective
    apply AddMonoidHom.ext
    intro l
    have hb (j : Fin (2 * dim Y.left)) :
        abelianPeriodEquiv Y x (abelianLatticeBasis Y j) =
          abelianPeriodEquiv Y
            (∑ i, abelianPeriod Y x (abelianLatticeBasis Y i) • y i)
            (abelianLatticeBasis Y j) := by
      simp [y, eY, latticeFunctional, periodEquiv_apply, Pi.single_apply]
    rw [character_sum Y, character_sum Y]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg
      (fun z : ℚ ↦ ((abelianLatticeBasis Y).repr l i : ℚ) * z) (hb i)
  let T : Matrix (Fin (2 * dim Y.left)) (Fin (2 * dim X.left)) ℚ :=
    fun i j ↦ abelianPeriod X (E (y i)) (abelianLatticeBasis X j)
  refine ⟨T, ?_⟩
  apply LinearMap.ext
  intro x
  apply (abelianPeriodEquiv X).injective
  apply AddMonoidHom.ext
  intro l
  have hb (j : Fin (2 * dim X.left)) :
      abelianPeriod X (periodAction X Y T x)
          (abelianLatticeBasis X j) =
        abelianPeriod X (E x) (abelianLatticeBasis X j) := by
    rw [periodAction_basis]
    conv_rhs => rw [hy x]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [character_sum X, character_sum X]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg
    (fun z : ℚ ↦ ((abelianLatticeBasis X).repr l i : ℚ) * z)
    (by simpa only [periodEquiv_apply] using hb i)

end HodgeLean.Foundations.AnalyticAlbanese.Realization
