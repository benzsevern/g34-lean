module

public import HodgeLean.Papers.G34.TypeIIIWeilAlgebraic
public import HodgeLean.Papers.G34.Assembly.G34TheoremB
public import HodgeLean.Foundations.Library.Quaternion.GlobalQuadraticEmbedding
public import HodgeLean.Foundations.Library.Quaternion.SqrtNegThree
public import HodgeLean.Foundations.Program.G32Native.TypeIIIEndomorphisms
public import HodgeLean.Foundations.Program.G32Native.TypeIIIWeilData
public import HodgeLean.Foundations.Program.G32Native.GeneralTypeIIIOrbitWeil
public import HodgeLean.Foundations.Program.G32Native.GeneralTypeIIIPowersAssembly
public import HodgeLean.Foundations.Program.G32Native.PELMemberFromIsometries

public section

/-! # Steps for the Type III corollary of G34

The steps pass from a definite presentation `(a, c)` to a presentation `(−3, b)`
and then apply the suppliers in the order C1b, C2, C3, R7, R6.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.GeneralTypeIII
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol)

namespace HodgeLean.Papers.G34.TypeIIICorollaryProofs

/-- An algebra isomorphism between rational quaternion algebras commutes with
conjugation, since conjugation is determined by the trace and norm. -/
private theorem quaternionEquiv_star {a c b d : ℚ}
    (e : ℍ[ℚ, a, 0, c] ≃ₐ[ℚ] ℍ[ℚ, b, 0, d]) (x : ℍ[ℚ, a, 0, c]) :
    e (star x) = star (e x) := by
  have hscalar : ∀ {u v : ℚ} (q : ℚ),
      star (algebraMap ℚ ℍ[ℚ, u, 0, v] q) = algebraMap ℚ ℍ[ℚ, u, 0, v] q := by
    intro u v q
    ext <;> simp [QuaternionAlgebra.algebraMap_eq]
  have hstar : ∀ {u v : ℚ} (z : ℍ[ℚ, u, 0, v]),
      star z = algebraMap ℚ ℍ[ℚ, u, 0, v] (2 * z.re) - z := by
    intro u v z
    have h := QuaternionAlgebra.star_eq_two_re_sub z
    rw [zero_mul, add_zero] at h
    exact h
  have himage : e (star x) = algebraMap ℚ ℍ[ℚ, b, 0, d] (2 * x.re) - e x := by
    rw [hstar x, map_sub, e.commutes]
  have hnorm : e x * e (star x) = algebraMap ℚ ℍ[ℚ, b, 0, d] (x * star x).re :=
    (map_mul e x (star x)).symm.trans
      ((congrArg e (QuaternionAlgebra.mul_star_eq_coe x)).trans (e.commutes _))
  have hnorm' : e x * star (e x) = algebraMap ℚ ℍ[ℚ, b, 0, d] (e x * star (e x)).re :=
    QuaternionAlgebra.mul_star_eq_coe (e x)
  by_cases hs : 2 * x.re - 2 * (e x).re = 0
  · rw [himage, hstar (e x), sub_eq_zero.mp hs]
  · have hdiff : e x * algebraMap ℚ ℍ[ℚ, b, 0, d] (2 * x.re - 2 * (e x).re) =
        algebraMap ℚ ℍ[ℚ, b, 0, d] ((x * star x).re - (e x * star (e x)).re) := by
      rw [map_sub, map_sub, ← hnorm, ← hnorm', himage, hstar (e x)]
      simp only [mul_sub]
      abel
    obtain ⟨q, hq⟩ : ∃ q : ℚ, e x = algebraMap ℚ ℍ[ℚ, b, 0, d] q := by
      refine ⟨((x * star x).re - (e x * star (e x)).re) * (2 * x.re - 2 * (e x).re)⁻¹, ?_⟩
      rw [map_mul, ← hdiff, mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
    have hx : x = algebraMap ℚ ℍ[ℚ, a, 0, c] q := e.injective (hq.trans (e.commutes q).symm)
    rw [hq, hx, hscalar, e.commutes, hscalar]

/-- The generic group depends on the operators only through their commutant. -/
private theorem pelGenericGroup_congr {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ)
    {S T : Set (Matrix (Fin n) (Fin n) ℂ)}
    (h : ∀ g : Matrix (Fin n) (Fin n) ℂ,
      (∀ M ∈ S, g * M = M * g) ↔ ∀ M ∈ T, g * M = M * g) :
    pelGenericGroup Ω S = pelGenericGroup Ω T := by
  have hc : ((pelIsometryGroup Ω S).carrier : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) =
      (pelIsometryGroup Ω T).carrier := by
    ext g
    exact (mem_pelIsometryGroup Ω S g).trans
      ((and_congr Iff.rfl (h g)).trans (mem_pelIsometryGroup Ω T g).symm)
  unfold pelGenericGroup g1_identityComponent
  rw [hc]

/-- Commuting with the values of a linear map on a basis is commuting with all its values. -/
private theorem commute_range_basis_iff {D : Type*} [AddCommGroup D] [Module ℚ D] {n : ℕ}
    (B : Module.Basis (Fin 4) ℚ D) (L : D →ₗ[ℚ] Matrix (Fin n) (Fin n) ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    (∀ M ∈ Set.range (fun i : Fin 4 => L (B i)), g * M = M * g) ↔
      ∀ d, g * L d = L d * g := by
  constructor
  · intro h d
    have hz : (LinearMap.mulLeft ℚ g - LinearMap.mulRight ℚ g) ∘ₗ L = 0 :=
      B.ext fun i => sub_eq_zero.mpr (h _ ⟨i, rfl⟩)
    exact sub_eq_zero.mp (LinearMap.congr_fun hz d)
  · rintro h _ ⟨i, rfl⟩
    exact h (B i)

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- The complex matrix of the cohomology action, as a rational linear map on `D`. -/
private noncomputable def actionMatrix {D : Type*} [Ring D] [Algebra ℚ D]
    (rho : D →ₐ[ℚ] AbelianEnd0 A) {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1)) :
    D →ₗ[ℚ] Matrix (Fin n) (Fin n) ℂ where
  toFun d := LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
    (Algebra.TensorProduct.basis ℂ basis) ((abelianEnd0Action A (rho d)).unop.baseChange ℂ)
  map_add' x y := by
    rw [map_add rho, map_add (abelianEnd0Action A), MulOpposite.unop_add,
      LinearMap.baseChange_add, map_add]
  map_smul' q x := by
    rw [map_smul rho, map_smul (abelianEnd0Action A), MulOpposite.unop_smul,
      LinearMap.baseChange_smul]
    exact ((LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
      (Algebra.TensorProduct.basis ℂ basis)).toLinearMap.restrictScalars ℚ).map_smul q _

/-- The local condition gives a square root of `−3` in the definite algebra. -/
private theorem exists_sqrt_neg_three {a c : ℚ} (ha : a < 0) (hc : c < 0)
    (hD : ∀ (p : ℕ) [Fact p.Prime],
      binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (c : ℚ_[p]) = -1 → ¬ IsSquare ((-3 : ℚ) : ℚ_[p])) :
    ∃ x : ℍ[ℚ, a, 0, c], x * x = algebraMap ℚ ℍ[ℚ, a, 0, c] (-3) := by
  have hsq : ¬ IsSquare (-3 : ℚ) := fun h => absurd h.nonneg (by norm_num)
  have hreal : ¬ IsSquare ((-3 : ℚ) : ℝ) := fun h => absurd h.nonneg (by norm_num)
  obtain ⟨f⟩ := (Library.Quaternion.quaternion_embeds_quadratic_iff ha.ne hc.ne hsq).mpr
    ⟨fun _ => hreal, hD⟩
  refine ⟨f ⟨0, 1⟩, ?_⟩
  rw [← map_mul, ← f.commutes]
  congr 1
  ext <;> simp

/-- The corollary for the presentation `(−3, b)`. C1b gives the endomorphism algebra, C2 the
Weil data, C3 the Weil classes, and R7 and R6 the positive powers. Exponent zero is a point.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, proof, TeX lines 636–640. -/
private theorem corollary_of_eisenstein_presentation
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol)
    (b : ℚ) (hb : b < 0)
    (rho : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i))).unop.baseChange ℂ)))
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (r : ℕ) (power : AbelianPowerData A Y r) (p : ℕ) :
    Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact Abdulali.power_hodge_degree_zero (Y := Y)
    · exact Abdulali.power_hodge_above_dimension A power p (by rwa [zero_mul])
  · have hbij := typeIII_end0_of_generic_group A pol hdim hpol b hb rho hadj basis hGroup
    let G : TypeIIIPolarizedSixfold A pol :=
      { b := b, b_neg := hb, endomorphisms := AlgEquiv.ofBijective rho hbij
        dim_eq := hdim, nondegenerate := hpol, positive := hpos }
    obtain ⟨Q, -, hJ, h, hadjQ⟩ := typeIII_weil_data G
    exact typeIII_powers_assembly A (typeIIIWeilAction Q) pol h
      (generalPELMember_of_isometries A (typeIIIWeilAction Q) pol h G.b G.b_neg
        G.endomorphisms hJ hadjQ basis hGroup)
      (fun _ hx => quaternionic_weil_algebraic A (typeIIIWeilAction Q) pol h
        (G34TypeIII.typeIII_weil_algebraic (G34TheoremB.g34_theoremB A) Q) hx)
      Y r hr power p

/-- The corollary for `(a, c)` from any isomorphism with some `(−3, b)`. Conjugation and the
commutant of the action do not depend on the presentation.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, proof, TeX lines 637–640. -/
private theorem corollary_of_presentation
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol)
    (a c b : ℚ) (hb : b < 0) (e : ℍ[ℚ, -3, 0, b] ≃ₐ[ℚ] ℍ[ℚ, a, 0, c])
    (rho : ℍ[ℚ, a, 0, c] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (a : ℚ) 0 c i))).unop.baseChange ℂ)))
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (r : ℕ) (power : AbelianPowerData A Y r) (p : ℕ) :
    Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p := by
  refine corollary_of_eisenstein_presentation A pol hdim hpol hpos b hb
    (rho.comp e.toAlgHom) ?_ basis (hGroup.trans ?_) Y r power p
  · intro d x y
    have h := hadj (e d) x y
    rw [← quaternionEquiv_star e d] at h
    exact h
  · refine pelGenericGroup_congr _ fun g => ?_
    exact (commute_range_basis_iff (QuaternionAlgebra.basisOneIJK a 0 c)
      (actionMatrix A rho basis) g).trans
      ((e.surjective.forall
        (p := fun d => g * actionMatrix A rho basis d = actionMatrix A rho basis d * g)).trans
        (commute_range_basis_iff (QuaternionAlgebra.basisOneIJK (-3) 0 b)
          (actionMatrix A (rho.comp e.toAlgHom) basis) g).symm)

/-- The Type III corollary. V6 gives a square root of `−3` in `D`, V1 a presentation
`(−3, b)` with `b` negative, and the preceding step applies to that presentation.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 632–640. -/
theorem g34_cor_typeIII_aux
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hpol)
    (a c : ℚ) (ha : a < 0) (hc : c < 0)
    (hD : ∀ (p : ℕ) [Fact p.Prime],
      binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (c : ℚ_[p]) = -1 → ¬ IsSquare ((-3 : ℚ) : ℚ_[p]))
    (rho : ℍ[ℚ, a, 0, c] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (a : ℚ) 0 c i))).unop.baseChange ℂ)))
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (r : ℕ) (power : AbelianPowerData A Y r) (p : ℕ) :
    Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p := by
  obtain ⟨x, hx⟩ := exists_sqrt_neg_three ha hc hD
  obtain ⟨b, -, hneg, e, -⟩ :=
    Library.Quaternion.quaternion_presentation_of_sqrt_neg_three ha.ne hc.ne x hx
  exact corollary_of_presentation A pol hdim hpol hpos a c b (hneg ha hc) e rho hadj basis
    hGroup Y r power p

#print axioms g34_cor_typeIII_aux

end HodgeLean.Papers.G34.TypeIIICorollaryProofs
