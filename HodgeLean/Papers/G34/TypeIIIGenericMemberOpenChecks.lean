module

public import HodgeLean.Papers.G34.TypeIIIGenericMember
public import HodgeLean.Papers.G34.TypeIIICorollary
public import HodgeLean.Adapters.AbelianPowerExists
public import HodgeLean.Foundations.Program.G32Native.TypeIIIEndomorphisms
public import HodgeLean.Foundations.Program.G32Native.TypeIIIActualRosati
public import HodgeLean.Foundations.PositivePolarization

public section

/-! # The C6 member at the C1b interface and in the Type III corollary -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.GeneralTypeIII (pelGenericGroup)

namespace HodgeLean.Papers.G34

/-- The C6 member carries the adjoint equation and group equality in the
same basis used at the C1b interface.
Source: bookkeeping: paper silent; G34 v1.5, `cor:typeIII`, TeX lines 633 and 639 (Abdulali (1999), §§2.5 and 4). -/
theorem typeIII_generic_member_c1b_data_check :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        letI := (torusCohomology_cupProductOf A).finite
        ∃ (pol : HQ A 2) (G : TypeIIIPolarizedSixfold A pol)
          (n : ℕ) (basis : Module.Basis (Fin n) ℚ (HQ A 1)),
          (∀ d x y,
            polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate
              ((abelianEnd0Action A (G.endomorphisms d)).unop x) y =
            polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate x
              ((abelianEnd0Action A (G.endomorphisms (star d))).unop y)) ∧
          g2_hodgeGroup
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.H
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.isInternal basis =
          pelGenericGroup
            (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
              (Algebra.TensorProduct.basis ℂ basis)
              ((polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate).baseChange ℂ))
            (Set.range fun i : Fin 4 =>
              LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
                (Algebra.TensorProduct.basis ℂ basis)
                ((abelianEnd0Action A
                  (G.endomorphisms.toAlgHom
                    (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 G.b i))).unop.baseChange ℂ)) := by
  obtain ⟨A, group, comm, integral, smooth, projective, pol, G, n, basis, hGroup⟩ :=
    typeIII_generic_member_exists
  letI := group
  letI := comm
  letI := integral
  letI := smooth
  letI := projective
  letI := (torusCohomology_cupProductOf A).finite
  refine ⟨A, group, comm, integral, smooth, projective, pol, G, n, basis, ?_, hGroup⟩
  have hP := (p1_isPolarization_iff A pol).2 ⟨G.nondegenerate, G.positive⟩
  intro d x y
  have h := p1_abelianEnd0Action_rosati A hP (G.endomorphisms d)
  rw [typeIII_actual_rosati G.b G.b_neg G.endomorphisms hP d] at h
  let E := polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate
  calc
    _ = E x (p1_adjoint (polarizationVec (torusCohomology_cupProductOf A) pol)
        G.nondegenerate (abelianEnd0Action A (G.endomorphisms d)).unop y) :=
      p1_dualForm_adjoint _ _ x y
    _ = _ := congrArg (fun T : Module.End ℚ (HQ A 1) => E x (T y)) h.symm

/-- Instantiate C1b on the C6 member using its retained endomorphism map,
the Rosati identity of its polarization, and the group equality in its own basis.
Source: bookkeeping: paper silent; G34 v1.5, `cor:typeIII`, TeX lines 633 and 639 (Abdulali (1999), §§2.5 and 4). -/
theorem typeIII_generic_member_c1b_check :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        ∃ (pol : HQ A 2) (G : TypeIIIPolarizedSixfold A pol),
          Function.Bijective G.endomorphisms.toAlgHom := by
  obtain ⟨A, group, comm, integral, smooth, projective, pol, G, n, basis, hadj, hGroup⟩ :=
    typeIII_generic_member_c1b_data_check
  letI := group
  letI := comm
  letI := integral
  letI := smooth
  letI := projective
  letI := (torusCohomology_cupProductOf A).finite
  exact ⟨A, group, comm, integral, smooth, projective, pol, G,
    HodgeLean.Foundations.Program.GeneralTypeIII.typeIII_end0_of_generic_group A pol G.dim_eq
      G.nondegenerate G.b G.b_neg G.endomorphisms.toAlgHom hadj basis hGroup⟩

/-- The hypotheses of the Type III corollary hold together on an actual abelian variety. There
is a polarized abelian sixfold whose rational endomorphism algebra is `(-3, b)` with `b < 0`,
and on every power of it, in every degree, each rational Hodge class is a combination of
classes of algebraic cycles. The corollary is applied with `a = -3` and `c = b`. The local
condition is shown here: the first generator of `(-3, b)` squares to `-3`.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 632–639. -/
theorem typeIII_generic_member_corollary_check :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        ∃ (pol : HQ A 2) (_ : TypeIIIPolarizedSixfold A pol),
          TopologicalSpace.dim A.left = 6 ∧
          ∀ (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
            [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
            (r : ℕ) (_ : AbelianPowerData A Y r) (p : ℕ),
            Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p := by
  obtain ⟨A, group, comm, integral, smooth, projective, pol, G, n, basis, hadj, hGroup⟩ :=
    typeIII_generic_member_c1b_data_check
  letI := group
  letI := comm
  letI := integral
  letI := smooth
  letI := projective
  letI := (torusCohomology_cupProductOf A).finite
  have hD : ∀ (p : ℕ) [Fact p.Prime],
      MeyerRational.binaryNormSymbol ℚ_[p] ((-3 : ℚ) : ℚ_[p]) (G.b : ℚ_[p]) = -1 →
        ¬ IsSquare ((-3 : ℚ) : ℚ_[p]) := by
    refine ((Library.Quaternion.quaternion_embeds_quadratic_iff (by norm_num) G.b_neg.ne
      fun h => absurd h.nonneg (by norm_num)).mp ⟨QuadraticAlgebra.lift ⟨⟨0, 1, 0, 0⟩, ?_⟩⟩).2
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.mk_mul_mk,
      QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.mk.injEq]
    norm_num
  exact ⟨A, group, comm, integral, smooth, projective, pol, G, G.dim_eq,
    fun Y _ _ _ _ _ r power p =>
      g34_cor_typeIII A pol G.dim_eq G.nondegenerate G.positive (-3) G.b (by norm_num) G.b_neg
        hD G.endomorphisms.toAlgHom hadj basis hGroup Y r power p⟩

/-- The end check at exponent two: the square of the member exists as an abelian variety
with its power data, and its rational Hodge classes are algebraic in every degree. -/
example :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        ∃ (pol : HQ A 2) (_ : TypeIIIPolarizedSixfold A pol)
          (Y : Over (Spec ↧ℂ)) (_ : GrpObj Y) (_ : IsCommMonObj Y)
          (_ : IsIntegral Y.left) (_ : Smooth Y.hom) (_ : IsProjective Y.hom),
          Nonempty (AbelianPowerData A Y 2) ∧
            ∀ p : ℕ, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p := by
  obtain ⟨A, group, comm, integral, smooth, projective, pol, G, -, hA⟩ :=
    typeIII_generic_member_corollary_check
  letI := group
  letI := comm
  letI := integral
  letI := smooth
  letI := projective
  obtain ⟨Y, hG, hC, hI, hS, hP, ⟨power⟩⟩ := abelianPower_exists A 2
  exact ⟨A, group, comm, integral, smooth, projective, pol, G, Y, hG, hC, hI, hS, hP,
    ⟨power⟩, hA Y 2 power⟩

#print axioms typeIII_generic_member_c1b_data_check
#print axioms typeIII_generic_member_c1b_check
#print axioms typeIII_generic_member_corollary_check

end HodgeLean.Papers.G34
