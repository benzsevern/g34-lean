module

public import HodgeLean.Adapters.AbelianPowerDefs
public import HodgeLean.Foundations.GeometricIntegralityC
public import HodgeLean.Foundations.SegreProjective
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.RealDefs.F1569
public import HodgeLean.Adapters.AbelianHodgeDischarge

@[expose] public section

/-! # Lefschetz group and invariant classes on powers of an abelian variety -/

noncomputable section

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-- The complex points of Milne's group `S(J)`: invertible `ℂ`-linear maps of `H¹(J; ℂ)`
commuting with the pullback of every endomorphism and fixing the polarization in
`⋀² H¹(J; ℂ)`.
Source: J. S. Milne, *Lefschetz classes on abelian varieties*, Duke Math. J. 96 (1999), §1
(`S(A)`, the largest algebraic subgroup of `Sp` commuting with `End⁰(A)`); G32 v0.16, proof of
Proposition 4.6. -/
def g32p_lefschetz (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) :
    Set (Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) :=
  {u | IsUnit u ∧
    (∀ f : J ⟶ J, IsMonHom f → u ∘ₗ (homPullback f 1).baseChange ℂ =
      (homPullback f 1).baseChange ℂ ∘ₗ u) ∧
    exteriorPower.map 2 u (HodgeBlocks.complexifyWedge 2
      (polarizationVec (torusCohomology_cupProductOf J) pol)) =
      HodgeBlocks.complexifyWedge 2 (polarizationVec (torusCohomology_cupProductOf J) pol)}

example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) : 1 ∈ g32p_lefschetz J pol :=
  ⟨isUnit_one, fun _ _ => by rw [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id],
    by rw [Module.End.one_eq_id, exteriorPower.map_id, LinearMap.id_apply]⟩

/-- Nondegeneracy check: `-1` lies in `S(J)`, so invariance is a genuine condition; it kills every
class of odd degree.
Source: Milne (1999), §1 (`S(A)` contains the scalars `±1`). -/
example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) : -1 ∈ g32p_lefschetz J pol := by
  have h2 : exteriorPower.map 2 (-1 : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.id_apply]
    have hv : (⇑(-1 : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) ∘ v) = fun i => (-1 : ℂ) • v i := by
      funext i
      simp
    rw [hv, AlternatingMap.map_smul_univ]
    simp
  refine ⟨isUnit_one.neg, fun f _ => LinearMap.ext fun x => by simp, ?_⟩
  rw [h2, LinearMap.id_apply]

/-- The degree-one classes of `J^r`: the sum of the pullbacks along the projections.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, §1.3 (`H¹(J^r) = H¹(J)^r`). -/
def g32p_powerOne (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (r : ℕ) :
    (Fin r → ℂ ⊗[ℚ] HQ J 1) →ₗ[ℂ] ℂ ⊗[ℚ] HQ (g3_power J r) 1 :=
  ∑ i, ((homPullback (g3_proj J r i) 1).baseChange ℂ) ∘ₗ LinearMap.proj i

example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] : g32p_powerOne J 0 = 0 := by
  simp [g32p_powerOne]

/-- The cup map from `⋀ⁿ (H¹(J; ℂ)^r)` to `H^n(J^r; ℂ)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, Lemma 1.3.1. -/
def g32p_powerClass (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (r n : ℕ) :
    ⋀[ℂ]^n (Fin r → ℂ ⊗[ℚ] HQ J 1) →ₗ[ℂ] ℂ ⊗[ℚ] HQ (g3_power J r) n :=
  letI := (torusCohomology_cupProductOf (g3_power J r)).finite
  ((cupProductOf (g3_power J r)).cupWedgeMap n).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap ∘ₗ
      exteriorPower.map n (g32p_powerOne J r)

example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (r n : ℕ) : g32p_powerClass J r n 0 = 0 := map_zero _

/-- The diagonal action of an endomorphism of `H¹(J; ℂ)` on `H¹(J; ℂ)^r`.
Source: Milne (1999), §1 (the action of `S(A)` on `H*(A^r)`). -/
def g32p_diag (J : Over (Spec ↧ℂ)) [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) (r : ℕ) : Module.End ℂ (Fin r → ℂ ⊗[ℚ] HQ J 1) :=
  LinearMap.pi fun i => u ∘ₗ LinearMap.proj i

example (J : Over (Spec ↧ℂ)) [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J 1)) (r : ℕ) (v : Fin r → ℂ ⊗[ℚ] HQ J 1) (i : Fin r) :
    g32p_diag J u r v i = u (v i) := rfl

/-- The `S(J)`-invariant classes of `H^n(J^r; ℂ)`: the cup images of the invariant vectors of
`⋀ⁿ (H¹(J; ℂ)^r)` under the diagonal action.
Source: Milne (1999), §1 and Theorem 3.2; G32 v0.16, proof of Proposition 4.6. -/
def g32p_invariants (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) (r n : ℕ) :
    Submodule ℂ (ℂ ⊗[ℚ] HQ (g3_power J r) n) :=
  (⨅ u ∈ g32p_lefschetz J pol,
    LinearMap.eqLocus (exteriorPower.map n (g32p_diag J u r)) LinearMap.id).map
      (g32p_powerClass J r n)

example (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
    [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2) (r n : ℕ) :
    (0 : ℂ ⊗[ℚ] HQ (g3_power J r) n) ∈ g32p_invariants J pol r n :=
  Submodule.zero_mem _

/-- **Milne's invariance** for a polarized abelian variety: on every power `J^r`, every
`S(J)`-invariant class of even degree lies in the complex span of algebraic classes. Milne's
Theorem 3.2 says the invariants are generated by divisor classes, and his Lemma 3.1 compares the
complex and rational invariants.
Source: J. S. Milne, *Lefschetz classes on abelian varieties*, Duke Math. J. 96 (1999),
Theorem 3.2 and Lemma 3.1; G32 v0.16, proof of Proposition 4.6, lines 310–314. -/
structure g32p_MilneInvariance (J : Over (Spec ↧ℂ)) [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom] (pol : HQ J 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf J) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian J) (spec_bettiDeRhamIso_abelian J)
      (hodgeDecomposition_of_abelian J) (torusCohomology_cupProductOf J) hη) : Prop where
  invariant : ∀ r p, g32p_invariants J pol r (2 * p) ≤
    (algebraicCycleClassSpan (g3_power J r) p).baseChange ℂ

end HodgeLean.Foundations.Program
