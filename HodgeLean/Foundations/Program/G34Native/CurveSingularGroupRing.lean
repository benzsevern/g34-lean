module

public import HodgeLean.Foundations.Program.G34Native.CurveSingularDeckNaturality
public import HodgeLean.Foundations.Program.G34Native.CurveFactorSingularOperators

@[expose] public section

/-! # Actual singular pullbacks for the retained group-ring operators -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}

/-- An integral group-ring coefficient acts by the actual singular cohomology pullbacks of
its deck maps. This construction uses neither a marking nor a replacement operator.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 12.1–12.2; Hatcher, §3.1. -/
def curveSingularGroupRing (D : GaloisCurveCover G r) (a : G → ℤ) :
    Module.End ℚ (Cohomology ℚ (TopCat.of D.C) 1) :=
  ∑ g, (a g : ℚ) • cohomologyMap ℚ 1
    (TopCat.ofHom ⟨fun c : D.C => g • c, (D.holomorphic_action g).continuous⟩)

/-- The same normalized period marking intertwines every integral group-ring operator with
its actual singular pullback operator, retaining the original integral coefficients.
Source: Birkenhake–Lange, §§1.2, 12.1–12.2; naturality of the singular character comparison. -/
theorem curveSingularPeriods_groupRing (D : GaloisCurveCover G r) (a : G → ℤ)
    (α : Cohomology ℚ (TopCat.of D.C) 1) (x : b3_periodLattice ℂ D.C) :
    curveSingularPeriods D (curveSingularGroupRing D a α) x =
      curveSingularPeriods D α (b4_groupEnd ℂ a x) := by
  simp only [curveSingularGroupRing, b4_groupEnd, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.smul_apply, AddMonoidHom.coe_smul, Pi.smul_apply,
    curveSingularPeriods_deck, map_zsmul, Int.cast_smul_eq_zsmul]

/-- The previously transported quadratic operator is literally the singular pullback of the
retained quadratic group-ring element, on the whole ambient singular cohomology group.
Source: G34 Lemma 3.3; Birkenhake–Lange, §12.1; `curveSingularPeriods_groupRing`. -/
theorem CurveFactorData.singularQuadratic_eq_groupRing (D : GaloisCurveCover G r)
    (B : CurveFactorData D) : B.singularQuadratic D =
      curveSingularGroupRing D B.quadratic_coefficient := by
  ext α
  apply (curveSingularPeriods D).injective
  ext x
  change curveSingularPeriods D ((curveSingularPeriods D).symm
    (b63g_precomp (b4_groupEnd ℂ B.quadratic_coefficient) (curveSingularPeriods D α))) x = _
  rw [LinearEquiv.apply_symm_apply]
  exact (curveSingularPeriods_groupRing D B.quadratic_coefficient α x).symm

#print axioms curveSingularGroupRing
#print axioms curveSingularPeriods_groupRing
#print axioms CurveFactorData.singularQuadratic_eq_groupRing
end HodgeLean.Foundations.Program.G34Native
