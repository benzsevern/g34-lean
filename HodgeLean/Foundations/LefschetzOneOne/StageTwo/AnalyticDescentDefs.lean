module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitExtensionDifferences

@[expose] public section

/-! # Holomorphic unit cocycles and their matching coordinates -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

abbrev Open := TopologicalSpace.Opens (TopCat.of (ComplexPoint X))
abbrev Section (U : Open X) := (analyticRing X).obj.obj (Opposite.op U)

instance sectionCommRing (U : Open X) : CommRing (Section X U) :=
  inferInstanceAs (CommRing ((HodgeLean.Foundations.Analytic.f4_analytification X).atlas.holSubring
    (U : Set (ComplexPoint X))))

/-- An open cover with actual holomorphic unit coordinate changes.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
structure Cocycle where
  I : Type
  opens : I → Open X
  covers : ∀ x : ComplexPoint X, ∃ i, x ∈ opens i
  value : ∀ i j (V : Open X), V ≤ opens i → V ≤ opens j → (Section X V)ˣ
  restrict : ∀ i j (V W : Open X) (hWi : W ≤ opens i) (hWj : W ≤ opens j)
    (hVi : V ≤ opens i) (hVj : V ≤ opens j) (hWV : W ≤ V),
    Units.map ((analyticRing X).obj.map (homOfLE hWV).op).hom (value i j V hVi hVj) =
      value i j W hWi hWj
  identity : ∀ i V (h : V ≤ opens i), value i i V h h = 1
  cocycle : ∀ i j k V (hi : V ≤ opens i) (hj : V ≤ opens j) (hk : V ≤ opens k),
    value i j V hi hj * value j k V hj hk = value i k V hi hk

variable {X}
/-- Matching ring sections retain the multipliers of the actual unit cocycle.
Source: Stacks Project, Tag 00AK, construction by matching sections. -/
structure Matching (c : Cocycle X) (V : Open X) where
  value : ∀ i, Section X (V ⊓ c.opens i)
  compatible : ∀ i j,
    (analyticRing X).obj.map (homOfLE (show V ⊓ c.opens i ⊓ c.opens j ≤ V ⊓ c.opens j from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (value j) =
    (c.value i j (V ⊓ c.opens i ⊓ c.opens j)
      (inf_le_left.trans inf_le_right) inf_le_right : Section X (V ⊓ c.opens i ⊓ c.opens j)) *
    (analyticRing X).obj.map (homOfLE inf_le_left).op (value i)

/-- Lift differences of an actual analytic unit extension provide a holomorphic cocycle. -/
def extensionCocycle
    {E : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    {π : E ⟶ UnitExtension.integers X} [Epi π] (ι : SplitFrame.kernelSheaf X ⟶ E)
    (hz : ι ≫ π = 0) (hex : (ShortComplex.mk ι π hz).ShortExact) : Cocycle X where
  I := ComplexPoint X
  opens := UnitExtension.liftOpen π
  covers x := ⟨x, UnitExtension.mem_liftOpen π x⟩
  value x y W hx hy := Additive.toMul (UnitExtension.difference ι hz hex x y W hx hy)
  restrict x y V W hWi hWj hVi hVj hWV := by
    exact congrArg Additive.toMul (UnitExtension.difference_restrict ι hz hex x y hVi hVj hWV)
  identity x W hx := by
    exact congrArg Additive.toMul (UnitExtension.difference_self ι hz hex x W hx)
  cocycle x y z W hx hy hz' := by
    exact congrArg Additive.toMul (UnitExtension.difference_add ι hz hex x y z W hx hy hz')

#print axioms extensionCocycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
