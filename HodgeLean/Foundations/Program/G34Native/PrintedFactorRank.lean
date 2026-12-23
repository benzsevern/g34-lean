module

public import HodgeLean.Foundations.Program.G34Native.PrintedIsotypicRank
public import HodgeLean.Foundations.Program.G34Native.PrintedCoverMultiplicity
public import HodgeLean.Foundations.Program.G34Native.PrintedCurveFactor
public import HodgeLean.Foundations.Program.G34Native.SaturatedFiltrationImage

@[expose] public section

/-! # Rank sixteen of the saturated primitive period lattice -/
set_option maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Complexification of the retained period action on the same cover.
Source: Birkenhake–Lange, Complex Abelian Varieties, §11.4. -/
def curveComplexPeriodAction {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) : Representation ℂ G (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C) where
  toFun g := b4_cplxAct ℂ g
  map_one' := by
    change b2_cplxMap (b4_latticeAct ℂ (C := D.C) 1) = LinearMap.id
    rw [b4_latticeAct_one D.holomorphic_action, b2_cplxMap_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul c x =>
      change c ⊗ₜ[ℤ] b4_latticeAct ℂ (g * h) x =
        c ⊗ₜ[ℤ] b4_latticeAct ℂ g (b4_latticeAct ℂ h x)
      rw [b4_latticeAct_mul D.holomorphic_action]
      rfl
    | add x y hx hy => simp only [map_add, Module.End.mul_apply, hx, hy]

variable (D : GaloisCurveCover PrintedReflectionGroup 20)
  (hD : HodgeLean.Papers.g34h_Nielsen (fun i ↦ printedMatrix (D.root i)))
local instance factorRankPeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)
local instance factorRankPeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
include hD

/-- The primitive projector image of the actual period filtration has dimension eight.
Source: Chevalley–Weil; Serre, §6; G34 Lemma 3.3. -/
theorem printedCover_imageF_rank :
    Module.finrank ℂ ((b3_periodF ℂ D.C).map
      (b2_cplxMap (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient))) = 8 := by
  have h := printedPrimitive_image_rank (curveComplexPeriodAction D) (b3_periodF ℂ D.C)
    (fun g ↦ b4_cplxAct_periodF D.holomorphic_action g)
  have hm := printedCover_period_multiplicities D hD
  change Module.finrank ℂ ((b3_periodF ℂ D.C).map
    (∑ g, (printedPrimitiveCoefficient g : ℂ) • b4_cplxAct ℂ (C := D.C) g)) = _ at h
  have he := congrArg (fun A : Module.End ℂ (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C) ↦
    Module.finrank ℂ ((b3_periodF ℂ D.C).map A))
    (b4_cplxMap_groupEnd (E := ℂ) (C := D.C) printedPrimitiveCoefficient)
  have hn := congrArg₂ (fun x y : ℕ ↦ x + y) hm.1 hm.2
  exact he.trans (h.trans (hn.trans (by decide)))

/-- Saturating the primitive period image preserves its filtration dimension eight.
Source: Birkenhake–Lange, §§5.3, 12.1; the original projector image comparison. -/
theorem printedCurveFactor_filtration_rank :
    Module.finrank ℂ ((printedCurveFactor D).filtration D) = 8 := by
  exact (saturatedFiltration_finrank
    (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient) printedPrimitiveDenominator
    (printedPrimitiveCoefficient_period_square D) printedPrimitiveDenominator_ne_zero
    (b3_periodF ℂ D.C)
    (b4_groupEnd_periodF D.holomorphic_action printedPrimitiveCoefficient)).trans
      (printedCover_imageF_rank D hD)

/-- The saturated integral primitive lattice of the same cover has rank sixteen.
Source: Chevalley–Weil; G34 Lemma 3.3; Birkenhake–Lange, §§1.1, 12.1. -/
theorem printedCurveFactor_lattice_rank :
    Module.finrank ℤ ((printedCurveFactor D).lattice D) = 16 := by
  let L := (printedCurveFactor D).lattice D
  let F := (printedCurveFactor D).filtration D
  have hF : b2_IsWeightOne L F := projectorWeightOne
    (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient) printedPrimitiveDenominator
    (printedPrimitiveCoefficient_period_square D) printedPrimitiveDenominator_ne_zero
    (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action printedPrimitiveCoefficient)
  have h₁ := Submodule.finrank_add_eq_of_isCompl hF
  change Module.finrank ℂ F + Module.finrank ℂ (b2_conjSubmodule L F) =
    Module.finrank ℂ (ℂ ⊗[ℤ] L) at h₁
  have h₂ := b2a_finrank_conjSubmodule F
  change Module.finrank ℂ (b2_conjSubmodule L F) = Module.finrank ℂ F at h₂
  have h₃ : Module.finrank ℂ (ℂ ⊗[ℤ] L) = Module.finrank ℤ L := Module.finrank_baseChange
  have h₄ : Module.finrank ℂ F = 8 := printedCurveFactor_filtration_rank D hD
  change Module.finrank ℤ L = 16
  omega

#print axioms printedCover_imageF_rank
#print axioms printedCurveFactor_filtration_rank
#print axioms printedCurveFactor_lattice_rank
end HodgeLean.Foundations.Program.G34Native
