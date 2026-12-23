module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossBoundaryZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomology

@[expose] public section

/-! # Absolute homology cross products in input degree zero
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original cross chains form a morphism of actual short complexes in
input degree zero, including the terminal zero differential. -/
def absoluteCrossShortComplexZero (X Y : TopCat.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    (rationalChains Y).sc 0 ⟶
      (rationalChains (TopCat.of (X × Y))).sc ((p + 1) + 0) :=
  let K := rationalChains Y
  let L := rationalChains (TopCat.of (X × Y))
  let F : K.sc' 1 0 0 ⟶ L.sc' ((p + 1) + 1) ((p + 1) + 0) p :=
    { τ₁ := ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y (p + 1) 1 c)
      τ₂ := ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y (p + 1) 0 c)
      τ₃ := 0
      comm₁₂ := by
        apply ModuleCat.hom_ext
        convert absoluteCrossChainFixedLeft_boundary X Y (p + 1) 0 hd (by omega) c
          (by simpa using hc) using 1 <;>
          simp only [Nat.add_zero, Nat.zero_add]
        all_goals rfl
      comm₂₃ := by
        rw [comp_zero]
        apply ModuleCat.hom_ext
        convert absoluteCrossChainFixedLeft_boundary_zero X Y p c hc using 1 <;>
          simp only [Nat.add_zero, Nat.zero_add, ModuleCat.hom_zero]
        all_goals rfl }
  (K.isoSc' 1 0 0 (by simp only [ChainComplex.prev, Nat.zero_add]) ChainComplex.next_nat_zero).hom ≫ F ≫
    (L.isoSc' ((p + 1) + 1) ((p + 1) + 0) p
      (by rw [ChainComplex.prev, Nat.add_zero])
      (by rw [Nat.add_zero, ChainComplex.next_nat_succ])).inv

/-- The actual middle cross map is retained at the original terminal degree. -/
theorem absoluteCrossShortComplexZero_τ₂ (X Y : TopCat.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    (absoluteCrossShortComplexZero X Y p hd c hc).τ₂ =
      ModuleCat.ofHom (absoluteCrossChainFixedLeft X Y (p + 1) 0 c) := by
  simp [absoluteCrossShortComplexZero] <;> cat_disch

/-- Cross actual absolute zero-dimensional homology with an original positive
even-degree cycle, in the original product space. -/
def absoluteCrossHomologyZero (X Y : TopCat.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    Homology ℚ Y 0 →ₗ[ℚ] Homology ℚ (TopCat.of (X × Y)) ((p + 1) + 0) :=
  (ShortComplex.homologyMap (absoluteCrossShortComplexZero X Y p hd c hc)).hom

end HodgeLean.Foundations.Motives
