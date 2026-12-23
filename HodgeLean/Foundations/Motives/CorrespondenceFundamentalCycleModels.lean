module

public import HodgeLean.Adapters.NormalConeB3ImageCycle
public import HodgeLean.Foundations.ChowCorrespondenceGraph
public import HodgeLean.Adapters.NormalConeB4aGysinSupport

@[expose] public section

/-! # Fundamental-cycle models for closed subschemes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Classical
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The finite generic-point ideal cycle is the same fundamental cycle as
the finite-support sum used in the intersection calculus. -/
theorem idealCycle_eq_fundCycle
    {Y : Scheme} (J : Y.IdealSheafData)
    (hc : (irreducibleComponents J.subscheme).Finite)
    (hl : ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤) :
    a3b2_idealCycle J hc hl = a2g_fundCycle J.subschemeι := by
  unfold a3b2_idealCycle
  simp_rw [a3b2_genericLength, ENat.lift_eq_toNat_of_lt_top]
  rw [Finset.sum_attach (genericPoints.finite hc).toFinset
    (fun y : J.subscheme => Function.locallyFinsuppWithin.single (J.subschemeι y)
      ((Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y)).toNat : ℚ))]
  unfold a2g_fundCycle
  rw [finsum_eq_sum_of_support_subset (s := (genericPoints.finite hc).toFinset)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hgen : closure ({y} : Set J.subscheme) ∈ irreducibleComponents J.subscheme :=
      (genericPoints.finite hc).mem_toFinset.mp hy
    rw [if_pos hgen]
  · intro y hy
    by_contra hnot
    apply hy
    exact if_neg (fun hgen => hnot ((genericPoints.finite hc).mem_toFinset.mpr hgen))

/-- The image-cycle model of a closed immersion equals its fundamental cycle. -/
theorem imageCycle_eq_fundCycle
    {S P : Scheme} (g : S ⟶ P) [IsClosedImmersion g] (hP : IsNoetherian P) :
    a3b3_imageCycle g hP = a2g_fundCycle g := by
  letI := hP
  exact (idealCycle_eq_fundCycle g.ker
    (a3b2_components_finite_of_isNoetherian _)
    (a3b2_length_ne_top_of_isLocallyNoetherian _)).trans (a2g_fundCycle_ker g)

/-- An integral closed subscheme contributes its generic image with coefficient one. -/
theorem imageCycle_integral_eq_single
    {S P : Scheme} [IsIntegral S] (g : S ⟶ P) [IsClosedImmersion g]
    (hP : IsNoetherian P) :
    a3b3_imageCycle g hP = Function.locallyFinsuppWithin.single (g (genericPoint S)) (1 : ℚ) := by
  exact (imageCycle_eq_fundCycle g hP).trans (a2g_fundCycle_of_isIntegral g)

/-- The image cycle on a family fibre is the literal fundamental cycle of
the induced closed immersion, with every generic length unchanged. -/
theorem fibre_imageCycle_eq_fundCycle
    {Z K : Scheme.{0}} [IsNoetherian Z] (i : K ⟶ Z) [IsClosedImmersion i]
    (h : Z ⟶ a3b2_line ℂ) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK) (s : ℂ) :
    a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s) =
      a2g_fundCycle (a3b4a_fibreMap i h hK hiK s) := by
  letI := a3b4a_gysin_fibreMap_isClosedImmersion i h hK hiK s
  exact imageCycle_eq_fundCycle _ _

/-- Changing the source of a closed immersion by a scheme isomorphism
preserves its image cycle with all generic lengths. -/
theorem imageCycle_precompose_iso
    {S T P : Scheme.{0}} (e : S ≅ T) (g : T ⟶ P) [IsClosedImmersion g]
    (hP : IsNoetherian P) :
    a3b3_imageCycle (e.hom ≫ g) hP = a3b3_imageCycle g hP := by
  rw [imageCycle_eq_fundCycle, imageCycle_eq_fundCycle,
    ← a2g_fundCycle_ker (e.hom ≫ g), ← a2g_fundCycle_ker g,
    Scheme.Hom.ker_comp_of_isIso]

end HodgeLean.Foundations.Motives
