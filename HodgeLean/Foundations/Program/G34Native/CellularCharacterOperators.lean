module

public import HodgeLean.Foundations.Program.G34Native.AttachedFactorCharacters
public import HodgeLean.Foundations.Program.G34Native.CurveSingularGroupRing

@[expose] public section

/-! # Projector and quadratic equations on the supplied cellular characters -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}

/-- The integral group-ring action on the original cellular H₁.
Source: Hatcher, Algebraic Topology, §2.1; Birkenhake–Lange, Complex Abelian Varieties, §12.1. -/
def cellularGroupRing (g : Fin r → G) (a : G → ℤ) : Module.End ℤ (hg2_H1 ℤ g) :=
  ∑ h, a h • hg2_H1act ℤ g h

/-- The transpose action on rational characters of the integral cellular homology.
Source: Bourbaki, Algebra, Ch. II, §2; Birkenhake–Lange, §12.1. -/
def cellularCharacterGroupRing (g : Fin r → G) (a : G → ℤ) :
    Module.End ℚ (hg2_H1 ℤ g →+ ℚ) :=
  b63g_precomp (cellularGroupRing g a).toAddMonoidHom

variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
  (hd : ∀ (h : G) ε,
    (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε))
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

include hd

/-- The group-ring action is transported through the actual period comparison.
Source: Birkenhake–Lange, §12.1; `attachedPeriodEquiv_groupRing`. -/
theorem attachedPeriodEquiv_cellularGroupRing (a : G → ℤ) (z : hg2_H1 ℤ D.root) :
    attachedPeriodEquiv D F hv he ht (cellularGroupRing D.root a z) =
      b4_groupEnd ℂ a (attachedPeriodEquiv D F hv he ht z) := by
  change attachedPeriodEquiv D F hv he ht ((∑ h, a h • hg2_H1act ℤ D.root h) z) = _
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using
    attachedPeriodEquiv_groupRing D F hv he ht hd a z

/-- The primitive cellular characters are exactly the eigenspace for the original
integral numerator with its original denominator.
Source: Birkenhake–Lange, §§5.3, 12.1–12.2; the normalized projector inclusion. -/
theorem CurveFactorData.mem_cellularCharacters_range_iff_groupRing
    (χ : hg2_H1 ℤ D.root →+ ℚ) :
    χ ∈ LinearMap.range (B.toCellularCharacters D F hv he ht) ↔
      cellularCharacterGroupRing D.root B.coefficient χ = (B.denominator : ℚ) • χ := by
  rw [B.mem_cellularCharacters_range_iff D F hv he ht]
  constructor
  · intro h
    ext z
    have hz := h (attachedPeriodEquiv D F hv he ht z)
    have hp := attachedPeriodEquiv_cellularGroupRing D F hv he ht hd B.coefficient z
    rw [← hp, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hz
    change χ (cellularGroupRing D.root B.coefficient z) = (B.denominator : ℚ) • χ z
    simpa only [Nat.cast_smul_eq_nsmul] using hz
  · intro h x
    have hx := congrArg (fun ψ => ψ ((attachedPeriodEquiv D F hv he ht).symm x)) h
    change χ (cellularGroupRing D.root B.coefficient
      ((attachedPeriodEquiv D F hv he ht).symm x)) = _ at hx
    have hp := attachedPeriodEquiv_cellularGroupRing D F hv he ht hd B.coefficient
      ((attachedPeriodEquiv D F hv he ht).symm x)
    rw [LinearEquiv.apply_symm_apply] at hp
    have hz := (attachedPeriodEquiv D F hv he ht).symm_apply_eq.mpr hp.symm
    rw [← hz] at hx
    simpa only [AddMonoidHom.smul_apply, Nat.cast_smul_eq_nsmul] using hx

omit hd in
/-- Singular characters evaluated on cellular cycles retain the original period marking.
Source: Farkas–Kra, Riemann Surfaces, Ch. III; Hatcher, Algebraic Topology, §3.A. -/
theorem cellularSingularH1Characters_periods
    (α : Cohomology ℚ (TopCat.of D.C) 1) (z : hg2_H1 ℤ D.root) :
    cellularSingularH1Characters F hv he ht α z =
      curveSingularPeriods D α (attachedPeriodEquiv D F hv he ht z) := by
  change singularH1Characters (TopCat.of D.C) α (hg8_H1map F z) =
    singularH1Characters (TopCat.of D.C) α
      ((b6m_period_comparison D.C).choose.symm
        ((b6m_period_comparison D.C).choose (hg8_H1map F z)))
  rw [LinearEquiv.symm_apply_apply]

/-- The original singular group-ring pullbacks become the transpose cellular action.
Source: Hatcher, Algebraic Topology, §3.A; Birkenhake–Lange, §12.1. -/
theorem cellularSingularH1Characters_groupRing (a : G → ℤ)
    (α : Cohomology ℚ (TopCat.of D.C) 1) :
    cellularSingularH1Characters F hv he ht (curveSingularGroupRing D a α) =
      cellularCharacterGroupRing D.root a (cellularSingularH1Characters F hv he ht α) := by
  ext z
  change cellularSingularH1Characters F hv he ht (curveSingularGroupRing D a α) z =
    cellularSingularH1Characters F hv he ht α (cellularGroupRing D.root a z)
  rw [cellularSingularH1Characters_periods D F hv he ht,
    curveSingularPeriods_groupRing, cellularSingularH1Characters_periods D F hv he ht,
    attachedPeriodEquiv_cellularGroupRing D F hv he ht hd]

/-- The cohomological quadratic generator becomes the transpose of the actual cellular
integral group-ring operator, with no change of projector or denominator.
Source: G34 v1.5, Lemma 3.3; Birkenhake–Lange, §§1.2, 12.1. -/
theorem CurveFactorData.toCellularCharacters_quadratic (u : HQ (B.fiber D).X 1) :
    B.toCellularCharacters D F hv he ht ((B.fiber D).W.J u) =
      cellularCharacterGroupRing D.root B.quadratic_coefficient
        (B.toCellularCharacters D F hv he ht u) := by
  change cellularSingularH1Characters F hv he ht
    (B.toSingularH1 D ((B.fiber D).W.J u)) = _
  rw [B.toSingularH1_quadratic D, B.singularQuadratic_eq_groupRing D]
  exact cellularSingularH1Characters_groupRing D F hv he ht hd _ _

#print axioms cellularGroupRing
#print axioms cellularCharacterGroupRing
#print axioms attachedPeriodEquiv_cellularGroupRing
#print axioms CurveFactorData.mem_cellularCharacters_range_iff_groupRing
#print axioms cellularSingularH1Characters_periods
#print axioms cellularSingularH1Characters_groupRing
#print axioms CurveFactorData.toCellularCharacters_quadratic
end HodgeLean.Foundations.Program.G34Native
