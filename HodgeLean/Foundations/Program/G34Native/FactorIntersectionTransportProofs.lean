module

public import HodgeLean.Foundations.Program.G34Native.FactorProjectorAdjoint
public import HodgeLean.Foundations.Program.G34Native.FactorScalarPolarization
public import HodgeLean.Foundations.Program.G34Native.FactorRootProjectionCocycles
public import HodgeLean.Foundations.Program.G34Native.FactorRootCupCoordinates
public import HodgeLean.Foundations.Program.G34Native.CurveFactorComparisons
public import HodgeLean.Foundations.Program.G34Native.PrintedFactorCellularEquiv
public import HodgeLean.Foundations.Program.G34Native.AttachedCapIntersectionTransport
public import HodgeLean.Foundations.Program.G34Native.PrintedRootCup

@[expose] public section

/-! # Intersection transport through the retained root-coordinate factor

The cap equation is an explicit input on the same surface. The puncture
count is arbitrary, and the factor marking is the original one.
-/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.WeilHermitian
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Transport intersection through the saturated projector and root character,
with one rational scale for all classes.
Source: Hatcher, Algebraic Topology, §3.3; Bott–Tu, Differential Forms in
Algebraic Topology, §§5–6; Griffiths–Harris, Principles of Algebraic
Geometry, §0.4; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1–12.2. -/
theorem factor_intersection_transport_aux
    {r : ℕ} (D : GaloisCurveCover PrintedReflectionGroup r)
    (hr : 0 < r) (hp : (List.ofFn D.root).prod = 1)
    (hg : Subgroup.closure (Set.range D.root) = ⊤)
    (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hd : ∀ (h : PrintedReflectionGroup) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε))
    (hcap : ∀
    (P : b6m_H1 D.C →ₗ[ℤ] b3_periodLattice ℂ D.C)
    (hP : ∀ γ : b3_SmoothLoop ℂ D.C,
      P (b6m_loopClass D.C γ) = b3_latticePeriod ℂ D.C γ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C))
    (hQ : b3_IsIntersectionForm ℂ Q)
    (w : Homology ℤ (TopCat.of D.C) 2)
    (hw : ∀ x : D.C,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of D.C)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of D.C)).sc 1).g.hom),
    Q (P (Simplicial.capHomologyMap ℤ 1 1 φ hφ w))
      (P (((SingularChainComplex ℤ (TopCat.of D.C)).sc 1).moduleCatHomologyClass z)) =
        -φ z.1) :
    let B := printedCurveFactor D
    let hT := torusCohomology_cupProductOf (B.fiber D).X
    letI := hT.finite
    let E := polarizationForm hT (B.nondegenerate D)
    let J := ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩
    ∃ c : ℚ, c ≠ 0 ∧
      ∀ a b : hg_eqH1 printedParabolicRepresentation D.root,
        E (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd a))
          (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd b)) =
            c * (hg4_cupH1 printedParabolicRepresentation D.root 1 a b).re := by
  let B := printedCurveFactor D
  let hT := torusCohomology_cupProductOf (B.fiber D).X
  letI := hT.finite
  let E := polarizationForm (η := (B.fiber D).pol) hT (B.nondegenerate D)
  let J : {j : Module.End ℚ (HQ (B.fiber D).X 1) // j ∘ₗ j = (-3 : ℚ) • LinearMap.id} :=
    ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩
  change ∃ c : ℚ, c ≠ 0 ∧ ∀ a b,
    E (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd a))
      (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd b)) =
        c * (hg4_cupH1 printedParabolicRepresentation D.root 1 a b).re
  obtain ⟨ε, hε, hcup⟩ := B.scalarCup_polarization_of_cap D hr hp hg F hv he ht
    (fun x y => printedPrimitiveCoefficient_selfAdjoint D B.intersection B.intersection_spec x y) hcap
  have hskew : ∀ u v, E (J.1 u) v = -E u (J.1 v) :=
    (Symplectic.isRosatiSkew_iff_dualForm (B.nondegenerate D) (B.fiber D).W.J).1 (B.rosati D)
  have hJJ : ∀ u v, E (J.1 u) (J.1 v) = 3 * E u v :=
    (isSkew_iff (d := 3) (by norm_num) J.2 E).1 hskew
  have hεsq : (ε : ℚ) ^ 2 = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hε0 : (ε : ℚ) ≠ 0 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  refine ⟨(ε : ℚ) / 6, div_ne_zero hε0 (by norm_num), ?_⟩
  intro a b
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  let u := WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk a))
  let v := WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk b))
  have hcharI (c : hg_eqCocycles printedParabolicRepresentation D.root) :
      scalarCycleEvaluation D.root (fun e => (printedRootFunctional (c.1 e)).im) =
        characterOnCycles D.root (B.toCellularCharacters D F hv he ht
          (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk c)))) := by
    ext z
    change scalarCycleEvaluation D.root (fun e => (printedRootFunctional (c.1 e)).im) z =
      B.toCellularCharacters D F hv he ht
        (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk c)))
        (Submodule.Quotient.mk z)
    rw [printedCellularFactorMap_rational_character D F hv he ht hd]
    exact printedRootProjection_cycle D.root (QuadraticAlgebra.imₗ (-3 : ℚ) 0) c z
  have hcharR (c : hg_eqCocycles printedParabolicRepresentation D.root) :
      scalarCycleEvaluation D.root (fun e => (printedRootFunctional (c.1 e)).re) =
        characterOnCycles D.root (B.toCellularCharacters D F hv he ht
          (J.1 (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk c))))) := by
    ext z
    change scalarCycleEvaluation D.root (fun e => (printedRootFunctional (c.1 e)).re) z =
      B.toCellularCharacters D F hv he ht
        (J.1 (WithJ.equiv J (printedCellularFactorMap D F hv he ht hd (Submodule.Quotient.mk c))))
        (Submodule.Quotient.mk z)
    rw [printedCellularFactorMap_translated_character D F hv he ht hd]
    exact printedRootProjection_cycle D.root (QuadraticAlgebra.reₗ (-3 : ℚ) 0) c z
  have hi := hcup u v
    (fun e => (printedRootFunctional (a.1 e)).im) (fun e => (printedRootFunctional (b.1 e)).im)
    (printedRootProjection_cocycle D.root (QuadraticAlgebra.imₗ (-3 : ℚ) 0) a)
    (printedRootProjection_cocycle D.root (QuadraticAlgebra.imₗ (-3 : ℚ) 0) b) (hcharI a) (hcharI b)
  have hr' := hcup (J.1 u) (J.1 v)
    (fun e => (printedRootFunctional (a.1 e)).re) (fun e => (printedRootFunctional (b.1 e)).re)
    (printedRootProjection_cocycle D.root (QuadraticAlgebra.reₗ (-3 : ℚ) 0) a)
    (printedRootProjection_cocycle D.root (QuadraticAlgebra.reₗ (-3 : ℚ) 0) b) (hcharR a) (hcharR b)
  change hga_cupEval ℚ D.root _ _ = (ε : ℚ) * E (J.1 u) (J.1 v) at hr'
  rw [hJJ] at hr'
  have hroot := printedRootCup_real_coordinates D.root a.1 b.1
    (Submodule.mem_inf.mp a.property).1 (Submodule.mem_inf.mp b.property).1
  rw [hr', hi] at hroot
  change E u v = (ε : ℚ) / 6 *
    (hg4_cupH1 printedParabolicRepresentation D.root 1
      (Submodule.Quotient.mk a) (Submodule.Quotient.mk b)).re
  rw [hg4_cupH1_mk printedParabolicRepresentation D.root hp]
  rw [hroot]
  calc
    E u v = (ε : ℚ) ^ 2 * E u v := by rw [hεsq, one_mul]
    _ = _ := by ring

end HodgeLean.Foundations.Program.G34Native
