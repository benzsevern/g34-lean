module

public import HodgeLean.Foundations.Program.G34Native.FactorCurveRowsSpan
public import HodgeLean.Foundations.Program.G34Native.FactorScalarCupTransport
public import HodgeLean.Foundations.Program.G34Native.FactorScalarCupBilinear
public import HodgeLean.Foundations.Program.G34Native.FactorCharacterPairingExtension

@[expose] public section

/-! # Scalar cup transport on arbitrary rational factor classes -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The scalar cellular cup form on the original rational factor characters is
its inverse polarization up to one common orientation sign.
Source: Hatcher, Algebraic Topology, §§3.1–3.3;
Birkenhake–Lange, Complex Abelian Varieties, §§4.1–4.2, 5.3, 12.1. -/
theorem CurveFactorData.scalarCup_polarization_of_cap
    {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r)
    (B : CurveFactorData D) (hr : 0 < r) (hp : (List.ofFn D.root).prod = 1)
    (hg : Subgroup.closure (Set.range D.root) = ⊤)
    (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hadj : ∀ x y, B.intersection (b4_groupEnd ℂ B.coefficient x) y =
      B.intersection x (b4_groupEnd ℂ B.coefficient y))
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
    let E := polarizationForm (η := (B.fiber D).pol)
      (torusCohomology_cupProductOf (B.fiber D).X) (B.nondegenerate D)
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ (u v : HQ (B.fiber D).X 1) (α β : hg2_Edge G r → ℚ),
        hg2_delta1 ℚ ℚ D.root α = 0 → hg2_delta1 ℚ ℚ D.root β = 0 →
        scalarCycleEvaluation D.root α =
          characterOnCycles D.root (B.toCellularCharacters D F hv he ht u) →
        scalarCycleEvaluation D.root β =
          characterOnCycles D.root (B.toCellularCharacters D F hv he ht v) →
        hga_cupEval ℚ D.root α β = (c : ℚ) * E u v := by
  let E := polarizationForm (η := (B.fiber D).pol)
    (torusCohomology_cupProductOf (B.fiber D).X) (B.nondegenerate D)
  let P := (b6m_period_comparison D.C).choose
  obtain ⟨c, hc, hcup⟩ := attachedRationalCup_pairing_scale_of_cap hr F hp hg he ht
    P.toLinearMap B.intersection
    (fun x y => b3Rest_intersectionForm_skew (E := ℂ) (by simp)
      B.intersection B.intersection_spec y x)
    (fun w hw φ hφ z => hcap P.toLinearMap (b6m_period_comparison D.C).choose_spec
      B.intersection B.intersection_spec w hw φ hφ z)
  let U := LinearMap.ker (hg2_delta1 ℚ ℚ D.root)
  let C := (scalarCellularCup D.root).compl₁₂ U.subtype U.subtype
  let f := (scalarCycleEvaluation D.root).comp U.subtype
  let g := (characterOnCycles D.root).comp (B.toCellularCharacters D F hv he ht)
  have hrows (x y : B.lattice D) (α β : U)
      (ha : f α = g (B.pairingColumns D x)) (hb : f β = g (B.pairingColumns D y)) :
      C α β = (c : ℚ) * E (B.pairingColumns D x) (B.pairingColumns D y) := by
    have ha' (z : LinearMap.ker (hg2_bd1 ℤ D.root)) :
        z.1.sum (fun e n => (n : ℚ) * α.1 e) =
          (B.intersection (P (P.symm (x : b3_periodLattice ℂ D.C)))
            (P (hg8_H1map F (Submodule.Quotient.mk z))) : ℚ) := by
      have h := congrFun ha z
      change z.1.sum (fun e n => (n : ℚ) * α.1 e) =
        B.toCellularCharacters D F hv he ht (B.pairingColumn D x) (Submodule.Quotient.mk z) at h
      rw [B.pairingColumn_cellular D hadj F hv he ht, attachedPeriodEquiv_apply] at h
      simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h
    have hb' (z : LinearMap.ker (hg2_bd1 ℤ D.root)) :
        z.1.sum (fun e n => (n : ℚ) * β.1 e) =
          (B.intersection (P (P.symm (y : b3_periodLattice ℂ D.C)))
            (P (hg8_H1map F (Submodule.Quotient.mk z))) : ℚ) := by
      have h := congrFun hb z
      change z.1.sum (fun e n => (n : ℚ) * β.1 e) =
        B.toCellularCharacters D F hv he ht (B.pairingColumn D y) (Submodule.Quotient.mk z) at h
      rw [B.pairingColumn_cellular D hadj F hv he ht, attachedPeriodEquiv_apply] at h
      simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h
    have h := hcup α.1 β.1 α.property β.property
      (P.symm (x : b3_periodLattice ℂ D.C)) (P.symm (y : b3_periodLattice ℂ D.C)) ha' hb'
    change hga_cupEval ℚ D.root α.1 β.1 =
      (c : ℚ) * E (B.pairingColumn D x) (B.pairingColumn D y)
    rw [B.pairingColumn_polarization D]
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Int.cast_mul] using h
  refine ⟨c, hc, fun u v α β hα hβ ha hb => ?_⟩
  exact characterPairing_eq_of_integral_rows (B.pairingColumns D) (B.pairingColumns_span D)
    E C (c : ℚ) f g hrows u v ⟨α, hα⟩ ⟨β, hβ⟩ ha hb

end HodgeLean.Foundations.Program.G34Native
