module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedPolynomialEquationIdeal
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs
public import HodgeLean.Foundations.Program.WeilSpreadingFrame
public import HodgeLean.Foundations.Program.WeilLocusSpreadingStatements
public import HodgeLean.Papers.WeilTransfer

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

set_option maxHeartbeats 400000 in
theorem markedPrintedSpread_of_hilbert_aux
    (F : wtr_UniversalFamily 4 1)
    (L : d1_LocalSystem B)
    (mark : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m)
    (hflat : ∀ {m m'} (path : Path.Homotopic.Quotient m m'),
      (weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W (((F).member m).polarized.isWeilType)).map
        ((mark m).trans (L.transport path)).toLinearMap =
      (weilClassOf (finiteBetti_abelian ((F).univ m').X)
        (spec_bettiDeRhamIso_abelian ((F).univ m').X)
        (hodgeDecomposition_of_abelian ((F).univ m').X)
        (torusCohomology_cupProductOf ((F).univ m').X) ((F).univ m').W
        (((F).member m').polarized.isWeilType)).map (mark m').toLinearMap)
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hGrowth : ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K)
    (M : Over (Spec ↧ℂ))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (_hqOrbit : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (f4_analytification M) q)
    (hRelative : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        L.fiber (⟨0, wtr_zero_mem 4⟩ : B)),
      (∀ m (path : Path.Homotopic.Quotient m (⟨0, wtr_zero_mem 4⟩ : B)),
        frame m = (mark m).trans (L.transport path)) →
      (∀ (n : ℕ) (P : Polynomial ℚ), (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
        ∃ (D k N : ℕ)
          (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
          (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData),
          (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
            I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ d ≤ D, a.IsHomogeneous d} ∧
            quotientHilbertFunction n I.ideal D = k) ∧
          (∀ g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure), J ≤ g.left.ker ↔
            ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧
              (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
                (equationSpace n I.ideal D).map e.toLinearMap)) →
      MarkedRelativeHilbertSpaces F M A q ×
        f1_CycleParametrization (Fin (4 ^ 2) → ℂ) B (f1_fibreClasses (F).univ frame)) :
    ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
        {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C := by
  let b₀ : B := ⟨0, wtr_zero_mem 4⟩
  letI := wtr_domain_simplyConnectedSpace 4
  let S : ∀ m, Submodule ℚ (HQ (F.univ m).X (2 * f1_weilDegree (F.univ m))) :=
    fun m ↦ weilClassOf (finiteBetti_abelian (F.univ m).X)
      (spec_bettiDeRhamIso_abelian (F.univ m).X)
      (hodgeDecomposition_of_abelian (F.univ m).X)
      (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W
      ((F.member m).polarized.isWeilType)
  obtain ⟨frame, W, hPath, hImage⟩ :=
    exists_transportFrame b₀ _ L.fiber mark (fun pathClass ↦ L.transport pathClass) S
      (fun m pathClass ↦ hflat (m := m) (m' := b₀) pathClass)
  exact weilAlgLocusSpreading F.univ frame W (fun m _ ↦ hImage m)
    (fun m ↦ (F.member m).polarized.isWeilType)
    (hRelative frame hPath (exists_fixedPolynomialEquationIdeal minimumDegree hGrowth)).2

#print axioms markedPrintedSpread_of_hilbert_aux

end HodgeLean.Foundations.Program.G34Native
