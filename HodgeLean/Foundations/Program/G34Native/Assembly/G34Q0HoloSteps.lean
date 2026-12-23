module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0HoloStepsProofs

/-! # One-step inputs for the holomorphy of the G34 ordinary classifier (L3.3')

Scope. Two inputs of `weilClassifyingMap_analytification_isHom` are stated here:
`chosenModel_paperClassifyingMap_isHom` and `paperClassifyingMap_isHom_transfer`, both in
`G34Q0CoverageInputSteps`. This module states the one new step of each:

* H1 (for L3.3'(i)): on the chosen ordinary model the paper classifying map is continuous with
  holomorphic affine evaluations, given a C-trim classifying chart at every period. Main's C3b
  body builds the same map (`G34CTrimClassifyingChartProofs.ordinaryPoint`, equal by `rfl`) and
  proves both clauses inside an existential, so the step restates that content for this map.
* H2 (for L3.3'(ii)): two theta-type fine moduli are compared by a morphism over `ℂ` whose point
  map carries one paper classifying map to the other.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34Q0HoloSteps

open G34PaperHmwc G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- H1. Given a C-trim classifying chart at every period, the paper classifying map of `D` into the
chosen ordinary model is continuous and every regular function on an affine open of the model
evaluates holomorphically along it. Consumer: `chosenModel_paperClassifyingMap_isHom_aux`
(`G34Q0CoverageInputStepsProofs.lean`), with the promoted
`G34PaperModuliA2W.isHom_of_affineEvaluations` and `hchart` from `exists_cTrimClassifyingChart` and
`cTrimNativeWitness_nonempty`. Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150 (the fine moduli
`ℳ` and the classifying point), and §6 proof of Theorem `thm:transfer`, TeX 369 (the local period
map is holomorphic) (checked against source). -/
theorem chosenModel_paperClassifyingMap_affineEvaluations {n : ℕ} (hn : 3 ≤ n)
    (D : MarkedFibres n) (hchart : ∀ b : B, Nonempty (CTrimClassifyingChart D b)) :
    Continuous (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj
      D.thetaType) ∧
    ∀ (U : (g34ChosenOrdinaryModel n hn).M.Opens), IsAffineOpen U →
      ∀ a : Γ((g34ChosenOrdinaryModel n hn).M, U),
        (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B).IsHolFun
          (fun m : G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj
              D.thetaType ⁻¹' Point.overOpen U ↦
            Point.evaluate U a (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt
              D.obj D.thetaType m)) :=
  chosenModel_paperClassifyingMap_affineEvaluations_aux hn D hchart

/-- H2. For two theta-type fine moduli `M`, `M'` of the same moduli problem there is a morphism
`f : M ⟶ M'` over `ℂ` whose point map carries the paper classifying map of `obj` into `M` to the one
into `M'`. Consumer: `paperClassifyingMap_isHom_transfer_aux`
(`G34Q0CoverageInputStepsProofs.lean`), with `f4_map_isHom f` and `anrem_isHom_comp` (composition in
`G34Q0HoloStepsOpenChecks.transfer_of_pointMap`). Source: G34 v1.5, §2.1 `subsec:moduli`, TeX
148–150 (checked against source); FLT port at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`Scheme.existsUnique_hom_over_of_forall_schemeHomOver` (the comparison morphism of two fine moduli).
-/
theorem exists_pointMap_paperClassifyingMap_eq {g N n : ℕ} {δ : Fin g → ℕ}
    [∀ i, NeZero (δ i)] {M M' : Scheme.{0}} {πM : M ⟶ CSpec} {πM' : M' ⟶ CSpec}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    {pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM'}
    (h : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (h' : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M' πM' pt')
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme) :
    ∃ f : Over.mk πM ⟶ Over.mk πM',
      G34PDBridge.paperClassifyingMap pt' obj hQ =
        Point.map f ∘ G34PDBridge.paperClassifyingMap pt obj hQ :=
  exists_pointMap_paperClassifyingMap_eq_aux h h' obj hQ

#print axioms chosenModel_paperClassifyingMap_affineEvaluations
#print axioms exists_pointMap_paperClassifyingMap_eq

end HodgeLean.Foundations.Program.G34Native.G34Q0HoloSteps
