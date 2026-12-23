module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageInputStepsProofs

/-! # One-step inputs of the G34 Q0 unit 8 inputs L1–L3

Scope. The one-step inputs below are each a typed statement, with its proof in
`G34Q0CoverageInputStepsProofs`:

* L1 (`paperPoint_exists_periodMarking`): L1.0 (a)–(c) on the presenting pair at a classifying
  point, L1.1 (a)–(c) transport along an isomorphism, L1.2 the filtration of the marked theta
  model, L1.3 level and order (two steps), L1.4 cubic line and refinement;
* L2 (`objPair_weilIso_of_periodMarking`): L2.1 the cover bijection, L2.3 (a) group law and level
  points, (b) action (two steps), (c) Appell–Humbert uniqueness and the GAGA application;
* L3 (`weilClassifyingMap_analytification_isHom`): L3.2b the finite lift on manifold sources
  (its local form L3.2a is `MonicRootHolomorphic`), L3.3' holomorphy of the ordinary classifier
  (chosen model, then transfer).

L3 is wired through L3.2b and L3.3'; L1 and L2 are not wired here (the assembly is not a direct
application).
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperHmwcContinuity G34PaperQuotient

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E₀" => weil_period_E (weil_period_diag 3 1)
local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "graphPoint" => fun m v ↦
  theta m (QuotientAddGroup.mk (Submodule.mkQ (filtration m) (graphQuotientLift v)))

/-- L1.0(a). The Weil pair of `D` at `m` presents the paper fibre at the
classifying point of `m`, and its fibre isomorphism followed by `D.objIso m` is `K.paperIso`.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–150 and 371
(checked against source). -/
theorem paperPoint_objPair_fibreIso {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    ∃ hcl : (K.ptK ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m)).1 =
        (K.paperPoint D hc m).left ≫ (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι,
      (PaperFibrePresentation.fibreIso
          (⟨objPair D.obj D.thetaType D.w m, hcl⟩ : PaperFibrePresentation K D (K.paperPoint D hc m))
          hn ≪≫ D.objIso m) = K.paperIso D hn hc m :=
  paperPoint_objPair_fibreIso_aux K D hn hc m

/-- L1.0(b). The paper fibre at the classifying point of `m` is projective.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: G34 v1.5, proof of Theorem `thm:transfer`, TeX 371 (checked against source). -/
theorem paperPoint_fibre_isProjective {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    IsProjective (paperFibre K D hn (K.paperPoint D hc m)).hom :=
  paperPoint_fibre_isProjective_aux K D hn hc m

/-- L1.0(c). The comparison `K.paperIso` is a homomorphism of group objects. Consumer:
`paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1). Source: G34 v1.5,
proof of Theorem `thm:transfer`, TeX 371 (checked against source); Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §1.2 (citation not checked against the text). -/
theorem paperIso_isMonHom {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    IsMonHom (K.paperIso D hn hc m).hom :=
  paperIso_isMonHom_aux K D hn hc m

/-- L1.1(a). A marked uniformization transports along an isomorphism, with a
change of lattice coordinates that sends the chosen integral basis to the chosen integral basis.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and
Proposition 1.1.2 (citation not checked against the text). -/
theorem exists_markedUniformization_of_iso {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (u : MarkedUniformization X) :
    ∃ (u' : MarkedUniformization Y) (ψ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
      (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration),
      u'.filtration = u.filtration.map (ψ.toLinearMap.baseChange ℂ) ∧
      (∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (ψ l)) ∧
      (∀ z, u'.cover (A z) = Point.map e.hom (u.cover z)) ∧
      ∃ hr : Module.finrank ℤ (Fin u.rank → ℤ) = Module.finrank ℤ (Fin u'.rank → ℤ),
        ∀ i, ψ (Module.finBasis ℤ _ i) = Module.finBasis ℤ _ (Fin.cast hr i) :=
  exists_markedUniformization_of_iso_aux e u

/-- L1.1(b). A group isomorphism identifies the period lattices and their loops.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and §1.2
(citation not checked against the text). -/
theorem exists_abelianPeriodLattice_equiv_of_iso {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) [IsMonHom e.hom] :
    ∃ φ : abelianPeriodLattice X ≃+ abelianPeriodLattice Y,
      ∀ l (t : UnitAddCircle),
        Point.map e.hom (abelianLatticeLoop X l t) = abelianLatticeLoop Y (φ l) t :=
  exists_abelianPeriodLattice_equiv_of_iso_aux e

/-- L1.1(c). Character-factor coordinates transport along an isomorphism and
a compatible change of cover coordinates, to any character `χ'` whose product with the basis
semicharacter of the transported form matches that of `χ` and `Q`.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3 and
Lemma 2.4.7 (citation not checked against the text). -/
theorem hasCharacterFactorCoordinates_of_iso {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) {u : MarkedUniformization X} {u' : MarkedUniformization Y}
    (ψ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
    (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
    (hA : ∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (ψ l))
    (hcover : ∀ z, u'.cover (A z) = Point.map e.hom (u.cover z))
    {L : X.left.Modules} {L' : Y.left.Modules}
    (hL : Nonempty ((Scheme.Modules.pullback e.inv.left).obj L ≅ L'))
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {χ : AddChar (Fin u.rank → ℤ) ℂ} {k : ℕ}
    (χ' : AddChar (Fin u'.rank → ℤ) ℂ)
    (hχ : ∀ l, χ' (ψ l) * (b5_chi _ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) : ℂ) =
      χ l * (b5_chi _ Q l : ℂ))
    (h : HasCharacterFactorCoordinates X L u Q χ k) :
    Nonempty (HasCharacterFactorCoordinates Y L' u'
      (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) χ' k) :=
  hasCharacterFactorCoordinates_of_iso_aux e ψ A hA hcover hL χ' hχ h

/-- (c2) of the L1.1(c) split. On one variety, character-factor coordinates move along a change
of cover coordinates `A` that extends the lattice change `ψ`, to any character `χ'` whose product
with the basis semicharacter of the transported form matches that of `χ` and `Q`.
Consumer: `hasCharacterFactorCoordinates_of_iso_aux` (`G34Q0CoverageInputStepsProofs.lean`,
L1.1(c)), at the transported uniformization and `u'`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lem. 2.4.7
(citation not checked against the text). -/
theorem hasCharacterFactorCoordinates_of_coverEquiv {X : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {u₁ u₂ : MarkedUniformization X}
    (ψ : (Fin u₁.rank → ℤ) ≃ₗ[ℤ] (Fin u₂.rank → ℤ))
    (A : b5_V (Fin u₁.rank → ℤ) u₁.filtration ≃ₗ[ℂ] b5_V (Fin u₂.rank → ℤ) u₂.filtration)
    (hA : ∀ l, A (b5_lattice _ u₁.filtration l) = b5_lattice _ u₂.filtration (ψ l))
    (hcover : ∀ z, u₂.cover (A z) = u₁.cover z) {L : X.left.Modules}
    {Q : LinearMap.BilinForm ℤ (Fin u₁.rank → ℤ)} {χ : AddChar (Fin u₁.rank → ℤ) ℂ} {k : ℕ}
    (χ' : AddChar (Fin u₂.rank → ℤ) ℂ)
    (hχ : ∀ l, χ' (ψ l) * (b5_chi _ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) : ℂ) =
      χ l * (b5_chi _ Q l : ℂ))
    (h : HasCharacterFactorCoordinates X L u₁ Q χ k) :
    Nonempty (HasCharacterFactorCoordinates X L u₂
      (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) χ' k) :=
  hasCharacterFactorCoordinates_of_coverEquiv_aux ψ A hA hcover χ' hχ h

/-- L1.2. The marked theta model of `exists_graphMarkedThetaModel`, with the
cover filtration equal to the period filtration of `m` in the native coordinates.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: G34 v1.5, §2.1 and §6 proof of the transfer theorem, TeX 149–150 and 369–371
(checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Thm. 2.2.3, §4.1 and Cor. 4.5.3 (as checked in `G34GraphMarkedThetaModel`). -/
theorem exists_graphMarkedThetaModel_filtration (m : B) :
    let c := graphCubeFrameAt m
    let p₀ : c.domain := ⟨m, c.center_mem⟩
    let J := (c.chart.2.2 p₀).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom
    ∃ (u : MarkedUniformization X[m])
      (ν : Λ ≃ₗ[ℤ] (Fin u.rank → ℤ))
      (t : Cover ≃ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
      (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
      (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
      (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
      (b : Module.Basis (Fin (c.n + 1)) ℂ
        (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
      (hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin u.rank → ℤ)),
      (∀ i, ν (Module.finBasis ℤ Λ i) =
        Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i)) ∧
      (∀ l l', Q (ν l) (ν l') = E₀ l l') ∧
      (∀ v l, t (v + graphPeriodShift m l) = t v + b5_lattice _ u.filtration (ν l)) ∧
      (∀ v, u.cover (t v) = graphPoint m v) ∧
      (∀ z, Point.map e.hom (u.cover (z + 0)) = b5_thetaCover _ u.filtration u.weightOne Q hQ z) ∧
      (∀ i v, (b i).val (t v) = (c.basis p₀ i).val (graphThetaCoordinates m v)) ∧
      J = e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b ∧
      u.filtration = (filtration m).map (ν.toLinearMap.baseChange ℂ) :=
  exists_graphMarkedThetaModel_filtration_aux m

/-- L1.3 (level). The ordered level point `i` of `D` at `m` is the graph period
point at `t = 1/n` of the `i`-th basis vector.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 150, and proof of Theorem `thm:transfer`, TeX 371
(checked against source). -/
theorem markedFibres_level_eq_graphPeriodPoint {n : ℕ} (D : MarkedFibres n) (m : B)
    (i : Fin (2 * 8)) :
    Point.map (D.objIso m).hom (Over.homMk ((D.obj m).P i).1 ((D.obj m).P i).2) =
      graphPeriodPoint m ((n : ℝ)⁻¹) (Pi.basisFun ℤ I (Fintype.equivOfCardEq (by decide) i)) :=
  markedFibres_level_eq_graphPeriodPoint_aux D m i

/-- L1.3 (order, first step). A homomorphism of group objects maps lattice loops to lattice loops
through a homomorphism of period lattices. Consumer: `paperPoint_exists_periodMarking_aux`
(`G34Q0CoverageInputsProofs.lean:23`, L1). Source: Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), §1.2 (citation not checked against the text). -/
theorem exists_latticeHom_of_isMonHom {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsMonHom f] :
    ∃ ρ : abelianPeriodLattice X →+ abelianPeriodLattice Y,
      ∀ l (t : UnitAddCircle),
        Point.map f (abelianLatticeLoop X l t) = abelianLatticeLoop Y (ρ l) t :=
  exists_latticeHom_of_isMonHom_aux f

/-- L1.3 (order, second step). An endomorphism of the theta fibre whose pullback
on degree one is the generator `J` acts on the graph period loops by `weil_period_omega`.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: G34 v1.5, Definition `def:weiltype` and §2.1, TeX 139–141 and 149–150 (checked against
source); van Geemen, LNM 1594 (1994), §5.10 (as cited in `G34OrderSignChecks`). -/
theorem graphPeriodPoint_generator_eq_omega (m : B) (f : ((F).univ m).X ⟶ ((F).univ m).X)
    (hf : CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap f)) 1 = ((F).univ m).W.J)
    (ρ : Λ → Λ)
    (hρ : ∀ l (t : ℝ), Point.map f (graphPeriodPoint m t l) = graphPeriodPoint m t (ρ l)) :
    ∀ l, ρ l = (weil_period_omega : Λ →ₗ[ℤ] Λ) l :=
  graphPeriodPoint_generator_eq_omega_aux m f hf ρ hρ

/-- L1.4 (cubic). On the marked theta model, the retained line of `D` at `m`
has Appell–Humbert coordinates for `3 • Q` and the translation character at `0`.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and
Lem. 2.4.7, and G34 v1.5, §2.1, TeX 149–150 (as checked in `G34CubicLineAppellHumbert`). -/
theorem graphMarkedThetaModel_cubicLine {n : ℕ} (D : MarkedFibres n) (m : B)
    (u : MarkedUniformization X[m]) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : X[m] ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (b : Module.Basis (Fin ((graphCubeFrameAt m).n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover _ u.filtration u.weightOne Q hQ z)
    (hJ : ((graphCubeFrameAt m).chart.2.2 ⟨m, (graphCubeFrameAt m).center_mem⟩).choose ≫
        (ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n).hom =
      e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q hQ b) :
    let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
    let Lm := (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol
    b2_IsRiemannForm _ u.filtration (3 • Q) ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates X[m] Lm u (3 • Q) χ 1) :=
  graphMarkedThetaModel_cubicLine_aux D m u Q hQ e b he hJ

/-- L1.4 (refinement). For coordinates `ν` sending the chosen integral basis to
the chosen integral basis, the translation character at `0` times the basis semicharacter of
`3 • Q` is the sign of the retained refinement.
Consumer: `paperPoint_exists_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:23`, L1).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2 and Theorem 2.2.3
(citation not checked against the text); G34 v1.5, §2.1, TeX 149–150 (checked against source). -/
theorem graphMarkedThetaModel_refinement (m : B) (u : MarkedUniformization X[m])
    (ν : Λ ≃ₗ[ℤ] (Fin u.rank → ℤ))
    (hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin u.rank → ℤ))
    (hν : ∀ i, ν (Module.finBasis ℤ Λ i) = Module.finBasis ℤ (Fin u.rank → ℤ) (Fin.cast hrank i))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hpol : ∀ l l', Q (ν l) (ν l') = E₀ l l') :
    let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
    ∀ l, χ (ν l) * (b5_chi _ (3 • Q) (ν l) : ℂ) = if lineRefinement l = 0 then 1 else -1 :=
  graphMarkedThetaModel_refinement_aux m u ν hrank hν Q hpol

/-- L2.1. A change of lattice coordinates carrying one cover filtration to the
other gives a biholomorphic bijection of complex points compatible with the covers.
Consumer: `objPair_weilIso_of_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:39`, L2).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Proposition 1.2.1
(citation not checked against the text). -/
theorem exists_coverEquiv_of_filtration_map {X Y : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (u : MarkedUniformization X) (u' : MarkedUniformization Y)
    (φ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin u'.rank → ℤ))
    (hφ : u'.filtration = u.filtration.map (φ.toLinearMap.baseChange ℂ)) :
    ∃ (A : b5_V (Fin u.rank → ℤ) u.filtration ≃ₗ[ℂ] b5_V (Fin u'.rank → ℤ) u'.filtration)
      (Φ : ComplexPoint X ≃ ComplexPoint Y),
      (∀ l, A (b5_lattice _ u.filtration l) = b5_lattice _ u'.filtration (φ l)) ∧
      (∀ z, Φ (u.cover z) = u'.cover (A z)) ∧
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ)) ω Φ ∧
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim Y.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ)) ω Φ.symm :=
  exists_coverEquiv_of_filtration_map_aux u u' φ hφ

/-- L2.3(a). A pointed isomorphism carrying level points to level points and the polarization to the
polarization locally on the base is a local pullback morphism. Consumer:
`objPair_weilIso_of_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:39`, L2). Source: Mumford,
*Abelian Varieties* (1970), §4, Corollary 1 (rigidity; citation not checked against the text); G34
v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source). -/
theorem isLocalPullbackHom_of_pointed {g d n : ℕ} {X X' : PolarisedAbelianScheme g d n ℂ}
    (e : Over.mk X.f ≅ Over.mk X'.f)
    (h1 : (X.L.one (𝟙 _)).1 ≫ e.hom.left = (X'.L.one (𝟙 _)).1)
    (hP : ∀ i, (X.P i).1 ≫ e.hom.left = (X'.P i).1)
    (hpol : Polarisation.LocIsoOnBase X.f ((Scheme.Modules.pullback e.hom.left).obj X'.pol) X.pol) :
    SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) X' X e.hom.left :=
  isLocalPullbackHom_of_pointed_aux e h1 hP hpol

/-- L2.3(b), first step. Two homomorphisms of group objects that agree on every lattice loop agree
on complex points. Consumer: `objPair_weilIso_of_periodMarking_aux`
(`G34Q0CoverageInputsProofs.lean:39`, L2). Source: Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), §1.1 (citation not checked against the text). -/
theorem point_map_eq_of_latticeLoops {X Y : Over CSpec}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [GrpObj Y]
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (h : ∀ l (t : UnitAddCircle),
      Point.map f (abelianLatticeLoop X l t) = Point.map g (abelianLatticeLoop X l t)) :
    Point.map f = Point.map g :=
  point_map_eq_of_latticeLoops_aux f g h

/-- L2.3(b), second step. A pointed isomorphism commuting with the generator
`⟨0, 1⟩` on complex points intertwines the two actions of `O`.
Consumer: `objPair_weilIso_of_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:39`, L2).
Source: G34 v1.5, Definition `def:weiltype`, TeX 139–141 (checked against source); Mumford,
*Abelian Varieties* (1970), §4, Corollary 1 (rigidity; citation not checked against the text). -/
theorem weilAct_comm_of_generator {sig g d n : ℕ} {star : O → O}
    {X X' : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) (w' : WeilStructure O star sig X')
    (e : Over.mk X.f ≅ Over.mk X'.f)
    (h1 : (X.L.one (𝟙 _)).1 ≫ e.hom.left = (X'.L.one (𝟙 _)).1)
    (hgen : ∀ p : ComplexPoint (Over.mk X.f),
      Point.map ((Over.homMk (w.act ⟨0, 1⟩) (w.act_over ⟨0, 1⟩) : Over.mk X.f ⟶ Over.mk X.f) ≫
          e.hom) p =
        Point.map (e.hom ≫
          (Over.homMk (w'.act ⟨0, 1⟩) (w'.act_over ⟨0, 1⟩) : Over.mk X'.f ⟶ Over.mk X'.f)) p) :
    ∀ x : O, w.act x ≫ e.hom.left = e.hom.left ≫ w'.act x :=
  weilAct_comm_of_generator_aux w w' e h1 hgen

/-- L2.3(c), Appell–Humbert uniqueness. Two lines with character-factor
coordinates for the same uniformization, form, character and power have isomorphic
analytifications.
Consumer: `objPair_weilIso_of_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:39`, L2).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3
(citation not checked against the text). -/
theorem nonempty_analyticIso_of_characterFactorCoordinates {X : Over CSpec}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L L' : X.left.Modules} {u : MarkedUniformization X}
    {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)} {χ : AddChar (Fin u.rank → ℤ) ℂ} {k : ℕ}
    (h : HasCharacterFactorCoordinates X L u Q χ k)
    (h' : HasCharacterFactorCoordinates X L' u Q χ k) :
    Nonempty ((analytifyModules X).obj L ≅ (analytifyModules X).obj L') :=
  nonempty_analyticIso_of_characterFactorCoordinates_aux h h'

/-- L2.3(c), GAGA. An isomorphism of analytified lines gives isomorphic lines locally on the base.
Consumer: `objPair_weilIso_of_periodMarking_aux` (`G34Q0CoverageInputsProofs.lean:39`, L2). Source:
Serre, GAGA, Ann. Inst. Fourier 6 (1956), §3, Théorème 3 (citation not checked against the text),
through `exists_algebraicLineIso_of_analyticIso` and `gagaLineGlobalSectionSurjectivity`. -/
theorem locIsoOnBase_of_analyticIso (X : Over CSpec)
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (L L' : Line X.left)
    (e : (analytifyModules X).obj L.module ≅ (analytifyModules X).obj L'.module) :
    Polarisation.LocIsoOnBase X.hom L.module L'.module :=
  locIsoOnBase_of_analyticIso_aux X L L' e

/-- L3.2b. A continuous lift, along a finite morphism, of a holomorphic map from a complex manifold
is holomorphic. Consumer: `weilClassifyingMap_analytification_isHom_aux`
(`G34Q0CoverageInputsProofs.lean:56`, L3). Source: Grauert–Remmert, *Coherent Analytic Sheaves*
(1984), §2.3 (finite maps; citation not checked against the text); SGA 1 (1971), Exposé XII, §1.1
(citation not checked against the text). -/
theorem isHom_lift_of_finite {X Y : Over CSpec}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : X ⟶ Y) [IsFinite p.left]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace V Z] [IsManifold 𝓘(ℂ, V) ω Z]
    [T2Space Z] [SecondCountableTopology Z]
    (f : Z → ComplexPoint X) (hf : Continuous f)
    (hpf : an_IsHom (an_manifoldSpace V Z) (f4_analytification Y) (Point.map p ∘ f)) :
    an_IsHom (an_manifoldSpace V Z) (f4_analytification X) f :=
  isHom_lift_of_finite_aux p f hf hpf

/-- L3.3'(i). The classifying map of `D` into the chosen ordinary model is
holomorphic.
Consumer: `weilClassifyingMap_analytification_isHom_aux` (`G34Q0CoverageInputsProofs.lean:56`, L3).
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150, and proof of Theorem `thm:transfer`, TeX 369
(checked against source). -/
theorem chosenModel_paperClassifyingMap_isHom {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    [LocallyOfFiniteType (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom]
    [QuasiCompact (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom]
    [IsSeparated (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (f4_analytification (Over.mk (g34ChosenOrdinaryModel n hn).πM))
      (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj D.thetaType) :=
  chosenModel_paperClassifyingMap_isHom_aux hn D

/-- L3.3'(ii). Holomorphy of the classifying map of `D` transfers between two
fine ordinary models.
Consumer: `weilClassifyingMap_analytification_isHom_aux` (`G34Q0CoverageInputsProofs.lean:56`, L3).
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source); FLT port at
6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` (uniqueness of the fine moduli). -/
theorem paperClassifyingMap_isHom_transfer {n : ℕ} (M M' : OrdinaryModel n)
    (D : MarkedFibres n)
    [LocallyOfFiniteType (Over.mk M.πM).hom] [QuasiCompact (Over.mk M.πM).hom]
    [IsSeparated (Over.mk M.πM).hom]
    [LocallyOfFiniteType (Over.mk M'.πM).hom] [QuasiCompact (Over.mk M'.πM).hom]
    [IsSeparated (Over.mk M'.πM).hom]
    (h : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M.πM))
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType)) :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M'.πM))
      (G34PDBridge.paperClassifyingMap M'.pt D.obj D.thetaType) :=
  paperClassifyingMap_isHom_transfer_aux M M' D h

#print axioms paperPoint_objPair_fibreIso
#print axioms paperPoint_fibre_isProjective
#print axioms paperIso_isMonHom
#print axioms exists_markedUniformization_of_iso
#print axioms exists_abelianPeriodLattice_equiv_of_iso
#print axioms hasCharacterFactorCoordinates_of_iso
#print axioms hasCharacterFactorCoordinates_of_coverEquiv
#print axioms exists_graphMarkedThetaModel_filtration
#print axioms markedFibres_level_eq_graphPeriodPoint
#print axioms exists_latticeHom_of_isMonHom
#print axioms graphPeriodPoint_generator_eq_omega
#print axioms graphMarkedThetaModel_cubicLine
#print axioms graphMarkedThetaModel_refinement
#print axioms exists_coverEquiv_of_filtration_map
#print axioms isLocalPullbackHom_of_pointed
#print axioms point_map_eq_of_latticeLoops
#print axioms weilAct_comm_of_generator
#print axioms nonempty_analyticIso_of_characterFactorCoordinates
#print axioms locIsoOnBase_of_analyticIso
#print axioms isHom_lift_of_finite
#print axioms chosenModel_paperClassifyingMap_isHom
#print axioms paperClassifyingMap_isHom_transfer

end HodgeLean.Foundations.Program.G34Native.G34Q0CoverageInputSteps
