module

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadBettiDefs
public import HodgeLean.Foundations.Program.WeilLocusSpreadingStatements
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertGrowthFromExpansion
public import HodgeLean.Foundations.Library.Hilbert.RelativeWordCycle
public import HodgeLean.Foundations.Library.Hilbert.ResolvedCycleParametrization

/-! # Spreading at the boundary universal family

Assembly from explicit premises.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open Set MvPolynomial
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local macro "originPoint" : term => `((⟨0, wtr_zero_mem 4⟩ : B))
local macro "V(" m:term ")" : term => `(HQ ((F).univ $m).X (2 * f1_weilDegree ((F).univ $m)))
local macro "D(" m:term ")" : term => `(f1_weilDegree ((F).univ $m))
local macro "X(" m:term ")" : term => `(((F).univ $m).X.left)
local notation "Polys" => {p : Polynomial ℚ // Polynomial.natDegree p = 4}

local instance (m : B) : CompactSpace (X(m)) :=
  QuasiCompact.compactSpace_of_compactSpace ((F).univ m).X.hom

namespace Spread

/-- Regard the integral subscheme of the restricted universal ideal as a word component
on the marked fibre, via the specified fibre isomorphism.
Source: G34 v1.5, §6, Lemma 6.1, ordered tuples of subschemes on a common fibre.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def componentOfRestrictedIdeal {X Y : Scheme.{0}} {d : ℕ}
    (I : X.IdealSheafData) (e : X ≅ Y)
    (hI : IsIntegral I.subscheme)
    (hcodim : ∀ h : IsIntegral I.subscheme, letI := h
      Order.coheight ((I.subschemeι ≫ e.hom) (genericPoint I.subscheme)) = d) :
    RelativeWordCycleComponent Y d :=
  { source := I.subscheme
    integral := hI
    embedding := I.subschemeι ≫ e.hom
    closedImmersion := inferInstance
    codim := hcodim hI }

/-- Use the canonical ideal once it is identified with the tested factor ideal.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def componentOfIdentifiedIdeal {X Y : Scheme.{0}} {d : ℕ}
    (I J : X.IdealSheafData) (hIJ : I = J) (e : X ≅ Y)
    (hI : IsIntegral I.subscheme)
    (hcodim : ∀ h : IsIntegral I.subscheme, letI := h
      Order.coheight ((I.subschemeι ≫ e.hom) (genericPoint I.subscheme)) = d) :
    RelativeWordCycleComponent Y d :=
  componentOfRestrictedIdeal J e (hIJ ▸ hI) (hIJ ▸ hcodim)

/-- The weighted cycle of the ordered Hilbert word specified at a resolution point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def resolvedWordCycle {Base PolyIndex Index : Type} {X : Base → Scheme.{0}} {d : Base → ℕ}
    {Factors : PolyIndex → Base → Type} {N : Index → Type} (word : Index → List PolyIndex)
    (cover : ∀ i, N i → Σ m : Base, WordProductFibre Factors m (word i))
    (component : ∀ p m, Factors p m → RelativeWordCycleComponent (X m) (d m))
    (i : Index) (n : N i) : codimensionCycleSubgroup (X (cover i n).1) (d (cover i n).1) :=
  wordProductLabel (fun p m a ↦ (component p m a).cycle)
    (cover i n).1 (word i) (cover i n).2

private theorem resolvedWordCycle_effective
    {Base PolyIndex Index : Type} {X : Base → Scheme.{0}} {d : Base → ℕ}
    {Factors : PolyIndex → Base → Type} {N : Index → Type} (word : Index → List PolyIndex)
    (cover : ∀ i, N i → Σ m : Base, WordProductFibre Factors m (word i))
    (component : ∀ p m, Factors p m → RelativeWordCycleComponent (X m) (d m))
    (i : Index) (n : N i) (x : X (cover i n).1) :
    0 ≤ resolvedWordCycle word cover component i n x :=
  relativeWordCycle_effective component
    (P := fun w ↦ Σ m : Base, WordProductFibre Factors m w) (fun _ z ↦ z)
    (word i) (cover i n) x

/-- The cycle class of a word on the fibre of its common parameter.
Source: G34 v1.5, §6, Lemma 6.1, taking classes on the common fibre.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def wordClass {Base Index : Type} {X : Base → Scheme.{0}} {d : Base → ℕ}
    [∀ b, CompactSpace (X b)] {Factors : Index → Base → Type}
    (component : ∀ i b, Factors i b → RelativeWordCycleComponent (X b) (d b))
    {T : List Index → Type}
    (cover : ∀ w, T w → Σ b : Base, WordProductFibre Factors b w)
    {V : Base → Type} [∀ b, AddCommGroup (V b)]
    (classOf : ∀ b (x : X b), Order.coheight x = d b → V b)
    (w : List Index) (t : T w) : V (cover w t).1 :=
  cycleClassOnCyclesOfComponents (classOf (cover w t).1) (relativeWordCycle component cover w t)

set_option maxHeartbeats 400000 in
/-- Resolve the cycle parametrization on abstract fibres from ordered Hilbert word data.
Source: G34 v1.5, §6, Lemma 6.1, the ordered fibre products and their resolutions.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem resolvedWordParametrization
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Base : Type} [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
    [ChartedSpace E Base] [IsManifold 𝓘(ℂ, E) ω Base]
    {X : Base → Scheme.{0}} {d : Base → ℕ} [∀ b, CompactSpace (X b)]
    {V : Base → Type} [∀ b, AddCommGroup (V b)] {W : Type}
    (classOf : ∀ b (x : X b), Order.coheight x = d b → V b)
    (frame : ∀ b, V b → W)
    {Index : Type} [Countable Index] {Factors : Index → Base → Type}
    (component : ∀ i b, Factors i b → RelativeWordCycleComponent (X b) (d b))
    {T : List Index → Type} [∀ w, TopologicalSpace (T w)]
    (S : ∀ w, an_ReducedSpace (T w))
    (cover : ∀ w, T w → Σ b : Base, WordProductFibre Factors b w)
    (hπ : ∀ w, an_IsProperHom (S w) (an_manifoldSpace E Base) (fun t ↦ (cover w t).1))
    (hWordSurj : ∀ w, Function.Surjective (cover w))
    (hcomponent : ∀ b (x : X b), Order.coheight x = d b →
      ∃ i a, (component i b a).point.val = x)
    {J : List Index → Type} [∀ w, Finite (J w)] (dim : ∀ w, J w → ℕ)
    {N : ∀ w, J w → Type} [∀ w j, TopologicalSpace (N w j)]
    [∀ w j, T2Space (N w j)] [∀ w j, SecondCountableTopology (N w j)]
    [∀ w j, ChartedSpace (Fin (dim w j) → ℂ) (N w j)]
    [∀ w j, IsManifold 𝓘(ℂ, Fin (dim w j) → ℂ) ω (N w j)]
    (f : ∀ w j, N w j → T w)
    (hf : ∀ w j, an_IsProperHom (an_manifoldSpace (Fin (dim w j) → ℂ) (N w j)) (S w) (f w j))
    (hsurj : ∀ w t, ∃ j, ∃ n : N w j, f w j n = t)
    (hclass : ∀ w j, IsLocallyConstant (fun n : N w j ↦
      frame (cover w (f w j n)).1 (wordClass component cover classOf w (f w j n)))) :
    Nonempty (f1_CycleParametrization E Base (fun b ↦
      frame b '' (AddSubmonoid.closure
        {a | ∃ (x : X b) (hx : Order.coheight x = d b), a = classOf b x hx} : Set (V b)))) :=
  cycleParametrization_nonempty_of_resolvedEffectiveCoverage X d classOf frame S
    (fun w t ↦ (cover w t).1) hπ (relativeWordCycle component cover)
    (relativeWordCycle_effective component cover)
    (fun b c hc ↦ by
      obtain ⟨w, t, e, he⟩ := relativeWordCycle_coverage component cover hWordSurj hcomponent b c hc
      exact ⟨w, t, e, congrArg (cycleClassOnCyclesOfComponents (classOf b)) he⟩)
    dim f hf hsurj hclass

/-- A Hilbert point over the specified complex moduli point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
abbrev HilbertPoint {M : Over (Spec ↧ℂ)} (S : Over M.left) (m : ComplexPoint M) :=
  Over.mk m.left ⟶ S

/-- Restrict the universal ideal along a test map over the same moduli base.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def restrictTestIdeal {M : Over (Spec ↧ℂ)} {A : RelativeAbelianScheme M.left}
    {S U : Over M.left} (I : (pullback A.total.hom S.hom).IdealSheafData)
    (a : U ⟶ S) : (pullback A.total.hom U.hom).IdealSheafData :=
  I.comap (pullback.map A.total.hom U.hom A.total.hom S.hom
    (𝟙 _) a.left (𝟙 _) (by simp) (by simp only [Category.comp_id, Over.w]))

/-- Pull the universal ideal back along the actual Hilbert point over the moduli point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def restrictedIdeal {M : Over (Spec ↧ℂ)} {A : RelativeAbelianScheme M.left}
    {S : Over M.left} (I : (pullback A.total.hom S.hom).IdealSheafData)
    {m : ComplexPoint M} (a : HilbertPoint S m) :
    (b1_complexFiber A m).total.left.IdealSheafData :=
  restrictTestIdeal (A := A) I a

/-- Read the exterior-power marking in the fibre of the local system at the origin.
Source: G34 v1.5, §2.2 and §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def originFrame {L : d1_LocalSystem B} {H : b2_LatticeLocalSystem B}
    (mark₁ : ∀ m, HQ ((F).univ m).X 1 ≃ₗ[ℚ] (b2b_dualLocalSystem H).fiber m)
    (wedgeCompare : ∀ m, (⋀[ℚ]^8 ((b2b_dualLocalSystem H).fiber m)) ≃ₗ[ℚ] L.fiber m)
    {m : B} (path : Path.Homotopic.Quotient m originPoint) :
    V(m) ≃ₗ[ℚ] L.fiber originPoint :=
  (((markedSpreadCupWedge m).trans (exteriorPowerEquiv (mark₁ m) 8)).trans
    (wedgeCompare m)).trans (L.transport path)

/-- The additive cycle class on the actual boundary fibre in its Weil degree.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def fibreCycleClass (P : g32t_Sixfold) [CompactSpace P.X.left] :
    codimensionCycleSubgroup P.X.left (f1_weilDegree P) →+ HQ P.X (2 * f1_weilDegree P) :=
  cycleClassOnCyclesOfComponents (X := P.X.left) (p := f1_weilDegree P)
    (M := HQ P.X (2 * f1_weilDegree P)) (fun x hx ↦ cycleComponentSheafClass P.X x hx)

/-- Exact incidence for the effective classes in the boundary origin frame.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def ExactIncidence {W : Type} [AddCommGroup W] [Module ℚ W]
    (univ : B → g32t_Sixfold) (frame : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] W)
    {Index : Type} {N : Index → Type} (π : ∀ i, N i → B) (cls : ∀ i, N i → W) : Prop :=
  ∀ m v, v ∈ f1_fibreClasses univ frame m ↔
    ∃ i, ∃ n : N i, π i n = m ∧ cls i n = v

private theorem incidence_of_cycleCoverage {W : Type} [AddCommGroup W] [Module ℚ W]
    (univ : B → g32t_Sixfold) [∀ m, CompactSpace (univ m).X.left]
    (frame : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] W)
    {Index : Type} {N : Index → Type} (π : ∀ i, N i → B)
    (cycle : ∀ i (n : N i), codimensionCycleSubgroup (univ (π i n)).X.left (f1_weilDegree (univ (π i n))))
    (hEffective : ∀ i n x, 0 ≤ cycle i n x)
    (hCoverage : ∀ m (c : codimensionCycleSubgroup (univ m).X.left (f1_weilDegree (univ m))),
      (∀ x, 0 ≤ c x) → ∃ i, ∃ n : N i, ∃ e : π i n = m, (e ▸ cycle i n) = c)
    (cls : ∀ i, N i → W)
    (hClass : ∀ i n, cls i n = frame (π i n) (fibreCycleClass (univ (π i n)) (cycle i n))) :
    ExactIncidence univ frame π cls := by
  intro m v
  have hIncidence := relativeCycleIncidence_of_effectiveCoverage
    (V := fun m ↦ HQ (univ m).X (2 * f1_weilDegree (univ m)))
    (fun m ↦ (univ m).X.left) (fun m ↦ f1_weilDegree (univ m))
    (fun m x hx ↦ cycleComponentSheafClass (univ m).X x hx) (fun m ↦ frame m)
    π cycle hEffective hCoverage m v
  constructor
  · intro hv
    obtain ⟨i, n, he, hv'⟩ := hIncidence.mp hv
    exact ⟨i, n, he, (hClass i n).trans hv'⟩
  · rintro ⟨i, n, he, hv⟩
    exact hIncidence.mpr ⟨i, n, he, (hClass i n).symm.trans hv⟩

/-- Compare the degree-wise kernel on an affine test family with the kernel on its residue fibre.
Source: G34 v1.5, §6, Lemma 6.1, restriction to the fibre (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def ResidueKernelComparison (n : ℕ) (T : Over (Spec ↧ℂ))
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) : Prop :=
  ∀ d (y : T.left),
    let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
    let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
    let a := productMap (degreeProjectiveSpace n) fy
    let twist := projectiveDegreeTwist n d
    Nonempty ((Scheme.Modules.pullback a).obj (kernel (hilbertTwistRestriction J twist)) ≅
      kernel (hilbertTwistRestriction (J.comap a) twist))

end Spread

set_option maxHeartbeats 400000 in
/-- Assembly from explicit premises for the boundary analytic spread input of Theorem A.
Source: G34 v1.5, §6, Lemma 6.1 and Theorem 6.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_actual_spread_of_premises
    (L : d1_LocalSystem B)
    (H : b2_LatticeLocalSystem B)
    (periods : ∀ m, H.fiber m ≃+ b2_abelianLattice ((F).univ m).X)
    (mark₁ : ∀ m, HQ ((F).univ m).X 1 ≃ₗ[ℚ] (b2b_dualLocalSystem H).fiber m)
    (hPeriodEval : ∀ m x l,
      (show b2b_dual (H.fiber m) from mark₁ m x) l =
        b63g4_periodEval ((F).univ m).X (periods m l) x)
    (wedgeCompare : ∀ m, (⋀[ℚ]^8 ((b2b_dualLocalSystem H).fiber m)) ≃ₗ[ℚ] L.fiber m)
    (hWedgeTransport : ∀ m (path : Path.Homotopic.Quotient m originPoint),
      (wedgeCompare m).trans (L.transport path) =
        (exteriorPowerEquiv ((b2b_dualLocalSystem H).transport path) 8).trans (wedgeCompare originPoint))
    (originPath : ∀ m, Path.Homotopic.Quotient m originPoint)
    (hflat : ∀ m (path : Path.Homotopic.Quotient m originPoint),
      (weilClassOf (finiteBetti_abelian ((F).univ m).X)
        (spec_bettiDeRhamIso_abelian ((F).univ m).X)
        (hodgeDecomposition_of_abelian ((F).univ m).X)
        (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).W
        ((F).member m).polarized.isWeilType).map
        (Spread.originFrame mark₁ wedgeCompare path).toLinearMap =
      (weilClassOf (finiteBetti_abelian ((F).univ originPoint).X)
        (spec_bettiDeRhamIso_abelian ((F).univ originPoint).X)
        (hodgeDecomposition_of_abelian ((F).univ originPoint).X)
        (torusCohomology_cupProductOf ((F).univ originPoint).X) ((F).univ originPoint).W
        ((F).member originPoint).polarized.isWeilType).map
        (((markedSpreadCupWedge originPoint).trans
          (exteriorPowerEquiv (mark₁ originPoint) 8)).trans (wedgeCompare originPoint)).toLinearMap)
    (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (hA_compat_fibre : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X)
    (hilbert : Polys → Over M.left)
    (universal : ∀ p, (pullback A.total.hom (hilbert p).hom).IdealSheafData)
    (polarizationDim : ℕ)
    (polarization : A.total.left ⟶ (degreeProjectiveSpace polarizationDim).left)
    (hPolarization : A.total.hom ≫ M.hom =
      polarization ≫ (degreeProjectiveSpace polarizationDim).hom)
    (hEmbedding : IsClosedImmersion (pullback.lift A.total.hom polarization hPolarization))
    (hHilbertProjective : ∀ p, IsProjective (hilbert p).hom)
    (hUniversalFlat : ∀ p, IsRelativeHilbertFamily A.total.hom (hilbert p).hom
      (fun d ↦ (Scheme.Modules.pullback polarization).obj
        (projectiveDegreeTwist polarizationDim d)) p.val (universal p))
    (hRepresentsUniquely : ∀ p (U : Over M.left), Function.Injective
      (Spread.restrictTestIdeal (A := A) (universal p) (U := U)))
    (hRepresents : ∀ p (U : Over M.left) (I : (pullback A.total.hom U.hom).IdealSheafData),
      IsRelativeHilbertFamily A.total.hom U.hom
        (fun d ↦ (Scheme.Modules.pullback polarization).obj
          (projectiveDegreeTwist polarizationDim d)) p.val I ↔
        ∃ g : U ⟶ hilbert p, Spread.restrictTestIdeal (A := A) (universal p) g = I)
    (T : Polys → Over (Spec ↧ℂ))
    [∀ p, IsAffine (T p).left]
    (testMap : ∀ p, (T p).left ⟶ (hilbert p).left)
    (hTestOver : ∀ p, (testMap p ≫ (hilbert p).hom) ≫ M.hom = (T p).hom)
    (testIdeal : ∀ p, (Product (degreeProjectiveSpace polarizationDim) (T p)).IdealSheafData)
    (hTestIdeal : ∀ p,
      let ambient := pullback.lift
        (pullback.fst A.total.hom ((testMap p) ≫ (hilbert p).hom) ≫ polarization)
        (pullback.snd A.total.hom ((testMap p) ≫ (hilbert p).hom))
        (by
          have hw := hTestOver p
          simp only [Category.assoc] at hw
          simp only [Category.assoc, ← hPolarization, pullback.condition_assoc, hw])
      testIdeal p = ((universal p).comap
        (pullback.map A.total.hom ((testMap p) ≫ (hilbert p).hom)
          A.total.hom (hilbert p).hom (𝟙 _) (testMap p) (𝟙 _) (by simp) (by simp))).map ambient)
    (hResidueKernel : ∀ p, Spread.ResidueKernelComparison polarizationDim (T p) (testIdeal p))
    (Factors : Polys → B → Type)
    (hilbertPoint : ∀ p m, Factors p m → Spread.HilbertPoint (hilbert p) (q m))
    (hTestPoint : ∀ p m a, ∃ z : Spec ↧ℂ ⟶ (T p).left,
      z ≫ testMap p = (hilbertPoint p m a).left)
    (factorIdeal : ∀ p m, Factors p m → (b1_complexFiber A (q m)).total.left.IdealSheafData)
    (hRestrictedIdeal : ∀ p m a, factorIdeal p m a =
      Spread.restrictedIdeal (A := A) (universal p) (hilbertPoint p m a))
    (hIntegral : ∀ p m a, IsIntegral (factorIdeal p m a).subscheme)
    (hCodim : ∀ p m a (h : IsIntegral (factorIdeal p m a).subscheme), letI := h
      Order.coheight (((factorIdeal p m a).subschemeι ≫ (hA_compat_fibre m).hom.left)
        (genericPoint (factorIdeal p m a).subscheme)) = D(m))
    {Index : Type} [Countable Index] (word : Index → List Polys)
    (dim : Index → ℕ)
    {N : Index → Type} [∀ i, TopologicalSpace (N i)] [∀ i, T2Space (N i)]
    [∀ i, ChartedSpace (Fin (dim i) → ℂ) (N i)]
    [∀ i, IsManifold 𝓘(ℂ, Fin (dim i) → ℂ) ω (N i)]
    (cover : ∀ i, N i → Σ m : B, WordProductFibre Factors m (word i))
    (hProper : ∀ i, IsProperMap (fun n ↦ (cover i n).1))
    (hHolomorphic : ∀ i, ContMDiff 𝓘(ℂ, Fin (dim i) → ℂ) 𝓘(ℂ, Fin (4 ^ 2) → ℂ) ω
      (fun n ↦ (cover i n).1))
    (hCoverage : ∀ m (c : codimensionCycleSubgroup (X(m)) (D(m))), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ n : N i, ∃ e : (cover i n).1 = m,
        (e ▸ Spread.resolvedWordCycle (X := fun b ↦ X(b)) (d := fun b ↦ D(b)) word cover
          (fun p b a ↦ Spread.componentOfIdentifiedIdeal (factorIdeal p b a)
            (Spread.restrictedIdeal (A := A) (universal p) (hilbertPoint p b a))
            (hRestrictedIdeal p b a) ((Over.forget _).mapIso (hA_compat_fibre b))
            (hIntegral p b a) (hCodim p b a)) i n) = c)
    (cls : ∀ i, N i → L.fiber originPoint)
    (hOriginClass : ∀ i n, cls i n = Spread.originFrame mark₁ wedgeCompare (originPath (cover i n).1)
      (Spread.fibreCycleClass ((F).univ (cover i n).1)
        (Spread.resolvedWordCycle (X := fun b ↦ X(b)) (d := fun b ↦ D(b)) word cover
          (fun p b a ↦ Spread.componentOfIdentifiedIdeal (factorIdeal p b a)
            (Spread.restrictedIdeal (A := A) (universal p) (hilbertPoint p b a))
            (hRestrictedIdeal p b a) ((Over.forget _).mapIso (hA_compat_fibre b))
            (hIntegral p b a) (hCodim p b a)) i n)))
    (hLocalConstancy : ∀ i, IsLocallyConstant (cls i)) :
    ∃ C : Set (Set B), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
        {m | wtr_WeilAlg ((F).univ m)} = ⋃₀ C := by
  let frame := fun m ↦ Spread.originFrame mark₁ wedgeCompare (originPath m)
  let π := fun i (n : N i) ↦ (cover i n).1
  let component (p : Polys) (b : B) (a : Factors p b) :
      RelativeWordCycleComponent (X(b)) (D(b)) :=
    Spread.componentOfIdentifiedIdeal (factorIdeal p b a)
      (Spread.restrictedIdeal (A := A) (universal p) (hilbertPoint p b a))
      (hRestrictedIdeal p b a) ((Over.forget _).mapIso (hA_compat_fibre b))
      (hIntegral p b a) (hCodim p b a)
  have hIncidence := Spread.incidence_of_cycleCoverage ((F).univ) frame π
    (Spread.resolvedWordCycle word cover component)
    (Spread.resolvedWordCycle_effective word cover component) hCoverage cls hOriginClass
  let W := (weilClassOf (finiteBetti_abelian ((F).univ originPoint).X)
    (spec_bettiDeRhamIso_abelian ((F).univ originPoint).X)
    (hodgeDecomposition_of_abelian ((F).univ originPoint).X)
    (torusCohomology_cupProductOf ((F).univ originPoint).X) ((F).univ originPoint).W
    ((F).member originPoint).polarized.isWeilType).map
    (((markedSpreadCupWedge originPoint).trans
      (exteriorPowerEquiv (mark₁ originPoint) 8)).trans (wedgeCompare originPoint)).toLinearMap
  exact weilAlgLocusSpreading (E := Fin (4 ^ 2) → ℂ) (V := L.fiber originPoint) ((F).univ) frame W (fun m _ ↦ hflat m (originPath m))
    (fun m ↦ ((F).member m).polarized.isWeilType)
    { «ι» := Index
      dim := dim
      P := N
      π := π
      proper := hProper
      holomorphic := hHolomorphic
      cls := cls
      cls_locallyConstant := hLocalConstancy
      incidence := hIncidence }

end HodgeLean.Foundations.Program.G34Native
