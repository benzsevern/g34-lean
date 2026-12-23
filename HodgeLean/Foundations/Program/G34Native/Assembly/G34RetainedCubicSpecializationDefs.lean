module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (GraphCubeFrameData.n (graphCubeFrameAt b))
local notation "loc(" s ")" => IsScalarTower.toAlgHom ℂ _ (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

/-- The A6 flat ideal on the detecting principal shrink of A3, with A5's actual
evaluated ideals and A3's ambient sections restricted to the same shrink.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
and §6 (thm:transfer), TeX lines 368–371, checked against source. -/
structure RetainedCubicFlatChart {b : wtr_Domain 4} {d k : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    (A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀) (i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k) where
  s : R₀
  centre : q₀ w₀ s ≠ 0
  isOpen : IsOpen {w : W₀ | q₀ w s ≠ 0}
  q' : {w : W₀ // q₀ w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ
  overLocalization : EvaluationsOver (loc(s)) (fun w ↦ q₀ w.val) q'
  overOriginal : EvaluationsOver ((loc(s)).comp a₀) (fun w ↦ q w.val) q'
  detects : ∀ r, (∀ w, q' w r = 0) → r = 0
  J : (Product (X(b)) (coefficientSpec (Localization.Away s))).IdealSheafData
  tautological : J = grassmannianLocusDegreeIdeal (coefficientSpecMap (loc(s)) ≫ i)
  flat : Flat (J.subschemeι ≫ pullback.snd (X(b)).hom (coefficientSpec (Localization.Away s)).hom)
  projective : IsProjective (J.subschemeι ≫ pullback.snd (X(b)).hom (coefficientSpec (Localization.Away s)).hom)
  comap : ∀ w, J.comap (productMap (X(b)) (coefficientSpecMap (q' w))) = retainedCubicIdeal (b := b) w.val.val
  η : Fin 17 → (Spec ↧(Localization.Away s) ⟶ Product (X(b)) (coefficientSpec (Localization.Away s)))
  η_section : ∀ j, η j ≫ pullback.snd (X(b)).hom (coefficientSpec (Localization.Away s)).hom = 𝟙 _
  η_restricted : ∀ j, η j ≫ productMap (X(b)) (coefficientSpecMap (loc(s))) = spec(loc(s)) ≫ A₃.η j

#print axioms RetainedCubicFlatChart

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
