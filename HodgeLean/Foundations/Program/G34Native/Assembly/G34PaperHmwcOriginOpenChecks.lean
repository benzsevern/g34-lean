module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcOriginSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acChecks

/-! # HMOD.1 origin block: applications of the statements by name

Named applications of the seven statements of `G34PaperHmwcOriginSteps`, in the form the node-14
assembly (`exists_originMatchedThetaLift`) uses them:

* `hsym_of_paperClassifyingMap_eq`: premise `hsym` of `markedAnalyticCover_of_originMatch` from U2b and main's
  `WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso` (in place of the deleted U2a).
* `exists_framedObjects_at_native_origin`: U3a at `X₀ = D.obj origin`.
* `pointedReMarking_at_native_origin`: U1 at the native origin value, with `hzero₀` from U3b and `hplane` from U4.
* `nativeFibreIso_extension_at_origin`: U4a and U4b together, the extension that main's
  `origin_missing_hodgePlane_has_no_extension` excludes when a plane is missed (the U4 assembly). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginOpenChecks

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier G34PaperHmwcOriginSteps

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Premise `hsym` of `markedAnalyticCover_of_originMatch` (`G34PaperHmwcFramedOpenChecks.lean:132`): U2b gives
`obj m ≅ D.obj m`, and main's `exists_iso_of_polarisedAbelianScheme_iso` moves the Weil structure `D.w m`, with its
field `symmetric`, to `obj m`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, Lemma 6.1 (lem:locus, TeX lines 354–360;
checked against source); `WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso`
(`WeilModuliU6aTransitionProofs.lean:230`), `PolarisedAbelianScheme.Iso.refl_symm_trans` (FLT port at 6e837e75),
U2b `polarisedAbelianSchemeIso_of_paperClassifyingMap_eq`. -/
theorem hsym_of_paperClassifyingMap_eq {n : ℕ} (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ) (m : B) :
    Polarisation.IsSymmetric (obj m).f (obj m).L (obj m).pol :=
  (HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso
    ((PolarisedAbelianScheme.Iso.refl_symm_trans).2.1 _ _
      (polarisedAbelianSchemeIso_of_paperClassifyingMap_eq M ι κ hκ obj hθ q' hq' D.obj D.thetaType hc m))
    (D.w m)).choose.symmetric

/-- U3a at the native origin: framed objects along the lift with `obj origin = D.obj origin`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150; checked against
source); U3a `exists_framedObjects_along_thetaLift`; node 12's clause `h₀` (`Hmod1.lean`). -/
theorem exists_framedObjects_at_native_origin {n : ℕ} {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta g34FrameIndex ↔
        ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (D : MarkedFibres n) (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (h₀ : (q' origin).left ≫ ι = (ptH ℂ (𝟙 _) (D.obj origin)).1) :
    ∃ (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
      (_ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
      (_ : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1),
      obj origin = D.obj origin :=
  exists_framedObjects_along_thetaLift hH ι hιθ q' (D.obj origin) h₀

/-- U1 at the native origin value: `hzero₀` from U3b at `origin` and `hplane` from U4 give pointed identifications
with the native origin value and locally constant comparison.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, Lemma 6.1 (lem:locus, TeX lines 354–360;
checked against source); U1 `pointedReMarking_at_cover_of_hodgeOrigin`, U3b `framedFields_of_markedFibres`, U4
`nativeOrigin_hodgePlanes_along_lift`. -/
theorem pointedReMarking_at_native_origin {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (h₀ : obj origin = D.obj origin)
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h₁ : objIso₁ origin =
      eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
        D.objIso origin) :
    ∃ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      objIso origin = objIso₁ origin ∧
      (∀ m, FramedZeroAt m (obj m) (objIso m)) ∧
      ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso) :=
  pointedReMarking_at_cover_of_hodgeOrigin hn M ι κ hκ obj hθ q' hq' hhol objIso₁
    (by rw [h₁]; exact (framedFields_of_markedFibres D origin (obj origin) h₀).1)
    (fun φ hφ hΦ hP m ↦
      nativeOrigin_hodgePlanes_along_lift hn M ι κ hκ D obj hθ q' hq' hhol hc h₀ objIso₁ h₁ φ hφ hΦ hP m)

/-- U4a and U4b together: the native fibre identifications extend the cover identification at `origin` with locally
constant marked comparison. This is the existential that main's `origin_missing_hodgePlane_has_no_extension`
(`G34PaperModuliU4cCanonicalChecks.lean:60`) excludes when a Hodge plane is missed, which is the U4 assembly. Source:
G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Thm. thm:transfer (TeX line 371; checked against source); U4a
`coverFibreIso_origin_eq_nativeFibreIso`, U4b `nativeFibreIso_comparisonLocallyConstant`. -/
theorem nativeFibreIso_extension_at_origin {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (h₀ : obj origin = D.obj origin)
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h₁ : objIso₁ origin =
      eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
        D.objIso origin) :
    ∃ β : ∀ m, (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total ≅ ((F).univ m).X,
      β origin = coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin ∧
      ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q' β :=
  ⟨fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (q' m) (congrFun hc m)
      (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso m),
    (coverFibreIso_origin_eq_nativeFibreIso hn M ι κ hκ D obj hθ q' hq' hc h₀ objIso₁ h₁).symm,
    nativeFibreIso_comparisonLocallyConstant hn M ι κ D q' hhol hc⟩

/-- Falsifier for U4b and U4: along the lift, the marked comparison of the native fibre
identifications at any `m` is the evaluation, as at `origin`, so it is never the negated evaluation `-(f l)` when
`f l ≠ 0`. That negated value is the comparison of the native identifications composed with `[-1]` away from
`origin`, which therefore is not locally constant.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 and proof of Thm.
thm:transfer (TeX line 371; checked against source); U4b `nativeFibreIso_comparisonLocallyConstant`,
`G34PaperModuliU4acChecks.markedComparison_ne_neg_of_locallyConstant`. -/
theorem nativeFibreIso_comparison_ne_neg {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec} {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (D : MarkedFibres n)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (φ : ∀ m : B,
      ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (hΦ : ∃ Φ : B × ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk ((b1_baseChange (M.family hn) κ.left).total.hom ≫
            (Over.mk (ι ≫ πH)).hom)) //
          Point.map (G34PDBridge.totalProj (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left)) x.2 =
            q' x.1},
      ∀ m y, (Φ (m, y)).1 =
        (m, G34PDBridge.fibreIncl (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) (q' m) (φ m y)))
    (m : B) (f : weil_period_Lattice (Fin 4 ⊕ Fin 4) →+ ℚ) (l : weil_period_Lattice (Fin 4 ⊕ Fin 4))
    (hfl : f l ≠ 0) :
    markedComparison (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (q' m) (congrFun hc m)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso m)) φ m f l ≠ -(f l) :=
  G34PaperModuliU4acChecks.markedComparison_ne_neg_of_locallyConstant _ _ _ _ φ hφ
    (nativeFibreIso_comparisonLocallyConstant hn M ι κ D q' hhol hc φ hφ hΦ) m f l hfl

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps.coverFibreIso_origin_eq_nativeFibreIso
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps.nativeOrigin_hodgePlanes_along_lift
#print axioms nativeFibreIso_comparison_ne_neg

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginOpenChecks

end
