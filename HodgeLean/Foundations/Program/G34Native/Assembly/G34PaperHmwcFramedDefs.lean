module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcMarkedRoute
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cDefs

/-! # HMWC (III) path, units P7a, P7b, P8a, P8b: pointwise fields and the cover identification (definitions)

The pointwise conditions of `PrescribedFramedFibres` (`G34PaperHmwcMarkedRoute.lean`) at one point `m` of the
period domain, for one framed fibre `X` and one fibre identification `e : Over.mk X.f ≅ ((F).univ m).X`:
`FramedZeroAt` (field `zero`), `FramedLevelAt` (field `level`), `FramedCubicAt` (field `cubic`); and the fibre
identification `coverFibreIso` of the marked route cover over the theta cover (the one of unit P6,
`G34PaperHmwcTransport.comparisonLocallyConstant_at_cover`). Each is the text of the consumer, so the fields of
`PrescribedFramedFibres` are these conditions by `rfl`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open BoundaryPeriodTorus G34HModForgetFrameCarrier G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The field `zero` of `PrescribedFramedFibres` at `m`: the identification `e` sends the origin of `X` to the theta
image of `0`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150, checked against source); field `zero` of
`PrescribedFramedFibres`. -/
def FramedZeroAt {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) : Prop :=
  (X.L.one (𝟙 CSpec)).1 ≫ e.hom.left =
    (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift 0)))).left

example {n : ℕ} (D : PrescribedFramedFibres n) (m : B) : FramedZeroAt m (D.obj m) (D.objIso m) :=
  D.zero m

/-- The field `level` of `PrescribedFramedFibres` at `m` and `i`: the identification `e` sends the `i`-th level point
of `X` to the theta image of `n⁻¹` times the period of the `i`-th lattice basis vector.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150, checked against source); field `level` of
`PrescribedFramedFibres`. -/
def FramedLevelAt {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (i : Fin (2 * 8)) : Prop :=
  let v := (n : ℂ)⁻¹ • graphPeriodShift m
    (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i))
  (X.P i).1 ≫ e.hom.left =
    (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift v)))).left

example {n : ℕ} (D : PrescribedFramedFibres n) (m : B) (i : Fin (2 * 8)) :
    FramedLevelAt m (D.obj m) (D.objIso m) i :=
  D.level m i

/-- The field `cubic` of `PrescribedFramedFibres` at `m`: the polarisation of `X`, moved to the universal fibre by
`e`, is the twisting sheaf pulled back along the graph cube chart at `m`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150, checked against source); field `cubic` of
`PrescribedFramedFibres`. -/
def FramedCubicAt {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) : Prop :=
  let c := graphCubeFrameAt m
  let j := (c.chart.2.2 ⟨m, c.center_mem⟩).choose
  Nonempty (((Scheme.Modules.pullback e.inv.left).obj X.pol) ≅
    (Scheme.Modules.pullback (j ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)).obj
      (ProjSpace.twistingSheaf ℂ c.n))

example {n : ℕ} (D : PrescribedFramedFibres n) (m : B) : FramedCubicAt m (D.obj m) (D.objIso m) :=
  D.cubic m

/-- The fibre identification of the marked route cover over the theta cover `Over.mk (ι ≫ πH)`: the pulled-back
classifying fibre isomorphism of the ordinary family at the theta lift `q'`, built from `objIso`. It is the
identification of unit P6 (`comparisonLocallyConstant_at_cover`) and of the field `cover` of `MarkedAnalyticCover`.
Source: G34 v1.5, §6, proof of Thm. thm:transfer (TeX line 371: the fibre of `𝒜` over the image of `z`; checked
against source); `pullbackClassifyingFibreIso`, `classifyingFibreIso`. -/
def coverFibreIso {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) (m : B) :
    (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total ≅ ((F).univ m).X :=
  pullbackClassifyingFibreIso κ (M.family hn)
    (G34PDBridge.paperClassifyingMap M.pt obj
      (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
        (obj m) (hθ m)) m) (q' m)
    (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj
      (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
        (obj m) (hθ m)) q' hq') m)
    (classifyingFibreIso (M.family hn) (M.testIso hn) obj
      (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
        (obj m) (hθ m)) objIso m)

example {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) (m : B) :
    (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso m).hom =
      (b1_complexFiber_baseChangeIso (M.family hn) κ (q' m)).inv ≫
        (eqToIso (congrArg (fun p : ComplexPoint (Over.mk M.πM) ↦ (b1_complexFiber (M.family hn) p).total)
          (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj
            (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
              (obj m) (hθ m)) q' hq') m)).symm).hom ≫
        (classifyingFibreIso (M.family hn) (M.testIso hn) obj
          (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
            (obj m) (hθ m)) objIso m).hom :=
  rfl

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
