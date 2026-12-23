module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameFibre
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameCarrierTheta
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarization
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyFibre
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
public import HodgeLean.Foundations.Program.G34Native.AlgebraicModuliCarrierDefs

/-! # Route (ii) of rows 47/48: the carrier over the cover with family `c^*𝒜`, `𝒜` the glued family

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 (ℳ with a universal abelian scheme 𝒜), lem:locus l.357 (𝒜 → ℳ
projective) and thm:transfer l.371. The second carrier over the same `Hθ`, with `C.A := b1_baseChange 𝒜 c.left`;
`𝒜` is the glued family `gluedFamily`, and its polarization block comes from `gluedFamily_polarizationBlock`,
base-changed along `c`; the fibre identification is built, not a binder.

- `thetaTypeLocally_stable`, `isUnit_natCast_of_three_le`: the two side conditions of `gluedFamily` at the
  theta-type predicate over `ℂ` (FLT's `thetaTypeLocally_of_isPullback`; `n ≥ 3` is a unit of `ℂ`).
- `gluedBlock`: a polarization block of `gluedFamily`, chosen from the open `gluedFamily_polarizationBlock`.
- `forgetFrameCarrier`: an `AlgebraicModuliCarrier` over `B` of the G34 fibres with
  - base `Over.mk (ι ≫ πH)`, the HM-A2c cover (`forgetFrameCarrier_M`, by `rfl`);
  - family `b1_baseChange (gluedFamily …) c.left` (`forgetFrameCarrier_M`, by `rfl`);
  - polarization block `(gluedBlock hn δ hM).baseChange c` (`forgetFrameCarrier_polarization`, by `rfl`);
  - classifying map `q'` (B3's theta lift) with its holomorphy `hhol`;
  - fibre identification `forgetFrameFibreIso` (pasting iso, (a), the canonical fibre identification
    `gluedFamily_fibreIso`, B3's `objIso`).
No field compares anything with FLT's framed family over `H`, and no field chooses a family.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34HModForgetFrameCarrier

/-- **A polarization block of the glued family**, chosen from the statement
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock` (HM-A2P-pol). The family itself is the
named term `gluedFamily hn (thetaTypeLocally_stable δ) (isUnit_natCast_of_three_le hn) hM`; only the block is chosen.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.357 (checked against source);
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock`. -/
-- choice-def: a choice of block from the statement gluedFamily_polarizationBlock; characterised by forgetFrameCarrier_polarization
def gluedBlock {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    RelativePolarizationBlock (Over.mk πM)
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
        (isUnit_natCast_of_three_le hn) hM) :=
  Classical.choice (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock hn δ
    (thetaTypeLocally_stable δ) (isUnit_natCast_of_three_le hn) hM)

/-- **The carrier over the cover with family `c^*𝒜`, `𝒜` the glued family (route (ii)).** Base `Over.mk (ι ≫ πH)`
(the HM-A2c cover), family `b1_baseChange (gluedFamily hn (thetaTypeLocally_stable δ) (isUnit_natCast_of_three_le hn)
hM) c.left`, the block `gluedBlock hn δ hM` base-changed along `c`, B3's classifying map `q'` with its holomorphy, and
the fibre identification `forgetFrameFibreIso` at the glued family's canonical fibre identification
`gluedFamily_fibreIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150, §6 lem:locus l.357
and Thm. thm:transfer l.371 (checked against source); `AlgebraicModuliCarrier`;
`RelativePolarizationBlock.baseChange`. -/
def forgetFrameCarrier {g N n : ℕ} (hn : 3 ≤ n) {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom]
    [QuasiCompact (Over.mk (ι ≫ πH)).hom] [IsSeparated (Over.mk (ι ≫ πH)).hom]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) :
    AlgebraicModuliCarrier (Fin (4 ^ 2) → ℂ) B (fun m ↦ ((F).univ m).X) where
  M := Over.mk (ι ≫ πH)
  A := b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
    (isUnit_natCast_of_three_le hn) hM) c.left
  polarizationDim := ((gluedBlock hn δ hM).baseChange c).dim
  polarization := ((gluedBlock hn δ hM).baseChange c).pol
  polarizationOverBase := ((gluedBlock hn δ hM).baseChange c).overBase
  projectiveEmbedding := ((gluedBlock hn δ hM).baseChange c).closedImmersion
  q := q'
  holomorphic := hhol
  fibreIso := forgetFrameFibreIso ι
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
      (isUnit_natCast_of_three_le hn) hM)
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn (thetaTypeLocally_stable δ)
      (isUnit_natCast_of_three_le hn) hM)
    c hc obj hQ q' hq' objIso

/-- **Contract (a) of Hodge's route (ii): the carrier's base is the HM-A2c cover**, `Over.mk (ι ≫ πH)`, its family is
the glued family base-changed along `c`, `b1_baseChange (gluedFamily hn (thetaTypeLocally_stable δ)
(isUnit_natCast_of_three_le hn) hM) c.left`, and its classifying map and fibre identification are `q'` and
`forgetFrameFibreIso` at `gluedFamily_fibreIso`.
Source: `forgetFrameCarrier` (by definition). -/
theorem forgetFrameCarrier_M {g N n : ℕ} (hn : 3 ≤ n) {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom]
    [QuasiCompact (Over.mk (ι ≫ πH)).hom] [IsSeparated (Over.mk (ι ≫ πH)).hom]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) :
    (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).M = Over.mk (ι ≫ πH) ∧
      (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).A =
        b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
          (isUnit_natCast_of_three_le hn) hM) c.left ∧
      (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).q = q' ∧
      (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).fibreIso =
        forgetFrameFibreIso ι
          (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
            (isUnit_natCast_of_three_le hn) hM)
          (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn (thetaTypeLocally_stable δ)
            (isUnit_natCast_of_three_le hn) hM)
          c hc obj hQ q' hq' objIso :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The carrier's polarization block is `gluedBlock` base-changed along `c`**.
Source: `forgetFrameCarrier`, `RelativePolarizationBlock.baseChange` (by definition). -/
theorem forgetFrameCarrier_polarization {g N n : ℕ} (hn : 3 ≤ n) {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom]
    [QuasiCompact (Over.mk (ι ≫ πH)).hom] [IsSeparated (Over.mk (ι ≫ πH)).hom]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) :
    (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).polarizationDim = (gluedBlock hn δ hM).dim ∧
      (forgetFrameCarrier hn ι hM c hc obj hQ q' hq' hhol objIso).polarization =
        pullback.fst (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable δ)
          (isUnit_natCast_of_three_le hn) hM).total.hom c.left ≫ (gluedBlock hn δ hM).pol :=
  ⟨rfl, rfl⟩

end G34HModForgetFrameCarrier

end HodgeLean.Foundations.Program.G34Native
