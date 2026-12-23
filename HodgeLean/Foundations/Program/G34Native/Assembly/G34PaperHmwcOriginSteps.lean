module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcOriginStepsProofs

/-! # HMOD.1 origin block: the one-step statements of the split of `exists_originMatchedThetaLift`

The blueprint node `exists_originMatchedThetaLift` (`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`) supplies the
premises of `FramedOpenChecks.markedAnalyticCover_of_originMatch` (`G34PaperHmwcFramedOpenChecks.lean:116`),
which `exists_markedAnalyticCover_aux` (HMOD.1) applies.* U1 `pointedReMarking_at_cover_of_hodgeOrigin`: P6
with the origin identification prescribed (pointed and Hodge-plane compatible), keeping
`objIso origin = objIso₁ origin` and pointedness at every `m`.
* U2 `polarisedAbelianSchemeIso_of_paperClassifyingMap_eq`: the polarised isomorphism `obj m ≅ D.obj m`;
  symmetry of the polarisations along the lift is then main's
  `WeilModuliU6aTransitionProofs.exists_iso_of_polarisedAbelianScheme_iso` applied to `(D.w m)`
  (`G34PaperHmwcOriginOpenChecks.hsym_of_paperClassifyingMap_eq`).
* U3 `exists_framedObjects_along_thetaLift` and `framedFields_of_markedFibres`: framed objects along the lift
  equal to `D.obj origin` at `origin`, and the native fields there (`hzero` at `origin`, `hlevel0`, `hcubic0`).
* U4 `nativeOrigin_hodgePlanes_along_lift`: the native origin identification is Hodge-plane compatible along
  the lift (the hypothesis of U1 at the native origin). It is the assembly of U4a
  `coverFibreIso_origin_eq_nativeFibreIso` (the cover identification at `origin` is the native one), U4b
  `nativeFibreIso_comparisonLocallyConstant` (the native identifications have locally constant marked
  comparison along the lift) and main's `origin_missing_hodgePlane_has_no_extension` with
  `transportedLatticeHodgeIso_iff`.

Claimed: U1 (body from U4c-2 and U4c-1) and six more statements, with bodies in
`G34PaperHmwcOriginStepsProofs`. Not claimed: the holomorphic
pointed lift itself (blueprint node 12) or the smooth theta cover (node 10). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Unit U1 (P6 at a prescribed origin): along a holomorphic theta lift `q'` of theta-adapted framed fibres
`obj`, an origin identification `objIso₁ origin` that is pointed (`FramedZeroAt`) and whose cover identification
carries the relative Hodge planes to the fixed ones for every normalized trivializing transport extends to
identifications `objIso` that agree with it at `origin`, are pointed at every `m`, and have locally constant marked
comparison. Main's P6 (`comparisonLocallyConstant_at_cover`) is the case where the origin value is chosen by
`reMarking_compatibleOrigin_of_hodgePlanes`; this form keeps U4c-2's clauses `objIso origin = objIso0` and
pointedness. Consumer: `exists_originMatchedThetaLift` (`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`), premises
`hzero` and `hlc` of `markedAnalyticCover_of_originMatch` (`G34PaperHmwcFramedOpenChecks.lean:137-138`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, Lemma 6.1 (lem:locus, TeX lines
354–360; checked against source), as main cites it for U4c-1 and U4c-2 (`reMarking_atTransport_target`,
`comparisonLocallyConstant_of_transport_target`), and the re-marking in the proof of Thm. thm:transfer (TeX line
369: "transport μ over D"; checked against source). -/
theorem pointedReMarking_at_cover_of_hodgeOrigin {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero₀ : FramedZeroAt origin (obj origin) (objIso₁ origin))
    (hplane : ∀ (φ : ∀ m : B,
        ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
          ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total),
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk ((b1_baseChange (M.family hn) κ.left).total.hom ≫
              (Over.mk (ι ≫ πH)).hom)) //
            Point.map (G34PDBridge.totalProj (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left)) x.2 =
              q' x.1},
        ∀ m y, (Φ (m, y)).1 =
          (m, G34PDBridge.fibreIncl (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) (q' m) (φ m y))) →
      ∀ (hP : ∀ m : B, IsProjective (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total.hom)
        (m : B),
        G34PaperModuliU4cLocus.fixedHodgePlane m =
          G34PaperModuliU4cLocus.relativeHodgePlane (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
            (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ m (hP m)) :
    ∃ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      objIso origin = objIso₁ origin ∧
      (∀ m, FramedZeroAt m (obj m) (objIso m)) ∧
      ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso) :=
  pointedReMarking_at_cover_of_hodgeOrigin_aux hn M ι κ hκ obj hθ q' hq' hhol objIso₁ hzero₀ hplane


/-- Unit U2, step b: if the paper classifying map of `obj₀` factors through the theta lift `q'` of `obj` and
the forget-frame map `κ`, then at every `m` the polarised abelian schemes of `obj m` and `obj₀ m` are isomorphic
(`pt_injective` of the ordinary fine moduli). Consumer: `exists_originMatchedThetaLift`
(`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`), premise `hsym` of `markedAnalyticCover_of_originMatch`
(`G34PaperHmwcFramedOpenChecks.lean:132`), with `obj₀ = D.obj` and the third clause of
`exists_pointedHolomorphicThetaLift`, through main's `exists_iso_of_polarisedAbelianScheme_iso`.
Paper step served: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, Lemma 6.1 (lem:locus, TeX lines
354–360): the fibres along the lift are the polarised fibres of the paper's family. This statement is Lean
bookkeeping with no new mathematics.
Source: Lean bookkeeping over the FLT definitions `PolarisedAbelianScheme.Satisfying.IsFineModuli` (`pt_injective`;
`Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType.lean`) and `PolarisedAbelianScheme.Iso`, FLT port of
anthropics/fermats-last-theorem at 6e837e75; `G34PDBridge.paperClassifyingMap`. -/
theorem polarisedAbelianSchemeIso_of_paperClassifyingMap_eq {n : ℕ} (M : OrdinaryModel n)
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
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (obj₀ : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hQ₀ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (obj₀ m).toPolarisedAbelianScheme)
    (hc : G34PDBridge.paperClassifyingMap M.pt obj₀ hQ₀ = fun m ↦ q' m ≫ κ) (m : B) :
    PolarisedAbelianScheme.Iso (obj m).toPolarisedAbelianScheme (obj₀ m).toPolarisedAbelianScheme :=
  polarisedAbelianSchemeIso_of_paperClassifyingMap_eq_aux M ι κ hκ obj hθ q' hq' obj₀ hQ₀ hc m


/-- Unit U3, step a: over a theta lift `q'` whose value at `origin` classifies a given framed object `X₀`,
there are theta-adapted framed objects `obj` classified by `q'` at every `m` with `obj origin = X₀`
(`pt_surjective` of the framed fine moduli away from `origin`, `hιθ` for theta adaptation). Consumer:
`exists_originMatchedThetaLift` (`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`), binders `obj`, `hθ`, `hq'` of
`markedAnalyticCover_of_originMatch` (`G34PaperHmwcFramedOpenChecks.lean:130-134`), with `X₀ = D.obj origin`.
Paper step served: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150):
the origin data of the universal family over `Γ(ℓ)\𝓗`, read at the theta lift. This statement is Lean
bookkeeping with no new mathematics.
Source: Lean bookkeeping over the FLT definition `FramedPolarisedAbelianScheme.IsFineModuli` (`pt_surjective`;
`Def_AlgebraicGeometry_FramedPolarisedAbelianScheme.lean`), FLT port of anthropics/fermats-last-theorem at
6e837e75. -/
theorem exists_framedObjects_along_thetaLift {n : ℕ}
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta g34FrameIndex ↔
        ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (X₀ : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (h₀ : (q' origin).left ≫ ι = (ptH ℂ (𝟙 _) X₀).1) :
    ∃ (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
      (_ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
      (_ : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1),
      obj origin = X₀ :=
  exists_framedObjects_along_thetaLift_aux hH ι hιθ q' X₀ h₀


/-- Unit U3, step b: the native marked fibres satisfy the pointwise framed fields at every `m`, read on any
framed object equal to `D.obj m` through the identification `eqToIso ≪≫ D.objIso m`. Consumer:
`exists_originMatchedThetaLift` (`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`), premises `hlevel0`, `hcubic0`
and the origin value of `hzero` of `markedAnalyticCover_of_originMatch`
(`G34PaperHmwcFramedOpenChecks.lean:137`, `:140-141`) and premise `hzero₀` of
`pointedReMarking_at_cover_of_hodgeOrigin`, at `m = origin`.
Paper step served: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150):
the origin data (zero, level points, polarisation) of the marked fibre. This statement is Lean bookkeeping with no
new mathematics.
Source: Lean bookkeeping over the fields `zero`, `level`, `cubic` of `MarkedFibres`
(`G34PaperHmwcDefs.lean:82`) and the definitions `FramedZeroAt`, `FramedLevelAt`, `FramedCubicAt`
(`G34PaperHmwcFramedDefs.lean:30-67`). -/
theorem framedFields_of_markedFibres {n : ℕ} (D : MarkedFibres n) (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (h : X = D.obj m) :
    FramedZeroAt m X (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫
      D.objIso m) ∧
    (∀ i, FramedLevelAt m X
      (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫ D.objIso m) i) ∧
    FramedCubicAt m X
      (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫ D.objIso m) :=
  framedFields_of_markedFibres_aux D m X h


/-- Unit U4, piece a: the cover identification at `origin` built from an `objIso₁` whose origin value is the
native one (`h₁`) is the native fibre identification at `origin`: the pulled-back fibre of the ordinary family at
`q' origin`, read by the canonical identification `M.testIso` of the fibre over the classifying point of
`D.obj origin` and by `D.objIso origin`. Consumer: `nativeOrigin_hodgePlanes_along_lift` (U4), as the clause
`β origin = baseIso` of main's `origin_missing_hodgePlane_has_no_extension`
(`G34PaperModuliU4cCanonicalChecks.lean:60`). Lean bookkeeping with no new mathematics (transport along `h₀`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Thm. thm:transfer (TeX line
371: the fibre of `𝒜` over the image of `z`; checked against source); `coverFibreIso`,
`pullbackClassifyingFibreIso`, `classifyingFibreIso`. -/
theorem coverFibreIso_origin_eq_nativeFibreIso {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (h₀ : obj origin = D.obj origin)
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h₁ : objIso₁ origin =
      eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
        D.objIso origin) :
    coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin =
      pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType origin) (q' origin) (congrFun hc origin)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso origin) :=
  coverFibreIso_origin_eq_nativeFibreIso_aux hn M ι κ hκ D obj hθ q' hq' hc h₀ objIso₁ h₁


/-- Unit U4, piece b: along a holomorphic theta lift `q'` of the paper classifying map of the native marked fibres
`D`, the native fibre identifications (the pulled-back fibre of the ordinary family at `q' m`, read by the
canonical identification `M.testIso` over the classifying point of `D.obj m` and by `D.objIso m`) have locally
constant marked comparison, for every normalized trivializing transport. Body route:
main's `PeriodMarkingRigidityChecks.ordinaryClassifyingMap_markedTransport_check` gives `G34FibreIsoMarked` on the
ordinary base for `D.ordinaryIso`, the inner identification of these; a private step below the body pulls that
marking back along `κ` (`fibreProductHomeomorph` moves a cover trivialization to the ordinary base). Main's check
needs `[Smooth M.πM]`, which comes from `thetaTypeFineModuli_smooth_aux_of_targets` and its four S1 targets.
Consumer: `nativeOrigin_hodgePlanes_along_lift` (U4), as the clause `IsLocallyConstant (markedComparison …)` of
main's `origin_missing_hodgePlane_has_no_extension` (`G34PaperModuliU4cCanonicalChecks.lean:60`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150: the
universal abelian scheme over `Γ(ℓ)\𝓗`) and §6, proof of Thm. thm:transfer (TeX line 371: `H_1(A_z, ℤ) = Λ` with
complex structure `z`, a constant lattice marking of the fibres); checked against source. -/
theorem nativeFibreIso_comparisonLocallyConstant {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec} {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (D : MarkedFibres n)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ) :
    ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (q' m) (congrFun hc m)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso m)) :=
  nativeFibreIso_comparisonLocallyConstant_aux hn M ι κ D q' hhol hc


/-- Unit U4: along a holomorphic theta lift `q'` of the paper classifying map of the native marked fibres `D`,
with `obj origin = D.obj origin`, the cover identification at `origin` built from the native origin
identification `D.objIso origin` carries the relative Hodge plane at every `m` (read through any normalized
trivializing transport) to the fixed Hodge plane at `m`. This is the Hodge-plane hypothesis of
`pointedReMarking_at_cover_of_hodgeOrigin` at the native origin. Main's P6 chooses another origin
identification that can differ from the native one by a Hodge automorphism of the origin fibre, so the level
points and the cubic line at `origin` need this one. Consumer:
`exists_originMatchedThetaLift` (`Skeleton/G34BP_theoremA_top/Hmod1.lean:197`), through `hplane` of
`pointedReMarking_at_cover_of_hodgeOrigin`. Split: U4 is the assembly of U4a
`coverFibreIso_origin_eq_nativeFibreIso`, U4b `nativeFibreIso_comparisonLocallyConstant` and main's
`origin_missing_hodgePlane_has_no_extension` with `transportedLatticeHodgeIso_iff`: if the plane equality failed at
`m`, the native identifications would be an extension of the origin value with locally constant comparison that
main excludes.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150: the universal
abelian scheme over `Γ(ℓ)\𝓗`) and §6, proof of Thm. thm:transfer (TeX line 371: `H_1(A_z, ℤ) = Λ` with complex
structure `z`); checked against source. The paper states the marking of the fibres over the ball, not this
step along a theta lift. -/
theorem nativeOrigin_hodgePlanes_along_lift {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
        D.objIso origin)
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
    (hP : ∀ m : B, IsProjective (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total.hom)
    (m : B) :
    G34PaperModuliU4cLocus.fixedHodgePlane m =
      G34PaperModuliU4cLocus.relativeHodgePlane (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ m (hP m) :=
  nativeOrigin_hodgePlanes_along_lift_aux hn M ι κ hκ D obj hθ q' hq' hhol hc h₀ objIso₁ h₁ φ hφ hΦ hP m

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps

end
