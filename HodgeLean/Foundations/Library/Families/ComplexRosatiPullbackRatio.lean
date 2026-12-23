module

public import HodgeLean.Foundations.Library.Families.RingedPullbackFrame
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover
public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameSection
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames

/-! # Pullback of factors through algebraic frames (R2(a))

* `exists_algFrame`: an invertible module has an algebraic frame near every point;
* `anFrame`, `pbFrame`: the analytic frame of `analytify M` pulled back from an algebraic frame, and
  the algebraic frame of `φ^* M` pulled back along `φ`;
* `frameCoeff_anFrame_anUnit`, `localSheafFrameCoordinate_pbFrame_pbUnit`: coordinates of
  pulled-back sections (`RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame`);
* `ratio_eq`: the ratio of the coordinates of the two analytic frames coming from one algebraic
  frame, read at `ρ z + c` and at `z`, does not depend on the algebraic frame (the transitions of the
  frames of `φ^* M` are the pulled-back transitions, `Point.evaluate_map`);
* `exists_pullback_ratio`: R2(a), the glued ratio.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- An algebraic frame of `M` on the open `W`, on the over site.
Source: definition of `SheafOfModules.over`. -/
abbrev AlgFrame (M : X.left.Modules) (W : X.left.Opens) : Type :=
  M.over W ≅ SheafOfModules.unit (X.left.ringCatSheaf.over W)

/-- The analytic open over an algebraic open.
Source: definition of `analyticToZariski`. -/
abbrev anOpen (W : X.left.Opens) : Opens (ComplexPoint X) :=
  (Opens.map (analyticToZariski X)).obj W

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- An invertible module has an algebraic frame near every point.
Source: `ComplexRosatiCocycleFrames.lineOfInvertible`, `LineBundles.frameOver`. -/
theorem exists_algFrame {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) (x : X.left) :
    ∃ W : X.left.Opens, x ∈ W ∧ Nonempty (AlgFrame M W) := by
  obtain ⟨W, hx, ⟨e⟩⟩ := (lineOfInvertible hM).trivial x
  exact ⟨W, hx, ⟨HodgeLean.Foundations.Curves.Picard.LineBundles.frameOver e⟩⟩

/-- The analytic frame pulled back from an algebraic frame.
Source: main's `AnalyticPullback.pullbackFrame` along the analytification. -/
abbrev anFrame {M : X.left.Modules} {W : X.left.Opens} (E : AlgFrame M W) :
    ((analytifyModules X).obj M).over (anOpen W) ≅
      SheafOfModules.unit ((analyticRing X).over (anOpen W)) :=
  pullbackFrame (analyticToZariski X) (analytificationRingMap X) W E

/-- The algebraic frame of `φ^* M` pulled back along `φ`.
Source: main's `AnalyticPullback.pullbackFrame` along `φ.left`. -/
abbrev pbFrame (φ : X ⟶ X) {M : X.left.Modules} {W : X.left.Opens} (E : AlgFrame M W) :
    AlgFrame ((Scheme.Modules.pullback φ.left).obj M) (φ.left ⁻¹ᵁ W) :=
  pullbackFrame φ.left.base φ.left.toRingCatSheafHom W E

/-- The analytification ring map, typed as a map into a continuous pushforward.
Source: definition of `analytificationRingMap`. -/
abbrev anRingMap : X.left.ringCatSheaf ⟶
    ((Opens.map (analyticToZariski X)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology (TopCat.of X.left))
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))).obj (analyticRing X) :=
  analytificationRingMap X

/-- The analytification of an algebraic section (adjunction unit).
Source: Mathlib `SheafOfModules.pullbackPushforwardAdjunction`. -/
abbrev anUnit (P : X.left.Modules) (V : X.left.Opens) (m : P.val.obj (op V)) :
    ((analytifyModules X).obj P).val.obj (op (anOpen V)) :=
  letI : (SheafOfModules.pushforward.{0} (F := Opens.map (analyticToZariski X))
      (anRingMap (X := X))).IsRightAdjoint :=
    RingedPullbackFrameProofs.pushforwardIsRightAdjoint (analyticToZariski X) (anRingMap (X := X))
  ((SheafOfModules.pullbackPushforwardAdjunction.{0} (anRingMap (X := X))).unit.app P).val.app
    (op V) m

/-- The pullback along `φ` of an algebraic section (adjunction unit).
Source: Mathlib `SheafOfModules.pullbackPushforwardAdjunction`. -/
abbrev pbUnit (φ : X ⟶ X) (M : X.left.Modules) (V : X.left.Opens) (m : M.val.obj (op V)) :
    ((Scheme.Modules.pullback φ.left).obj M).val.obj (op (φ.left ⁻¹ᵁ V)) :=
  ((SheafOfModules.pullbackPushforwardAdjunction.{0} φ.left.toRingCatSheafHom).unit.app M).val.app
    (op V) m

/-- The analytic frame coefficient of an analytified section is the analytification of its
algebraic coordinate.
Source: `RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame`. -/
theorem frameCoeff_anFrame_anUnit {P : X.left.Modules} {W : X.left.Opens} (E : AlgFrame P W)
    (V : X.left.Opens) (hV : V ≤ W) (m : P.val.obj (op V)) :
    frameCoeff (anFrame E) (anOpen V) ((Opens.map (analyticToZariski X)).monotone hV)
        (anUnit P V m) =
      (analytificationRingMap X).hom.app (op V) (localSheafFrameCoordinate E V hV m) :=
  RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame (analyticToZariski X)
    (anRingMap (X := X)) E V hV m

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- The coordinate of a pulled-back section in a pulled-back frame is the pullback of its
coordinate.
Source: `RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame`. -/
theorem localSheafFrameCoordinate_pbFrame_pbUnit (φ : X ⟶ X) {M : X.left.Modules}
    {W : X.left.Opens} (E : AlgFrame M W) (V : X.left.Opens) (hV : V ≤ W) (m : M.val.obj (op V)) :
    localSheafFrameCoordinate (pbFrame φ E) (φ.left ⁻¹ᵁ V)
        ((Opens.map φ.left.base).monotone hV) (pbUnit φ M V m) =
      φ.left.toRingCatSheafHom.hom.app (op V) (localSheafFrameCoordinate E V hV m) :=
  RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame φ.left.base φ.left.toRingCatSheafHom
    E V hV m

/-- An algebraic section with coordinate `1` analytifies to a section with coefficient `1`.
Source: `frameCoeff_anFrame_anUnit`. -/
theorem frameCoeff_anFrame_anUnit_of_eq_one {P : X.left.Modules} {W : X.left.Opens}
    (E : AlgFrame P W) (V : X.left.Opens) (hV : V ≤ W) (m : P.val.obj (op V))
    (hm : localSheafFrameCoordinate E V hV m = (1 : X.left.ringCatSheaf.obj.obj (op V))) :
    frameCoeff (anFrame E) (anOpen V) ((Opens.map (analyticToZariski X)).monotone hV)
      (anUnit P V m) = 1 := by
  rw [frameCoeff_anFrame_anUnit E V hV m, hm]
  exact ((analytificationRingMap X).hom.app (op V)).hom.map_one

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- An algebraic section with coordinate `1` pulls back to a section with coordinate `1`.
Source: `localSheafFrameCoordinate_pbFrame_pbUnit`. -/
theorem localSheafFrameCoordinate_pbFrame_pbUnit_of_eq_one (φ : X ⟶ X) {M : X.left.Modules}
    {W : X.left.Opens} (E : AlgFrame M W) (V : X.left.Opens) (hV : V ≤ W) (m : M.val.obj (op V))
    (hm : localSheafFrameCoordinate E V hV m = (1 : X.left.ringCatSheaf.obj.obj (op V))) :
    localSheafFrameCoordinate (pbFrame φ E) (φ.left ⁻¹ᵁ V)
        ((Opens.map φ.left.base).monotone hV) (pbUnit φ M V m) =
      (1 : X.left.ringCatSheaf.obj.obj (op (φ.left ⁻¹ᵁ V))) := by
  rw [localSheafFrameCoordinate_pbFrame_pbUnit φ E V hV m, hm]
  exact (φ.left.toRingCatSheafHom.hom.app (op V)).hom.map_one

/-- **Change of frame on the coordinates.** If a section `σ` on `V ≤ U₁ ⊓ U₂` has coefficient `1`
in the frame `fr₂`, the coordinates of the frame section of `fr₂` are the coefficient of `σ` in
`fr₁`, read through the cover, times those of the frame section of `fr₁`.
Source: `ComplexRosatiCocycleFrames.sections_eq_mul_frame`, `frameSection_restrict`. -/
theorem sections_frameSection_eq_mul {P : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c : HasCocycleCoordinates X P u e) {U₁ U₂ V : Opens (ComplexPoint X)}
    (fr₁ : ((analytifyModules X).obj P).over U₁ ≅ SheafOfModules.unit ((analyticRing X).over U₁))
    (fr₂ : ((analytifyModules X).obj P).over U₂ ≅ SheafOfModules.unit ((analyticRing X).over U₂))
    (h₁ : V ≤ U₁) (h₂ : V ≤ U₂) (σ : ((analytifyModules X).obj P).val.obj (op V))
    (hσ : frameCoeff fr₂ V h₂ σ = 1) (z : u.domain 0 V) :
    (c.sections U₂ (frameSection fr₂ U₂ le_rfl)).val ⟨z.val, h₂ z.2⟩ =
      ComplexRosatiCocycleUnit.unitValue u (frameCoeff fr₁ V h₁ σ) z *
        (c.sections U₁ (frameSection fr₁ U₁ le_rfl)).val ⟨z.val, h₁ z.2⟩ := by
  have hs : σ = ((analytifyModules X).obj P).val.map (homOfLE h₂).op
      (frameSection fr₂ U₂ le_rfl) := by
    rw [frameSection_restrict fr₂ le_rfl h₂]
    apply frameCoeff_injective fr₂ V (h₂.trans le_rfl)
    rw [frameCoeff_frameSection]
    exact hσ
  rw [← c.restrict h₂ _ z, ← hs]
  exact sections_eq_mul_frame c fr₁ h₁ σ z

section Ratio

variable (u : MarkedUniformization X) (φ : X ⟶ X)
  (ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
  (c : b5_V (Fin u.rank → ℤ) u.filtration)

/-- The cover point `z` lies over `φ⁻¹ W` exactly when `ρ z + c` lies over `W`.
Source: `Point.underlying_map`. -/
theorem mem_domain_preimage (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (ρ z + c))
    (W : X.left.Opens) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W)) ↔ ρ z + c ∈ u.domain 0 (anOpen W) := by
  change (u.cover (z + 0)).underlying ∈ φ.left ⁻¹ᵁ W ↔ (u.cover (ρ z + c + 0)).underlying ∈ W
  rw [add_zero, add_zero, ← hφ z]
  rfl

variable {u φ ρ c}

/-- The value of an analytified regular function on the cover is its value at the cover point.
Source: definitions of `analytificationRingMap` and `regularToHolomorphic`. -/
theorem unitValue_analytify (V : X.left.Opens) (γ : Γ(X.left, V))
    (w : u.domain 0 (anOpen V)) :
    ComplexRosatiCocycleUnit.unitValue u ((analytificationRingMap X).hom.app (op V) γ) w =
      Point.evaluate V γ (u.cover (w.val + 0)) := rfl

/-- The value of the analytified pullback of a regular function on the cover is the value of the
function at the image point.
Source: definitions of `analytificationRingMap`, `Scheme.Hom.toRingCatSheafHom`;
`Point.evaluate_map`. -/
theorem unitValue_analytify_pullback (V : X.left.Opens) (γ : Γ(X.left, V))
    (z : u.domain 0 (anOpen (φ.left ⁻¹ᵁ V))) :
    ComplexRosatiCocycleUnit.unitValue u ((analytificationRingMap X).hom.app (op (φ.left ⁻¹ᵁ V))
        (φ.left.toRingCatSheafHom.hom.app (op V) γ)) z =
      Point.evaluate V γ (Point.map φ (u.cover (z.val + 0))) :=
  (Point.evaluate_map φ V γ (u.cover (z.val + 0))).symm

end Ratio

section Main

variable {u : MarkedUniformization X} {φ : X ⟶ X}
  {ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration}
  {c : b5_V (Fin u.rank → ℤ) u.filtration} {M : X.left.Modules}
  {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}

/-- The coordinate at `w` of the analytic frame of `M` coming from the algebraic frame `E`.
Source: definition of `HasCocycleCoordinates`. -/
abbrev aval (h : HasCocycleCoordinates X M u e) {W : X.left.Opens} (E : AlgFrame M W)
    (w : b5_V (Fin u.rank → ℤ) u.filtration) (hw : w ∈ u.domain 0 (anOpen W)) : ℂ :=
  (h.sections (anOpen W) (frameSection (anFrame E) (anOpen W) le_rfl)).val ⟨w, hw⟩

/-- The coordinate at `z` of the analytic frame of `φ^* M` coming from the pulled-back frame of `E`.
Source: definition of `HasCocycleCoordinates`. -/
abbrev bval (φ : X ⟶ X)
    (h' : HasCocycleCoordinates X ((Scheme.Modules.pullback φ.left).obj M) u e')
    {W : X.left.Opens} (E : AlgFrame M W) (z : b5_V (Fin u.rank → ℤ) u.filtration)
    (hz : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W))) : ℂ :=
  (h'.sections (anOpen (φ.left ⁻¹ᵁ W))
    (frameSection (anFrame (pbFrame φ E)) (anOpen (φ.left ⁻¹ᵁ W)) le_rfl)).val ⟨z, hz⟩

/-- The algebraic transition of two frames: the coordinate in `E₁` of the frame section of `E₂`
on `W₁ ⊓ W₂`.
Source: definitions of `localSheafFrameCoordinate`, `localFrameSection`. -/
abbrev algTransition {W₁ W₂ : X.left.Opens} (E₁ : AlgFrame M W₁) (E₂ : AlgFrame M W₂) :
    X.left.ringCatSheaf.obj.obj (op (W₁ ⊓ W₂)) :=
  localSheafFrameCoordinate E₁ (W₁ ⊓ W₂) inf_le_left
    (M.val.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op (localFrameSection E₂))

/-- **Transition on `M`.** The coordinates of the analytic frames of two algebraic frames differ by
the algebraic transition, evaluated at the cover point.
Source: `sections_frameSection_eq_mul`, `frameCoeff_anFrame_anUnit`, `unitValue_analytify`. -/
theorem aval_eq_mul (h : HasCocycleCoordinates X M u e) {W₁ W₂ : X.left.Opens}
    (E₁ : AlgFrame M W₁) (E₂ : AlgFrame M W₂) (w : b5_V (Fin u.rank → ℤ) u.filtration)
    (hw₁ : w ∈ u.domain 0 (anOpen W₁)) (hw₂ : w ∈ u.domain 0 (anOpen W₂)) :
    aval h E₂ w hw₂ =
      Point.evaluate (W₁ ⊓ W₂) (algTransition E₁ E₂) (u.cover (w + 0)) * aval h E₁ w hw₁ := by
  have hwV : w ∈ u.domain 0 (anOpen (W₁ ⊓ W₂)) := ⟨hw₁, hw₂⟩
  have key := sections_frameSection_eq_mul h (anFrame E₁) (anFrame E₂)
    ((Opens.map (analyticToZariski X)).monotone (inf_le_left : W₁ ⊓ W₂ ≤ W₁))
    ((Opens.map (analyticToZariski X)).monotone (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
    (anUnit M (W₁ ⊓ W₂)
      (M.val.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op (localFrameSection E₂)))
    (frameCoeff_anFrame_anUnit_of_eq_one E₂ (W₁ ⊓ W₂) inf_le_right _
      (localFrameSection_restrict E₂ (W₁ ⊓ W₂) inf_le_right)) ⟨w, hwV⟩
  refine key.trans (congrArg (· * _) ?_)
  exact (congrArg (fun g ↦ ComplexRosatiCocycleUnit.unitValue u g ⟨w, hwV⟩)
    (frameCoeff_anFrame_anUnit E₁ (W₁ ⊓ W₂) inf_le_left
      (M.val.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op
        (localFrameSection E₂)))).trans (unitValue_analytify _ _ _)

/-- **Transition on `φ^* M`.** The coordinates of the analytic frames of the pulled-back frames
differ by the algebraic transition, evaluated at the image of the cover point under `φ`.
Source: `sections_frameSection_eq_mul`, `frameCoeff_anFrame_anUnit`,
`localSheafFrameCoordinate_pbFrame_pbUnit`, `unitValue_analytify_pullback`. -/
theorem bval_eq_mul (h' : HasCocycleCoordinates X ((Scheme.Modules.pullback φ.left).obj M) u e')
    {W₁ W₂ : X.left.Opens} (E₁ : AlgFrame M W₁) (E₂ : AlgFrame M W₂)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz₁ : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W₁)))
    (hz₂ : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W₂))) :
    bval φ h' E₂ z hz₂ = Point.evaluate (W₁ ⊓ W₂) (algTransition E₁ E₂)
      (Point.map φ (u.cover (z + 0))) * bval φ h' E₁ z hz₁ := by
  have hzV : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ (W₁ ⊓ W₂))) := ⟨hz₁, hz₂⟩
  have h₁ : φ.left ⁻¹ᵁ (W₁ ⊓ W₂) ≤ φ.left ⁻¹ᵁ W₁ :=
    (Opens.map φ.left.base).monotone (inf_le_left : W₁ ⊓ W₂ ≤ W₁)
  have h₂ : φ.left ⁻¹ᵁ (W₁ ⊓ W₂) ≤ φ.left ⁻¹ᵁ W₂ :=
    (Opens.map φ.left.base).monotone (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  let m : M.val.obj (op (W₁ ⊓ W₂)) :=
    M.val.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op (localFrameSection E₂)
  have key := sections_frameSection_eq_mul h' (anFrame (pbFrame φ E₁)) (anFrame (pbFrame φ E₂))
    ((Opens.map (analyticToZariski X)).monotone h₁) ((Opens.map (analyticToZariski X)).monotone h₂)
    (anUnit _ (φ.left ⁻¹ᵁ (W₁ ⊓ W₂)) (pbUnit φ M (W₁ ⊓ W₂) m))
    (frameCoeff_anFrame_anUnit_of_eq_one (pbFrame φ E₂) (φ.left ⁻¹ᵁ (W₁ ⊓ W₂)) h₂ _
      (localSheafFrameCoordinate_pbFrame_pbUnit_of_eq_one φ E₂ (W₁ ⊓ W₂) inf_le_right m
        (localFrameSection_restrict E₂ (W₁ ⊓ W₂) inf_le_right))) ⟨z, hzV⟩
  refine key.trans (congrArg (· * _) ?_)
  exact (congrArg (fun g ↦ ComplexRosatiCocycleUnit.unitValue u g ⟨z, hzV⟩)
    ((frameCoeff_anFrame_anUnit (pbFrame φ E₁) (φ.left ⁻¹ᵁ (W₁ ⊓ W₂)) h₁
      (pbUnit φ M (W₁ ⊓ W₂) m)).trans
      (congrArg (fun t ↦ (analytificationRingMap X).hom.app (op (φ.left ⁻¹ᵁ (W₁ ⊓ W₂))) t)
        (localSheafFrameCoordinate_pbFrame_pbUnit φ E₁ (W₁ ⊓ W₂) inf_le_left m)))).trans
    (unitValue_analytify_pullback _ _ _)

/-- **Frame independence.** The ratio of the coordinates of the analytic frames of `M` (at
`ρ z + c`) and of `φ^* M` (at `z`) coming from one algebraic frame does not depend on the frame.
Source: `aval_eq_mul`, `bval_eq_mul`, `hφ`, `frame_coordinate_ne_zero`. -/
theorem ratio_eq (hM : Scheme.Modules.IsInvertible M)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (h : HasCocycleCoordinates X M u e)
    (h' : HasCocycleCoordinates X ((Scheme.Modules.pullback φ.left).obj M) u e')
    (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (ρ z + c))
    {W₁ W₂ : X.left.Opens} (E₁ : AlgFrame M W₁) (E₂ : AlgFrame M W₂)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hw₁ : ρ z + c ∈ u.domain 0 (anOpen W₁))
    (hw₂ : ρ z + c ∈ u.domain 0 (anOpen W₂)) :
    aval h E₁ (ρ z + c) hw₁ / bval φ h' E₁ z ((mem_domain_preimage u φ ρ c hφ W₁ z).2 hw₁) =
      aval h E₂ (ρ z + c) hw₂ / bval φ h' E₂ z ((mem_domain_preimage u φ ρ c hφ W₂ z).2 hw₂) := by
  have hz₁ := (mem_domain_preimage u φ ρ c hφ W₁ z).2 hw₁
  have hz₂ := (mem_domain_preimage u φ ρ c hφ W₂ z).2 hw₂
  have hG : Point.evaluate (W₁ ⊓ W₂) (algTransition E₁ E₂) (Point.map φ (u.cover (z + 0))) =
      Point.evaluate (W₁ ⊓ W₂) (algTransition E₁ E₂) (u.cover (ρ z + c + 0)) := by
    rw [add_zero, add_zero, hφ]
  have hb := bval_eq_mul h' E₁ E₂ z hz₁ hz₂
  rw [hG] at hb
  have hne : bval φ h' E₂ z hz₂ ≠ 0 :=
    frame_coordinate_ne_zero (hM.pullback φ.left) he' he0' h' _ ⟨z, hz₂⟩
  rw [hb] at hne
  rw [aval_eq_mul h E₁ E₂ (ρ z + c) hw₁ hw₂, hb]
  exact (mul_div_mul_left _ _ (left_ne_zero_of_mul hne)).symm

/-- **R2(a), filled.** If `M` has cocycle coordinates for `e` and `φ^* M` for `e'` (both holomorphic
and nowhere zero), then `f (z + λ_l) · e' l z = e (T l) (ρ z + c) · f z` for an entire nowhere-zero
`f`: near `z`, `f` is the ratio of the coordinates at `ρ z + c` and at `z` of the analytic frames
coming from one algebraic frame of `M` and its pullback; the ratio does not depend on the frame
(`ratio_eq`). Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 and Lemma
2.3.2 (pullback of factors of automorphy; equivalent factors give isomorphic bundles), citation not
checked against the text. -/
theorem exists_pullback_ratio (u : MarkedUniformization X) (φ : X ⟶ X)
    (ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (c : b5_V (Fin u.rank → ℤ) u.filtration) (T : (Fin u.rank → ℤ) →+ (Fin u.rank → ℤ))
    (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (ρ z + c))
    (hT : ∀ l, ρ (b5_lattice _ u.filtration l) = b5_lattice _ u.filtration (T l))
    {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (h : HasCocycleCoordinates X M u e)
    (h' : HasCocycleCoordinates X ((Scheme.Modules.pullback φ.left).obj M) u e') :
    ∃ f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
      ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e' l z =
        e (T l) (ρ z + c) * f z := by
  classical
  choose Wx hWx Ex using exists_algFrame hM
  have hw : ∀ z, ρ z + c ∈ u.domain 0 (anOpen (Wx (u.cover (ρ z + c)).underlying)) := fun z ↦
    ComplexRosatiCocycleUnit.domain_mem_of_cover u (hWx _)
  let f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun z ↦
    aval h (Ex (u.cover (ρ z + c)).underlying).some (ρ z + c) (hw z) /
      bval φ h' (Ex (u.cover (ρ z + c)).underlying).some z
        ((mem_domain_preimage u φ ρ c hφ _ z).2 (hw z))
  have f_eq : ∀ {W : X.left.Opens} (E : AlgFrame M W) (z : b5_V (Fin u.rank → ℤ) u.filtration)
      (hz : ρ z + c ∈ u.domain 0 (anOpen W)),
      f z = aval h E (ρ z + c) hz / bval φ h' E z ((mem_domain_preimage u φ ρ c hφ W z).2 hz) :=
    fun E z hz ↦ ratio_eq hM he' he0' h h' hφ _ E z (hw z) hz
  have hρ0 : Differentiable ℂ (fun z ↦ ρ z) := by
    have h1 := (LinearMap.toContinuousLinearMap ρ).differentiable
    rwa [LinearMap.coe_toContinuousLinearMap'] at h1
  have hρ : Differentiable ℂ (fun z ↦ ρ z + c) := hρ0.add_const c
  refine ⟨f, fun z ↦ ?_, fun z ↦ ?_, fun l z ↦ ?_⟩
  · let E := (Ex (u.cover (ρ z + c)).underlying).some
    let W := Wx (u.cover (ρ z + c)).underlying
    obtain ⟨Ga, hGa, hva⟩ := (h.sections (anOpen W) (frameSection (anFrame E) _ le_rfl)).2.1
    obtain ⟨Gb, hGb, hvb⟩ := (h'.sections (anOpen (φ.left ⁻¹ᵁ W))
      (frameSection (anFrame (pbFrame φ E)) _ le_rfl)).2.1
    have hUa := ComplexRosatiCocycleCover.isOpen_domain u (anOpen W)
    have hUb := ComplexRosatiCocycleCover.isOpen_domain u (anOpen (φ.left ⁻¹ᵁ W))
    have hzb : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W)) :=
      (mem_domain_preimage u φ ρ c hφ W z).2 (hw z)
    have hGbne : Gb z ≠ 0 := by
      rw [← hvb ⟨z, hzb⟩]
      exact frame_coordinate_ne_zero (hM.pullback φ.left) he' he0' h' _ ⟨z, hzb⟩
    have hd : DifferentiableAt ℂ (fun w ↦ Ga (ρ w + c) * (Gb w)⁻¹) z :=
      ((hGa.differentiableAt (hUa.mem_nhds (hw z))).comp z (hρ z)).mul
        ((hGb.differentiableAt (hUb.mem_nhds hzb)).inv hGbne)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(hUa.preimage hρ.continuous).mem_nhds (hw z)] with w hw'
    rw [f_eq E w hw', div_eq_mul_inv]
    exact congrArg₂ (· * ·) (hva ⟨ρ w + c, hw'⟩)
      (congrArg (·⁻¹) (hvb ⟨w, (mem_domain_preimage u φ ρ c hφ W w).2 hw'⟩))
  · exact div_ne_zero (frame_coordinate_ne_zero hM he he0 h _ _)
      (frame_coordinate_ne_zero (hM.pullback φ.left) he' he0' h' _ _)
  · let E := (Ex (u.cover (ρ z + c)).underlying).some
    let W := Wx (u.cover (ρ z + c)).underlying
    have hz : ρ z + c ∈ u.domain 0 (anOpen W) := hw z
    have heq : ρ (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) + c =
        ρ z + c + b5_lattice (Fin u.rank → ℤ) u.filtration (T l) := by
      rw [map_add, hT, add_right_comm]
    have hzl : ρ (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) + c ∈ u.domain 0 (anOpen W) :=
      heq ▸ (u.shift (T l) ⟨ρ z + c, hz⟩).2
    have hzb : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W)) :=
      (mem_domain_preimage u φ ρ c hφ W z).2 hz
    have ha : aval h E _ hzl = e (T l) (ρ z + c) * aval h E (ρ z + c) hz :=
      (congrArg (h.sections (anOpen W) (frameSection (anFrame E) _ le_rfl)).val
        (Subtype.ext heq)).trans
        ((h.sections (anOpen W) (frameSection (anFrame E) _ le_rfl)).2.2 (T l) ⟨ρ z + c, hz⟩)
    have hb : bval φ h' E (z + b5_lattice (Fin u.rank → ℤ) u.filtration l)
        ((mem_domain_preimage u φ ρ c hφ W _).2 hzl) = e' l z * bval φ h' E z hzb :=
      (h'.sections (anOpen (φ.left ⁻¹ᵁ W))
        (frameSection (anFrame (pbFrame φ E)) _ le_rfl)).2.2 l ⟨z, hzb⟩
    rw [f_eq E _ hzl, f_eq E z hz, ha, hb, mul_div_mul_comm, mul_right_comm,
      div_mul_cancel₀ _ (he0' l z)]

end Main

end HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio.exists_pullback_ratio
