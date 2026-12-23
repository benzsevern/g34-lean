module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOne
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensor
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorSections
public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameSection
public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationLocalFrames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Cocycle coordinates of an analytic tensor product of lines

Tools for the step R5(b):
* `isInvertible_tensor`: the tensor product of two invertible modules is invertible;
* `sheafCoeff`: the frame coefficient of a section of any analytic module with a frame;
* `sections_frame_change`: the coordinates of one frame are the coordinates of another times the
  transition coefficient read through the cover;
* `hasCocycleCoordinates_of_analyticTensor_of_frames`: given cocycle coordinates of an invertible
  module `Q` with `analytify Q ≅ analyticTensor (analytify M) (analytify N)` for some holomorphic
  nowhere-zero factor, and the frame statement for the analytic tensor product (the tensor product
  of two framed modules is framed by the pure tensor of the frames), every module whose
  analytification is that tensor product has coordinates for the product factor: the ratio of the
  product of the frame coordinates of `M`, `N` to the frame coordinates of `Q` is an entire
  nowhere-zero function, the same for every pair of frames, and twisting by it gives the product
  factor.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Filter Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor

/-- A trivialization of a module over an open restricts to every smaller open. Source: Stacks
Project, Tag 01CR (restriction of a trivialization), citation not checked against the text;
`Scheme.Modules.pullbackComp`, `Scheme.Modules.pullbackUnitIso`. -/
def restrictTrivialization {Y : Scheme.{u}} {M : Y.Modules} {U W : Y.Opens} (h : W ≤ U)
    (eU : (Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr (Y.homOfLE_ι h).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (Y.homOfLE h) U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback (Y.homOfLE h)).mapIso eU ≪≫
    Scheme.Modules.pullbackUnitIso (Y.homOfLE h)

/-- **The tensor product of two invertible modules is invertible.** Source: Stacks Project, Tag 01CR
(tensor products of invertible modules), citation not checked against the text;
`Scheme.Modules.pullbackTensorObjIso`. -/
theorem isInvertible_tensor {Y : Scheme.{u}} {M N : Y.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N) :
    Scheme.Modules.IsInvertible (M ⊗ N) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, ⟨eU⟩⟩ := hM.exists_trivialization x
  obtain ⟨V, hV, ⟨eV⟩⟩ := hN.exists_trivialization x
  refine ⟨U ⊓ V, Opens.mem_inf.mpr ⟨hU, hV⟩, ⟨?_⟩⟩
  exact Scheme.Modules.pullbackTensorObjIso (U ⊓ V).ι M N ≪≫
    (restrictTrivialization inf_le_left eU ⊗ᵢ restrictTrivialization inf_le_right eV) ≪≫
    λ_ (𝟙_ (U ⊓ V).toScheme.Modules)

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The frame coefficient of a section of an analytic module with a frame on `W ⊇ V`.
Source: definition of `localSheafFrameCoordinate`. -/
def sheafCoeff {A : SheafOfModules (analyticRing X)} {W : Opens (ComplexPoint X)}
    (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W) (s : A.val.obj (op V)) :
    (analyticRing X).obj.obj (op V) :=
  localSheafFrameCoordinate e V hV s

/-- The frame coefficient is injective.
Source: `localSheafFrameCoordinate` is a linear equivalence. -/
theorem sheafCoeff_injective {A : SheafOfModules (analyticRing X)} {W : Opens (ComplexPoint X)}
    (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W) : Function.Injective (sheafCoeff e V hV) :=
  (localSheafFrameCoordinate e V hV).injective

/-- The frame coefficient is linear over the holomorphic functions.
Source: `LinearEquiv.map_smul`. -/
theorem sheafCoeff_smul {A : SheafOfModules (analyticRing X)} {W : Opens (ComplexPoint X)}
    (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W) (g : (analyticRing X).obj.obj (op V))
    (s : A.val.obj (op V)) : sheafCoeff e V hV (g • s) = g * sheafCoeff e V hV s :=
  (localSheafFrameCoordinate e V hV).map_smul g s

/-- The frame section of main has frame coefficient one.
Source: `localFrameSection_coordinate`. -/
theorem sheafCoeff_localFrameSection {A : SheafOfModules (analyticRing X)}
    {W : Opens (ComplexPoint X)} (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W)) :
    sheafCoeff e W le_rfl (localFrameSection e) = 1 :=
  localFrameSection_coordinate e

/-- The frame coefficient for a frame transported along an isomorphism of analytic modules.
Source: definitions of `localSheafFrameCoordinate` and `SheafOfModules.overFunctor`. -/
theorem frameCoeff_trans {Q : X.left.Modules} {A : SheafOfModules (analyticRing X)}
    {W : Opens (ComplexPoint X)} (Φ : (analytifyModules X).obj Q ≅ A)
    (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W) (s : ((analytifyModules X).obj Q).val.obj (op V)) :
    frameCoeff ((SheafOfModules.overFunctor (analyticRing X) W).mapIso Φ ≪≫ e) V hV s =
      sheafCoeff e V hV (Φ.hom.val.app (op V) s) :=
  rfl

/-- The frame section of main is the frame section of `ComplexRosatiCocycleFrames`.
Source: `localFrameSection_coordinate`, `frameCoeff_frameSection`. -/
theorem localFrameSection_eq_frameSection {M : X.left.Modules} {W : Opens (ComplexPoint X)}
    (e : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W)) :
    localFrameSection e = frameSection e W le_rfl := by
  apply frameCoeff_injective e W le_rfl
  rw [frameCoeff_frameSection]
  exact localFrameSection_coordinate e

/-- **Change of frame.** The coordinates of a second frame section are the coordinates of the first
times the coefficient of the second frame in the first, read through the cover.
Source: `sections_eq_mul_frame` and the field `restrict` of `HasCocycleCoordinates`. -/
theorem sections_frame_change {M : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (c : HasCocycleCoordinates X M u e) {U U' : Opens (ComplexPoint X)}
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.domain 0 U) (hz' : z ∈ u.domain 0 U')
    (hzW : z ∈ u.domain 0 (U ⊓ U')) :
    (c.sections U' (frameSection fr' U' le_rfl)).val ⟨z, hz'⟩ =
      ComplexRosatiCocycleUnit.unitValue u
          (frameCoeff fr (U ⊓ U') inf_le_left (((analytifyModules X).obj M).val.map
            (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op (frameSection fr' U' le_rfl))) ⟨z, hzW⟩ *
        (c.sections U (frameSection fr U le_rfl)).val ⟨z, hz⟩ := by
  rw [← c.restrict inf_le_right (frameSection fr' U' le_rfl) ⟨z, hzW⟩]
  exact sections_eq_mul_frame c fr inf_le_left _ ⟨z, hzW⟩

/-- The value of a product of holomorphic functions is the product of the values.
Source: definition of `unitValue` (pointwise multiplication in `holSubring`). -/
theorem unitValue_mul (u : MarkedUniformization X) {V : Opens (ComplexPoint X)}
    (a b : (analyticRing X).obj.obj (op V)) (z : u.domain 0 V) :
    ComplexRosatiCocycleUnit.unitValue u (a * b) z =
      ComplexRosatiCocycleUnit.unitValue u a z * ComplexRosatiCocycleUnit.unitValue u b z :=
  rfl

/-- The frame coefficient commutes with restriction.
Source: `localSheafFrameCoordinate_restrict`. -/
theorem sheafCoeff_restrict {A : SheafOfModules (analyticRing X)} {W : Opens (ComplexPoint X)}
    (e : A.over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    {V V' : Opens (ComplexPoint X)} (hV : V ≤ W) (hV'V : V' ≤ V) (s : A.val.obj (op V)) :
    sheafCoeff e V' (hV'V.trans hV) (A.val.map (homOfLE hV'V).op s) =
      ((analyticRing X).obj.map (homOfLE hV'V).op).hom (sheafCoeff e V hV s) :=
  localSheafFrameCoordinate_restrict e V V' hV (hV'V.trans hV) hV'V s

section TensorFrames

variable {M N : X.left.Modules} {W : Opens (ComplexPoint X)}

/-- The pure tensor of two frame sections has coefficient one in a tensor frame whose frame section
is the pure tensor of the frame sections, on every smaller open.
Source: `RingedTensor.pure_restrict`, `localFrameSection_coordinate`. -/
theorem sheafCoeff_pure_frameSection
    (fA : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (fB : ((analytifyModules X).obj N).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (eT : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W ≅
      SheafOfModules.unit ((analyticRing X).over W))
    (heT : localFrameSection eT = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) W
        (localFrameSection fA) (localFrameSection fB))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W) :
    sheafCoeff eT V hV (RingedTensor.pure (analyticCommRing X) ((analytifyModules X).obj M)
      ((analytifyModules X).obj N) V (frameSection fA V hV) (frameSection fB V hV)) = 1 := by
  rw [← frameSection_restrict fA (le_refl W) hV, ← frameSection_restrict fB (le_refl W) hV,
    ← RingedTensor.pure_restrict, ← localFrameSection_eq_frameSection fA,
    ← localFrameSection_eq_frameSection fB, ← heT, sheafCoeff_restrict eT (le_refl W) hV,
    sheafCoeff_localFrameSection, map_one]

/-- Frame coefficients of pure tensors multiply.
Source: `RingedTensor.pure_smul_left`, `RingedTensor.pure_smul_right`. -/
theorem sheafCoeff_pure
    (fA : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (fB : ((analytifyModules X).obj N).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (eT : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W ≅
      SheafOfModules.unit ((analyticRing X).over W))
    (heT : localFrameSection eT = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) W
        (localFrameSection fA) (localFrameSection fB))
    (V : Opens (ComplexPoint X)) (hV : V ≤ W)
    (s : ((analytifyModules X).obj M).val.obj (op V))
    (t : ((analytifyModules X).obj N).val.obj (op V)) :
    sheafCoeff eT V hV (RingedTensor.pure (analyticCommRing X) ((analytifyModules X).obj M)
      ((analytifyModules X).obj N) V s t) = frameCoeff fA V hV s * frameCoeff fB V hV t := by
  conv_lhs => rw [eq_smul_frameSection fA V hV s, eq_smul_frameSection fB V hV t]
  rw [RingedTensor.pure_smul_left, RingedTensor.pure_smul_right, sheafCoeff_smul, sheafCoeff_smul,
    sheafCoeff_pure_frameSection fA fB eT heT V hV, mul_one]

/-- The comparison isomorphism sends the frame section of the transported frame to the pure tensor
of the frame sections.
Source: `frameCoeff_trans`, `localFrameSection_coordinate`. -/
theorem map_frameSection_trans {Q : X.left.Modules}
    (Φ : (analytifyModules X).obj Q ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    (fA : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (fB : ((analytifyModules X).obj N).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (eT : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W ≅
      SheafOfModules.unit ((analyticRing X).over W))
    (heT : localFrameSection eT = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) W
        (localFrameSection fA) (localFrameSection fB)) :
    Φ.hom.val.app (op W)
        (frameSection ((SheafOfModules.overFunctor (analyticRing X) W).mapIso Φ ≪≫ eT) W le_rfl) =
      RingedTensor.pure (analyticCommRing X) ((analytifyModules X).obj M)
        ((analytifyModules X).obj N) W (frameSection fA W le_rfl) (frameSection fB W le_rfl) := by
  rw [← localFrameSection_eq_frameSection fA, ← localFrameSection_eq_frameSection fB, ← heT]
  apply sheafCoeff_injective eT W le_rfl
  rw [sheafCoeff_localFrameSection]
  exact (frameCoeff_trans Φ eT W le_rfl _).symm.trans (frameCoeff_frameSection _ W le_rfl)

/-- The change-of-frame coefficient of the transported frames is the product of the change-of-frame
coefficients of the two factors.
Source: `map_frameSection_trans`, `sheafCoeff_pure`, `RingedTensor.pure_restrict`. -/
theorem frameCoeff_trans_change {Q : X.left.Modules} {W' : Opens (ComplexPoint X)}
    (Φ : (analytifyModules X).obj Q ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    (fA : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (fB : ((analytifyModules X).obj N).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
    (eT : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W ≅
      SheafOfModules.unit ((analyticRing X).over W))
    (heT : localFrameSection eT = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) W
        (localFrameSection fA) (localFrameSection fB))
    (fA' : ((analytifyModules X).obj M).over W' ≅ SheafOfModules.unit ((analyticRing X).over W'))
    (fB' : ((analytifyModules X).obj N).over W' ≅ SheafOfModules.unit ((analyticRing X).over W'))
    (eT' : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W' ≅
      SheafOfModules.unit ((analyticRing X).over W'))
    (heT' : localFrameSection eT' = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) W'
        (localFrameSection fA') (localFrameSection fB')) :
    frameCoeff ((SheafOfModules.overFunctor (analyticRing X) W).mapIso Φ ≪≫ eT) (W ⊓ W')
        inf_le_left (((analytifyModules X).obj Q).val.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op
          (frameSection ((SheafOfModules.overFunctor (analyticRing X) W').mapIso Φ ≪≫ eT') W'
            le_rfl)) =
      frameCoeff fA (W ⊓ W') inf_le_left (((analytifyModules X).obj M).val.map
          (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op (frameSection fA' W' le_rfl)) *
        frameCoeff fB (W ⊓ W') inf_le_left (((analytifyModules X).obj N).val.map
          (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op (frameSection fB' W' le_rfl)) := by
  refine (frameCoeff_trans Φ eT (W ⊓ W') inf_le_left _).trans ?_
  rw [PresheafOfModules.naturality_apply Φ.hom.val
    (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op, map_frameSection_trans Φ fA' fB' eT' heT',
    RingedTensor.pure_restrict]
  exact sheafCoeff_pure fA fB eT heT (W ⊓ W') inf_le_left _ _

end TensorFrames

set_option maxHeartbeats 400000 in
/-- **R5(b) from the frame statement and coordinates of a comparison module.** Let `Q` be invertible
with cocycle coordinates for a holomorphic nowhere-zero factor `e''` and
`Φ : analytify Q ≅ analyticTensor (analytify M) (analytify N)`, and suppose the analytic tensor
product of two framed modules is framed by the pure tensor of the frames (`hT`). Then a module `P`
with `analytify P ≅ analyticTensor (analytify M) (analytify N)` has cocycle coordinates for `e · e'`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (the factor of
automorphy of a tensor product is the product of the factors; factors of isomorphic bundles differ by
a coboundary), citation not checked against the text; `HasCocycleCoordinates.nonempty_twist`. -/
theorem hasCocycleCoordinates_of_analyticTensor_of_frames (u : MarkedUniformization X)
    {M N P Q : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N) (hQ : Scheme.Modules.IsInvertible Q)
    (ψ : (analytifyModules X).obj P ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    (Φ : (analytifyModules X).obj Q ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    {e e' e'' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (he'' : ∀ l, Differentiable ℂ (e'' l)) (he0'' : ∀ l z, e'' l z ≠ 0)
    (hcM : HasCocycleCoordinates X M u e) (hcN : HasCocycleCoordinates X N u e')
    (hcQ : HasCocycleCoordinates X Q u e'')
    (hT : ∀ {W : Opens (ComplexPoint X)}
      (eA : ((analytifyModules X).obj M).over W ≅ SheafOfModules.unit ((analyticRing X).over W))
      (eB : ((analytifyModules X).obj N).over W ≅ SheafOfModules.unit ((analyticRing X).over W)),
      ∃ eT : (analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)).over W ≅
          SheafOfModules.unit ((analyticRing X).over W),
        localFrameSection eT = RingedTensor.pure (analyticCommRing X) ((analytifyModules X).obj M)
          ((analytifyModules X).obj N) W (localFrameSection eA) (localFrameSection eB)) :
    Nonempty (HasCocycleCoordinates X P u (fun l z ↦ e l z * e' l z)) := by
  classical
  have hframe : ∀ x : ComplexPoint X, ∃ W : Opens (ComplexPoint X), x ∈ W ∧
      Nonempty (((analytifyModules X).obj M).over W ≅
        SheafOfModules.unit ((analyticRing X).over W)) ∧
      Nonempty (((analytifyModules X).obj N).over W ≅
        SheafOfModules.unit ((analyticRing X).over W)) := by
    intro x
    obtain ⟨U, hU, ⟨fU⟩⟩ := exists_frame hM x
    obtain ⟨V, hV, ⟨fV⟩⟩ := exists_frame hN x
    exact ⟨U ⊓ V, Opens.mem_inf.mpr ⟨hU, hV⟩, ⟨restrictOverFrame fU inf_le_left⟩,
      ⟨restrictOverFrame fV inf_le_right⟩⟩
  choose W hW nA nB using hframe
  let fA := fun x ↦ (nA x).some
  let fB := fun x ↦ (nB x).some
  let eT := fun x ↦ (hT (fA x) (fB x)).choose
  have heT : ∀ x, localFrameSection (eT x) = RingedTensor.pure (analyticCommRing X)
      ((analytifyModules X).obj M) ((analytifyModules X).obj N) (W x)
        (localFrameSection (fA x)) (localFrameSection (fB x)) :=
    fun x ↦ (hT (fA x) (fB x)).choose_spec
  let fQ : ∀ x, ((analytifyModules X).obj Q).over (W x) ≅
      SheafOfModules.unit ((analyticRing X).over (W x)) := fun x ↦
    (SheafOfModules.overFunctor (analyticRing X) (W x)).mapIso Φ ≪≫ eT x
  -- notation for the three frame coordinates
  let cA : ∀ x, u.domain 0 (W x) → ℂ := fun x ↦ (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).val
  let cB : ∀ x, u.domain 0 (W x) → ℂ := fun x ↦ (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).val
  let cQ : ∀ x, u.domain 0 (W x) → ℂ := fun x ↦ (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).val
  have hcA0 : ∀ x z, cA x z ≠ 0 := fun x z ↦ frame_coordinate_ne_zero hM he he0 hcM (fA x) z
  have hcB0 : ∀ x z, cB x z ≠ 0 := fun x z ↦ frame_coordinate_ne_zero hN he' he0' hcN (fB x) z
  have hcQ0 : ∀ x z, cQ x z ≠ 0 := fun x z ↦ frame_coordinate_ne_zero hQ he'' he0'' hcQ (fQ x) z
  let ratio : ∀ x, u.domain 0 (W x) → ℂ := fun x z ↦ cA x z * cB x z / cQ x z
  -- the ratio does not depend on the frames
  have ratio_eq : ∀ x y (z : b5_V (Fin u.rank → ℤ) u.filtration) (hx : z ∈ u.domain 0 (W x))
      (hy : z ∈ u.domain 0 (W y)), ratio x ⟨z, hx⟩ = ratio y ⟨z, hy⟩ := by
    intro x y z hx hy
    have hzW : z ∈ u.domain 0 (W x ⊓ W y) :=
      show u.cover (z + 0) ∈ W x ⊓ W y from Opens.mem_inf.mpr ⟨hx, hy⟩
    have kA := sections_frame_change hcM (fA x) (fA y) z hx hy hzW
    have kB := sections_frame_change hcN (fB x) (fB y) z hx hy hzW
    have kQ := sections_frame_change hcQ (fQ x) (fQ y) z hx hy hzW
    have hcoef : frameCoeff (fQ x) (W x ⊓ W y) inf_le_left (((analytifyModules X).obj Q).val.map
        (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (frameSection (fQ y) (W y) le_rfl)) =
        frameCoeff (fA x) (W x ⊓ W y) inf_le_left (((analytifyModules X).obj M).val.map
          (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (frameSection (fA y) (W y) le_rfl)) *
        frameCoeff (fB x) (W x ⊓ W y) inf_le_left (((analytifyModules X).obj N).val.map
          (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (frameSection (fB y) (W y) le_rfl)) :=
      frameCoeff_trans_change Φ (fA x) (fB x) (eT x) (heT x) (fA y) (fB y) (eT y) (heT y)
    rw [hcoef, unitValue_mul] at kQ
    have hua : ComplexRosatiCocycleUnit.unitValue u
        (frameCoeff (fA x) (W x ⊓ W y) inf_le_left (((analytifyModules X).obj M).val.map
          (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (frameSection (fA y) (W y) le_rfl)))
        ⟨z, hzW⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at kA
      exact hcA0 y ⟨z, hy⟩ kA
    have hub : ComplexRosatiCocycleUnit.unitValue u
        (frameCoeff (fB x) (W x ⊓ W y) inf_le_left (((analytifyModules X).obj N).val.map
          (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (frameSection (fB y) (W y) le_rfl)))
        ⟨z, hzW⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at kB
      exact hcB0 y ⟨z, hy⟩ kB
    show (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).val ⟨z, hx⟩ *
        (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).val ⟨z, hx⟩ /
          (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).val ⟨z, hx⟩ =
      (hcM.sections (W y) (frameSection (fA y) (W y) le_rfl)).val ⟨z, hy⟩ *
        (hcN.sections (W y) (frameSection (fB y) (W y) le_rfl)).val ⟨z, hy⟩ /
          (hcQ.sections (W y) (frameSection (fQ y) (W y) le_rfl)).val ⟨z, hy⟩
    rw [kA, kB, kQ, mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero hua hub)]
  have hmem : ∀ z : b5_V (Fin u.rank → ℤ) u.filtration, z ∈ u.domain 0 (W (u.cover z)) :=
    fun z ↦ ComplexRosatiCocycleUnit.domain_mem_of_cover u (hW (u.cover z))
  let f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun z ↦ ratio (u.cover z) ⟨z, hmem z⟩
  have f_eq : ∀ x (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : z ∈ u.domain 0 (W x)),
      f z = ratio x ⟨z, hz⟩ := fun x z hz ↦ ratio_eq _ x z (hmem z) hz
  have hUo : ∀ U : Opens (ComplexPoint X), IsOpen (u.domain 0 U) := fun U ↦
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  have hf : Differentiable ℂ f := by
    intro z
    let x := u.cover z
    obtain ⟨GA, hGA, hvA⟩ := (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).2.1
    obtain ⟨GB, hGB, hvB⟩ := (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).2.1
    obtain ⟨GQ, hGQ, hvQ⟩ := (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).2.1
    have hnhds := (hUo (W x)).mem_nhds (hmem z)
    have hGQ0 : GQ z ≠ 0 := by
      rw [← hvQ ⟨z, hmem z⟩]
      exact hcQ0 x ⟨z, hmem z⟩
    have hd : DifferentiableAt ℂ (fun w ↦ GA w * GB w * (GQ w)⁻¹) z :=
      ((hGA.differentiableAt hnhds).mul (hGB.differentiableAt hnhds)).mul
        ((hGQ.differentiableAt hnhds).inv hGQ0)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with w hw
    rw [f_eq x w hw]
    change (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).val ⟨w, hw⟩ *
        (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).val ⟨w, hw⟩ /
        (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).val ⟨w, hw⟩ =
      GA w * GB w * (GQ w)⁻¹
    rw [hvA ⟨w, hw⟩, hvB ⟨w, hw⟩, hvQ ⟨w, hw⟩, div_eq_mul_inv]
  have hf0 : ∀ z, f z ≠ 0 := fun z ↦
    div_ne_zero (mul_ne_zero (hcA0 _ _) (hcB0 _ _)) (hcQ0 _ _)
  have hrel : ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e'' l z =
      e l z * e' l z * f z := by
    intro l z
    let x := u.cover z
    have hz : z ∈ u.domain 0 (W x) := hmem z
    have hzl : z + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ u.domain 0 (W x) :=
      (u.shift l ⟨z, hz⟩).2
    have hfl : f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) =
        ratio x (u.shift l ⟨z, hz⟩) := f_eq x _ hzl
    have hfz : f z = ratio x ⟨z, hz⟩ := f_eq x z hz
    have h1 := (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).2.2 l ⟨z, hz⟩
    have h2 := (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).2.2 l ⟨z, hz⟩
    have h3 := (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).2.2 l ⟨z, hz⟩
    rw [hfl, hfz]
    change (hcM.sections (W x) (frameSection (fA x) (W x) le_rfl)).val (u.shift l ⟨z, hz⟩) *
        (hcN.sections (W x) (frameSection (fB x) (W x) le_rfl)).val (u.shift l ⟨z, hz⟩) /
        (hcQ.sections (W x) (frameSection (fQ x) (W x) le_rfl)).val (u.shift l ⟨z, hz⟩) *
          e'' l z =
      e l z * e' l z * (cA x ⟨z, hz⟩ * cB x ⟨z, hz⟩ / cQ x ⟨z, hz⟩)
    rw [h1, h2, h3]
    change e l z * cA x ⟨z, hz⟩ * (e' l z * cB x ⟨z, hz⟩) / (e'' l z * cQ x ⟨z, hz⟩) * e'' l z =
      e l z * e' l z * (cA x ⟨z, hz⟩ * cB x ⟨z, hz⟩ / cQ x ⟨z, hz⟩)
    rw [mul_comm (e'' l z) (cQ x ⟨z, hz⟩), ← div_div, div_mul_cancel₀ _ (he0'' l z)]
    ring
  obtain ⟨cQ'⟩ := hcQ.nonempty_twist Q u e'' f hf hf0
  have hfac : (fun l z ↦ e'' l z * f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / f z) =
      fun l z ↦ e l z * e' l z := by
    funext l z
    rw [div_eq_iff (hf0 z)]
    linear_combination hrel l z
  exact ⟨ComplexRosatiCocycleTools.hasCocycleCoordinatesOfIso (ψ ≪≫ Φ.symm) (hfac ▸ cQ')⟩

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor.isInvertible_tensor
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor.sections_frame_change
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor.hasCocycleCoordinates_of_analyticTensor_of_frames
