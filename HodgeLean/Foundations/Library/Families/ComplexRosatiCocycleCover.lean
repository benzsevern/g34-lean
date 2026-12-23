module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCousin

/-! # Cocycle coordinates of an invertible module from local frames

Tools for the fact that every invertible module has cocycle coordinates for some holomorphic
nowhere-zero factor:
* `frameValue`: the frame coefficient of a section, read through the cover, with its restriction,
  scalar and additivity rules;
* `transition`: the transition function between two frames on the cover, holomorphic, nowhere zero,
  a multiplicative cocycle and lattice-periodic;
* `CousinFrames`: frames of the analytified module near every point together with a solution
  `scale` of the multiplicative Cousin problem for their transition functions on the cover;
  `nonempty_cousinFrames` from `ComplexRosatiCocycleFrames.exists_frame` and
  `ComplexRosatiCousin.exists_multiplicative_cousin`;
* `CousinFrames.factor` and `CousinFrames.toCoordinates`: the factor `scale (z + λ_l) / scale z`
  and the coordinates `frame value · scale`, injective and surjective by the sheaf axioms;
* `exists_hasCocycleCoordinates`: R2(b).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {M : X.left.Modules}

/-- The restriction of a section of the analytified module to a smaller open.
Source: definition of the presheaf of `analytifyModules X`. -/
abbrev sectionRes {U V : Opens (ComplexPoint X)} (h : V ≤ U)
    (s : ((analytifyModules X).obj M).val.obj (op U)) :
    ((analytifyModules X).obj M).val.obj (op V) :=
  ((analytifyModules X).obj M).val.map (homOfLE h).op s

/-- Restricting twice is restricting once.
Source: `PresheafOfModules.map_comp_apply`. -/
theorem sectionRes_sectionRes {U V W : Opens (ComplexPoint X)} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (s : ((analytifyModules X).obj M).val.obj (op U)) :
    sectionRes h₂ (sectionRes h₁ s) = sectionRes (h₂.trans h₁) s :=
  (PresheafOfModules.map_comp_apply _ (homOfLE h₁).op (homOfLE h₂).op s).symm

/-- The domain over an open is open.
Source: `MarkedUniformization.continuous_cover`. -/
theorem isOpen_domain (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    IsOpen (u.domain 0 U) :=
  U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))

/-- The domain over an intersection is the intersection of the domains.
Source: `Opens.mem_inf`. -/
theorem mem_domain_inf (u : MarkedUniformization X) {U U' : Opens (ComplexPoint X)}
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (h : z ∈ u.domain 0 U) (h' : z ∈ u.domain 0 U') :
    z ∈ u.domain 0 (U ⊓ U') :=
  show u.cover (z + 0) ∈ U ⊓ U' from Opens.mem_inf.mpr ⟨h, h'⟩

/-- The value of a holomorphic function is lattice-periodic on the cover.
Source: `ComplexRosatiCocycleUnit.unitValue_mem`. -/
theorem unitValue_shift (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    (g : (analyticRing X).obj.obj (op U)) (l : Fin u.rank → ℤ) (z : u.domain 0 U) :
    ComplexRosatiCocycleUnit.unitValue u g (u.shift l z) =
      ComplexRosatiCocycleUnit.unitValue u g z :=
  ((ComplexRosatiCocycleUnit.unitValue_mem u g).2 l z).trans (one_mul _)

/-- The frame value of a section on `W ≤ U`: its frame coefficient, read through the cover.
Source: definitions of `ComplexRosatiCocycleFrames.frameCoeff` and
`ComplexRosatiCocycleUnit.unitValue`. -/
abbrev frameValue (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {W : Opens (ComplexPoint X)} (hW : W ≤ U) (s : ((analytifyModules X).obj M).val.obj (op W))
    (z : u.domain 0 W) : ℂ :=
  ComplexRosatiCocycleUnit.unitValue u (ComplexRosatiCocycleFrames.frameCoeff fr W hW s) z

variable (u : MarkedUniformization X) {U U' U'' : Opens (ComplexPoint X)}

/-- The frame value commutes with restriction.
Source: `ComplexRosatiCocycleFrames.frameCoeff_restrict`. -/
theorem frameValue_restrict
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {V W : Opens (ComplexPoint X)} (hV : V ≤ U) (hWV : W ≤ V)
    (s : ((analytifyModules X).obj M).val.obj (op V)) (z : u.domain 0 W) :
    frameValue u fr (hWV.trans hV) (sectionRes hWV s) z = frameValue u fr hV s ⟨z.val, hWV z.2⟩ := by
  change ComplexRosatiCocycleUnit.unitValue u (ComplexRosatiCocycleFrames.frameCoeff fr W
    (hWV.trans hV) (((analytifyModules X).obj M).val.map (homOfLE hWV).op s)) z = _
  rw [ComplexRosatiCocycleFrames.frameCoeff_restrict fr hV hWV s]
  rfl

/-- The frame value of a restriction of a section on a larger open.
Source: `frameValue_restrict`, `sectionRes_sectionRes`. -/
theorem frameValue_res
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {V W W' : Opens (ComplexPoint X)} (hWV : W ≤ V) (hW : W ≤ U) (hW'W : W' ≤ W)
    (s : ((analytifyModules X).obj M).val.obj (op V)) (z : u.domain 0 W') :
    frameValue u fr (hW'W.trans hW) (sectionRes (hW'W.trans hWV) s) z =
      frameValue u fr hW (sectionRes hWV s) ⟨z.val, hW'W z.2⟩ := by
  rw [← sectionRes_sectionRes hWV hW'W s]
  exact frameValue_restrict u fr hW hW'W _ z

/-- The frame value is linear over the holomorphic functions.
Source: `ComplexRosatiCocycleFrames.frameCoeff_smul`. -/
theorem frameValue_smul
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {W : Opens (ComplexPoint X)} (hW : W ≤ U) (g : (analyticRing X).obj.obj (op W))
    (s : ((analytifyModules X).obj M).val.obj (op W)) (z : u.domain 0 W) :
    frameValue u fr hW (g • s) z =
      ComplexRosatiCocycleUnit.unitValue u g z * frameValue u fr hW s z := by
  change ComplexRosatiCocycleUnit.unitValue u
    (ComplexRosatiCocycleFrames.frameCoeff fr W hW (g • s)) z = _
  rw [ComplexRosatiCocycleFrames.frameCoeff_smul]
  rfl

/-- The frame value is additive.
Source: `localSheafFrameCoordinate` is linear. -/
theorem frameValue_add
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {W : Opens (ComplexPoint X)} (hW : W ≤ U) (s t : ((analytifyModules X).obj M).val.obj (op W))
    (z : u.domain 0 W) :
    frameValue u fr hW (s + t) z = frameValue u fr hW s z + frameValue u fr hW t z := by
  have h : ComplexRosatiCocycleFrames.frameCoeff fr W hW (s + t) =
      ComplexRosatiCocycleFrames.frameCoeff fr W hW s +
        ComplexRosatiCocycleFrames.frameCoeff fr W hW t :=
    (localSheafFrameCoordinate fr W hW).map_add s t
  change ComplexRosatiCocycleUnit.unitValue u
    (ComplexRosatiCocycleFrames.frameCoeff fr W hW (s + t)) z = _
  rw [h]
  rfl

/-- The frame value of the frame section is one.
Source: `ComplexRosatiCocycleFrames.frameCoeff_frameSection`. -/
theorem frameValue_frameSection
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    {W : Opens (ComplexPoint X)} (hW : W ≤ U) (z : u.domain 0 W) :
    frameValue u fr hW (ComplexRosatiCocycleFrames.frameSection fr W hW) z = 1 := by
  change ComplexRosatiCocycleUnit.unitValue u (ComplexRosatiCocycleFrames.frameCoeff fr W hW
    (ComplexRosatiCocycleFrames.frameSection fr W hW)) z = 1
  rw [ComplexRosatiCocycleFrames.frameCoeff_frameSection]
  rfl

open Classical in
/-- The transition function from the frame `fr'` to the frame `fr` on the cover: the frame value
of the second frame section in the first frame (and `1` off the common domain).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (transition functions
of a line bundle), citation not checked against the text. -/
def transition
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
  if hz : z ∈ u.domain 0 (U ⊓ U') then
    frameValue u fr (inf_le_left : U ⊓ U' ≤ U)
      (sectionRes (inf_le_right : U ⊓ U' ≤ U')
        (ComplexRosatiCocycleFrames.frameSection fr' U' le_rfl)) ⟨z, hz⟩
  else 1

/-- The transition function on the common domain.
Source: definition of `transition`. -/
theorem transition_eq
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (hz : z ∈ u.domain 0 (U ⊓ U')) :
    transition u fr fr' z =
      frameValue u fr (inf_le_left : U ⊓ U' ≤ U)
        (sectionRes (inf_le_right : U ⊓ U' ≤ U')
          (ComplexRosatiCocycleFrames.frameSection fr' U' le_rfl)) ⟨z, hz⟩ :=
  dif_pos hz

/-- **Change of frame.** On a common open, the frame value in `fr` is the transition function
times the frame value in `fr'`.
Source: `ComplexRosatiCocycleFrames.eq_smul_frameSection`, `frameValue_smul`,
`ComplexRosatiCocycleFrames.frameSection_restrict`. -/
theorem frameValue_eq_transition_mul
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    {W : Opens (ComplexPoint X)} (hW : W ≤ U) (hW' : W ≤ U')
    (s : ((analytifyModules X).obj M).val.obj (op W)) (z : u.domain 0 W) :
    frameValue u fr hW s z = transition u fr fr' z.val * frameValue u fr' hW' s z := by
  have hWi : W ≤ U ⊓ U' := le_inf hW hW'
  have hz : z.val ∈ u.domain 0 (U ⊓ U') := hWi z.2
  have h2 : frameValue u fr hW (ComplexRosatiCocycleFrames.frameSection fr' W hW') z =
      transition u fr fr' z.val := by
    rw [transition_eq u fr fr' hz]
    have h3 : ComplexRosatiCocycleFrames.frameSection fr' W hW' =
        sectionRes hWi (sectionRes (inf_le_right : U ⊓ U' ≤ U')
          (ComplexRosatiCocycleFrames.frameSection fr' U' le_rfl)) := by
      rw [sectionRes_sectionRes]
      exact (ComplexRosatiCocycleFrames.frameSection_restrict fr' (le_refl U') (hWi.trans inf_le_right)).symm
    rw [h3]
    exact frameValue_restrict u fr inf_le_left hWi _ z
  calc frameValue u fr hW s z
      = frameValue u fr hW (ComplexRosatiCocycleFrames.frameCoeff fr' W hW' s •
          ComplexRosatiCocycleFrames.frameSection fr' W hW') z :=
        congrArg (fun t ↦ frameValue u fr hW t z)
          (ComplexRosatiCocycleFrames.eq_smul_frameSection fr' W hW' s)
    _ = ComplexRosatiCocycleUnit.unitValue u (ComplexRosatiCocycleFrames.frameCoeff fr' W hW' s) z *
          frameValue u fr hW (ComplexRosatiCocycleFrames.frameSection fr' W hW') z :=
        frameValue_smul u fr hW _ _ z
    _ = transition u fr fr' z.val * frameValue u fr' hW' s z := by
        rw [h2, mul_comm]

/-- The transition functions are a multiplicative cocycle.
Source: `frameValue_eq_transition_mul` at a frame section of the third frame. -/
theorem transition_mul_transition
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    (fr'' : ((analytifyModules X).obj M).over U'' ≅
      SheafOfModules.unit ((analyticRing X).over U''))
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (hz : z ∈ u.domain 0 U)
    (hz' : z ∈ u.domain 0 U') (hz'' : z ∈ u.domain 0 U'') :
    transition u fr fr' z * transition u fr' fr'' z = transition u fr fr'' z := by
  have hW : z ∈ u.domain 0 (U ⊓ U' ⊓ U'') := mem_domain_inf u (mem_domain_inf u hz hz') hz''
  have h1 : U ⊓ U' ⊓ U'' ≤ U := inf_le_left.trans inf_le_left
  have h2 : U ⊓ U' ⊓ U'' ≤ U' := inf_le_left.trans inf_le_right
  have h3 : U ⊓ U' ⊓ U'' ≤ U'' := inf_le_right
  have e1 := frameValue_eq_transition_mul u fr fr' h1 h2
    (ComplexRosatiCocycleFrames.frameSection fr'' (U ⊓ U' ⊓ U'') h3) ⟨z, hW⟩
  have e2 := frameValue_eq_transition_mul u fr' fr'' h2 h3
    (ComplexRosatiCocycleFrames.frameSection fr'' (U ⊓ U' ⊓ U'') h3) ⟨z, hW⟩
  have e3 := frameValue_eq_transition_mul u fr fr'' h1 h3
    (ComplexRosatiCocycleFrames.frameSection fr'' (U ⊓ U' ⊓ U'') h3) ⟨z, hW⟩
  have e4 := frameValue_frameSection u fr'' h3 ⟨z, hW⟩
  rw [e2, e4] at e1
  rw [e4] at e3
  have h := e1.symm.trans e3
  simpa only [mul_one] using h

/-- The transition functions vanish nowhere on the common domain.
Source: `frameValue_eq_transition_mul` at the first frame section, `frameValue_frameSection`. -/
theorem transition_ne_zero
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (hz : z ∈ u.domain 0 U)
    (hz' : z ∈ u.domain 0 U') : transition u fr fr' z ≠ 0 := by
  intro h0
  have hW : z ∈ u.domain 0 (U ⊓ U') := mem_domain_inf u hz hz'
  have e1 := frameValue_eq_transition_mul u fr fr' (inf_le_left : U ⊓ U' ≤ U) inf_le_right
    (ComplexRosatiCocycleFrames.frameSection fr (U ⊓ U') inf_le_left) ⟨z, hW⟩
  rw [frameValue_frameSection] at e1
  have h0' : transition u fr fr' (⟨z, hW⟩ : u.domain 0 (U ⊓ U')).val = 0 := h0
  rw [h0', zero_mul] at e1
  exact one_ne_zero e1

/-- The transition functions are holomorphic on the common domain.
Source: `ComplexRosatiCocycleUnit.unitValue_mem`. -/
theorem transition_differentiableOn
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U')) :
    DifferentiableOn ℂ (transition u fr fr') (u.domain 0 U ∩ u.domain 0 U') := by
  obtain ⟨G, hG, hval⟩ := (ComplexRosatiCocycleUnit.unitValue_mem u
    (ComplexRosatiCocycleFrames.frameCoeff fr (U ⊓ U') (inf_le_left : U ⊓ U' ≤ U)
      (sectionRes (inf_le_right : U ⊓ U' ≤ U')
        (ComplexRosatiCocycleFrames.frameSection fr' U' le_rfl)))).1
  refine hG.congr fun z hz ↦ ?_
  have hz' : z ∈ u.domain 0 (U ⊓ U') := mem_domain_inf u hz.1 hz.2
  exact (transition_eq u fr fr' hz').trans (hval ⟨z, hz'⟩)

/-- The transition functions are lattice-periodic.
Source: `unitValue_shift`. -/
theorem transition_shift
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (fr' : ((analytifyModules X).obj M).over U' ≅ SheafOfModules.unit ((analyticRing X).over U'))
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (hz : z ∈ u.domain 0 (U ⊓ U'))
    (l : Fin u.rank → ℤ) :
    transition u fr fr' (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) =
      transition u fr fr' z := by
  have hzl : z + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ u.domain 0 (U ⊓ U') :=
    (u.shift l ⟨z, hz⟩).2
  rw [transition_eq u fr fr' hzl, transition_eq u fr fr' hz]
  exact unitValue_shift u _ l ⟨z, hz⟩

variable (M) in
/-- Frames of the analytified module near every point, with a solution `scale` of the multiplicative
Cousin problem for their transition functions on the cover. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), Appendix B (`H¹(V, 𝒪_V^*) = 0` trivializes the pulled-back line
bundle on `V`), citation not checked against the text. -/
structure CousinFrames where
  /-- The open carrying the frame at a point. -/
  opens : ComplexPoint X → Opens (ComplexPoint X)
  /-- The point lies in its open. -/
  mem : ∀ x, x ∈ opens x
  /-- The frame at a point. -/
  frame : ∀ x, ((analytifyModules X).obj M).over (opens x) ≅
    SheafOfModules.unit ((analyticRing X).over (opens x))
  /-- The Cousin solution on the cover of each open. -/
  scale : ComplexPoint X → b5_V (Fin u.rank → ℤ) u.filtration → ℂ
  differentiableOn : ∀ x, DifferentiableOn ℂ (scale x) (u.domain 0 (opens x))
  ne_zero : ∀ x z, z ∈ u.domain 0 (opens x) → scale x z ≠ 0
  transition_mul : ∀ x y z, z ∈ u.domain 0 (opens x) → z ∈ u.domain 0 (opens y) →
    scale y z = transition u (frame x) (frame y) z * scale x z

/-- An invertible module has Cousin frames.
Source: `ComplexRosatiCocycleFrames.exists_frame`, `ComplexRosatiCousin.exists_multiplicative_cousin`. -/
theorem nonempty_cousinFrames (hM : Scheme.Modules.IsInvertible M) : Nonempty (CousinFrames M u) := by
  choose U hU fr using ComplexRosatiCocycleFrames.exists_frame hM
  let F : ∀ x, ((analytifyModules X).obj M).over (U x) ≅
      SheafOfModules.unit ((analyticRing X).over (U x)) := fun x ↦ (fr x).some
  obtain ⟨h, hh, hh0, hhg⟩ := ComplexRosatiCousin.exists_multiplicative_cousin (n := u.dim)
    (fun x ↦ u.domain 0 (U x)) (fun x ↦ isOpen_domain u (U x))
    (fun z ↦ ⟨u.cover z, ComplexRosatiCocycleUnit.domain_mem_of_cover u (hU (u.cover z))⟩)
    (fun x y ↦ transition u (F x) (F y)) (fun x y ↦ transition_differentiableOn u (F x) (F y))
    (fun x y z hx hy ↦ transition_ne_zero u (F x) (F y) hx hy)
    (fun x y w z hx hy hw ↦ transition_mul_transition u (F x) (F y) (F w) hx hy hw)
  exact ⟨{ opens := U, mem := hU, frame := F, scale := h,
           differentiableOn := hh, ne_zero := hh0, transition_mul := hhg }⟩

namespace CousinFrames

variable {u} (F : CousinFrames M u)

/-- A point of the cover lies in the domain of the open at its image.
Source: `ComplexRosatiCocycleUnit.domain_mem_of_cover`. -/
theorem mem_domain_self (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    z ∈ u.domain 0 (F.opens (u.cover z)) :=
  ComplexRosatiCocycleUnit.domain_mem_of_cover u (F.mem (u.cover z))

/-- The domain of an open is lattice-invariant.
Source: `MarkedUniformization.shift`. -/
theorem shift_mem {x : ComplexPoint X} {z : b5_V (Fin u.rank → ℤ) u.filtration}
    (hz : z ∈ u.domain 0 (F.opens x)) (l : Fin u.rank → ℤ) :
    z + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈ u.domain 0 (F.opens x) :=
  (u.shift l ⟨z, hz⟩).2

/-- The factor of the Cousin frames: `scale (z + λ_l) / scale z` at the open of `u.cover z`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Appendix B (the factor of
automorphy of a trivialization of the pulled-back bundle), citation not checked against the text. -/
def factor (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
  F.scale (u.cover z) (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / F.scale (u.cover z) z

/-- The factor may be computed at any open containing the point.
Source: `CousinFrames.transition_mul`, `transition_shift`. -/
theorem factor_eq {x : ComplexPoint X} {z : b5_V (Fin u.rank → ℤ) u.filtration}
    (hz : z ∈ u.domain 0 (F.opens x)) (l : Fin u.rank → ℤ) :
    F.factor l z = F.scale x (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / F.scale x z := by
  have hy := F.mem_domain_self z
  have hzl := F.shift_mem hz l
  have hyl := F.shift_mem hy l
  unfold factor
  rw [F.transition_mul x (u.cover z) _ hzl hyl, F.transition_mul x (u.cover z) z hz hy,
    transition_shift u (F.frame x) (F.frame (u.cover z)) (mem_domain_inf u hz hy) l]
  exact mul_div_mul_left _ _ (transition_ne_zero u (F.frame x) (F.frame (u.cover z)) hz hy)

/-- The factor is holomorphic.
Source: `CousinFrames.factor_eq`, `CousinFrames.differentiableOn`. -/
theorem factor_differentiable (l : Fin u.rank → ℤ) : Differentiable ℂ (F.factor l) := by
  intro z
  have hz := F.mem_domain_self z
  have hopen := isOpen_domain u (F.opens (u.cover z))
  have hnhds := hopen.mem_nhds hz
  have h1 : DifferentiableAt ℂ
      (fun w ↦ F.scale (u.cover z) (w + b5_lattice (Fin u.rank → ℤ) u.filtration l)) z :=
    ((F.differentiableOn _).differentiableAt (hopen.mem_nhds (F.shift_mem hz l))).comp z
      (differentiableAt_id.add_const _)
  have h2 : DifferentiableAt ℂ (F.scale (u.cover z)) z := (F.differentiableOn _).differentiableAt hnhds
  refine (h1.mul (h2.inv (F.ne_zero _ z hz))).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with w hw
  rw [F.factor_eq hw l, div_eq_mul_inv]
  rfl

/-- The factor vanishes nowhere.
Source: `CousinFrames.ne_zero`. -/
theorem factor_ne_zero (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    F.factor l z ≠ 0 :=
  div_ne_zero (F.ne_zero _ _ (F.shift_mem (F.mem_domain_self z) l))
    (F.ne_zero _ _ (F.mem_domain_self z))

/-- A point of the domain over `U` lies in the domain over `U ⊓ opens (u.cover z)`.
Source: `mem_domain_inf`. -/
theorem mem_inf_self {U : Opens (ComplexPoint X)} (z : u.domain 0 U) :
    z.val ∈ u.domain 0 (U ⊓ F.opens (u.cover z.val)) :=
  mem_domain_inf u z.2 (F.mem_domain_self z.val)

/-- The coordinate of a section: its frame value at the open of `u.cover z` times the Cousin
solution there. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Appendix B,
citation not checked against the text. -/
def coord (U : Opens (ComplexPoint X)) (s : ((analytifyModules X).obj M).val.obj (op U))
    (z : u.domain 0 U) : ℂ :=
  frameValue u (F.frame (u.cover z.val))
      (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
      (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, F.mem_inf_self z⟩ *
    F.scale (u.cover z.val) z.val

/-- **Local formula.** The coordinate may be computed in any frame on any open containing the
point.
Source: `frameValue_res`, `frameValue_eq_transition_mul`, `CousinFrames.transition_mul`. -/
theorem coord_eq (U : Opens (ComplexPoint X)) (s : ((analytifyModules X).obj M).val.obj (op U))
    (x : ComplexPoint X) {W : Opens (ComplexPoint X)} (hWU : W ≤ U) (hWx : W ≤ F.opens x)
    (z : u.domain 0 U) (hz : z.val ∈ u.domain 0 W) :
    F.coord U s z = frameValue u (F.frame x) hWx (sectionRes hWU s) ⟨z.val, hz⟩ * F.scale x z.val := by
  have hy := F.mem_domain_self z.val
  have hx : z.val ∈ u.domain 0 (F.opens x) := hWx hz
  have hW'0 : W ⊓ F.opens (u.cover z.val) ≤ U ⊓ F.opens (u.cover z.val) := inf_le_inf_right _ hWU
  have hW'W : W ⊓ F.opens (u.cover z.val) ≤ W := inf_le_left
  have hz' : z.val ∈ u.domain 0 (W ⊓ F.opens (u.cover z.val)) := mem_domain_inf u hz hy
  have e1 : frameValue u (F.frame (u.cover z.val)) (hW'0.trans inf_le_right)
        (sectionRes (hW'0.trans inf_le_left) s) ⟨z.val, hz'⟩ =
      frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, F.mem_inf_self z⟩ :=
    frameValue_res u (F.frame (u.cover z.val)) inf_le_left inf_le_right hW'0 s ⟨z.val, hz'⟩
  have e2 : frameValue u (F.frame x) (hW'W.trans hWx) (sectionRes (hW'W.trans hWU) s) ⟨z.val, hz'⟩ =
      frameValue u (F.frame x) hWx (sectionRes hWU s) ⟨z.val, hz⟩ :=
    frameValue_res u (F.frame x) hWU hWx hW'W s ⟨z.val, hz'⟩
  have e3 : frameValue u (F.frame (u.cover z.val)) (hW'0.trans inf_le_right)
        (sectionRes (hW'0.trans inf_le_left) s) ⟨z.val, hz'⟩ =
      transition u (F.frame (u.cover z.val)) (F.frame x) z.val *
        frameValue u (F.frame x) (hW'W.trans hWx) (sectionRes (hW'W.trans hWU) s) ⟨z.val, hz'⟩ :=
    frameValue_eq_transition_mul u (F.frame (u.cover z.val)) (F.frame x) _ _ _ ⟨z.val, hz'⟩
  have e4 := F.transition_mul (u.cover z.val) x z.val hy hx
  change frameValue u (F.frame (u.cover z.val))
      (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
      (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, F.mem_inf_self z⟩ *
    F.scale (u.cover z.val) z.val = _
  rw [← e1, e3, e2, e4]
  ring

/-- The coordinates of a section are holomorphic.
Source: `CousinFrames.coord_eq`, `ComplexRosatiCocycleUnit.unitValue_mem`. -/
theorem coord_holomorphic (U : Opens (ComplexPoint X))
    (s : ((analytifyModules X).obj M).val.obj (op U)) :
    F.coord U s ∈ holomorphicOn (u.domain 0 U) := by
  classical
  let G : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun w ↦
    if hw : w ∈ u.domain 0 U then F.coord U s ⟨w, hw⟩ else 0
  refine ⟨G, fun w hw ↦ ?_, fun w ↦ ?_⟩
  swap
  · change F.coord U s w = (if hw : w.val ∈ u.domain 0 U then F.coord U s ⟨w.val, hw⟩ else 0)
    rw [dif_pos w.2]
  have hwW : w ∈ u.domain 0 (U ⊓ F.opens (u.cover w)) := F.mem_inf_self ⟨w, hw⟩
  obtain ⟨H, hH, hHv⟩ := (ComplexRosatiCocycleUnit.unitValue_mem u
    (ComplexRosatiCocycleFrames.frameCoeff (F.frame (u.cover w)) (U ⊓ F.opens (u.cover w))
      inf_le_right (sectionRes (inf_le_left : U ⊓ F.opens (u.cover w) ≤ U) s))).1
  have hopen := isOpen_domain u (U ⊓ F.opens (u.cover w))
  have hd : DifferentiableAt ℂ (fun v ↦ H v * F.scale (u.cover w) v) w :=
    (hH.differentiableAt (hopen.mem_nhds hwW)).mul ((F.differentiableOn _).differentiableAt
      ((isOpen_domain u _).mem_nhds (F.mem_domain_self w)))
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hwW] with v hv
  have hvU : v ∈ u.domain 0 U := (inf_le_left : U ⊓ F.opens (u.cover w) ≤ U) hv
  change (if h : v ∈ u.domain 0 U then F.coord U s ⟨v, h⟩ else 0) = H v * F.scale (u.cover w) v
  rw [dif_pos hvU, F.coord_eq U s (u.cover w) inf_le_left inf_le_right ⟨v, hvU⟩ hv]
  exact congrArg (· * F.scale (u.cover w) v) (hHv ⟨v, hv⟩)

/-- The coordinates of a section transform by the factor.
Source: `CousinFrames.coord_eq`, `unitValue_shift`, `CousinFrames.factor_eq`. -/
theorem coord_shift (U : Opens (ComplexPoint X)) (s : ((analytifyModules X).obj M).val.obj (op U))
    (l : Fin u.rank → ℤ) (z : u.domain 0 U) :
    F.coord U s (u.shift l z) = F.factor l z.val * F.coord U s z := by
  have hW := F.mem_inf_self z
  have hWl : z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l ∈
      u.domain 0 (U ⊓ F.opens (u.cover z.val)) := (u.shift l ⟨z.val, hW⟩).2
  have hb := F.ne_zero _ _ (F.mem_domain_self z.val)
  rw [F.coord_eq U s (u.cover z.val) inf_le_left inf_le_right (u.shift l z) hWl,
    F.coord_eq U s (u.cover z.val) inf_le_left inf_le_right z hW,
    F.factor_eq (F.mem_domain_self z.val) l]
  have hsh : frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s)
        ⟨z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l, hWl⟩ =
      frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, hW⟩ :=
    unitValue_shift u _ l ⟨z.val, hW⟩
  change frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s)
        ⟨z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l, hWl⟩ *
      F.scale (u.cover z.val) (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) = _
  rw [hsh, div_mul_eq_mul_div, eq_div_iff hb]
  ring

/-- The coordinates commute with restriction.
Source: `CousinFrames.coord_eq`, `sectionRes_sectionRes`. -/
theorem coord_restrict {U V : Opens (ComplexPoint X)} (h : V ≤ U)
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain 0 V) :
    F.coord V (sectionRes h s) z = F.coord U s ⟨z.val, h z.2⟩ := by
  rw [F.coord_eq V _ (u.cover z.val) inf_le_left inf_le_right z (F.mem_inf_self z),
    F.coord_eq U s (u.cover z.val) ((inf_le_left : V ⊓ F.opens (u.cover z.val) ≤ V).trans h)
      inf_le_right ⟨z.val, h z.2⟩ (F.mem_inf_self z), sectionRes_sectionRes]

/-- The coordinates are linear over the holomorphic functions.
Source: `PresheafOfModules.map_smul`, `frameValue_smul`. -/
theorem coord_smul (U : Opens (ComplexPoint X)) (g : (analyticRing X).obj.obj (op U))
    (s : ((analytifyModules X).obj M).val.obj (op U)) (z : u.domain 0 U) :
    F.coord U (g • s) z = ComplexRosatiCocycleUnit.unitValue u g z * F.coord U s z := by
  have hres := PresheafOfModules.map_smul ((analytifyModules X).obj M).val
    (homOfLE (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U)).op g s
  have h1 := congrArg (fun t ↦ frameValue u (F.frame (u.cover z.val))
    (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val)) t
    ⟨z.val, F.mem_inf_self z⟩) hres
  have h2 := frameValue_smul u (F.frame (u.cover z.val))
    (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
    ((analyticRing X).obj.map (homOfLE (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U)).op g)
    (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, F.mem_inf_self z⟩
  have h3 : frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) (g • s))
        ⟨z.val, F.mem_inf_self z⟩ =
      ComplexRosatiCocycleUnit.unitValue u g z * frameValue u (F.frame (u.cover z.val))
        (inf_le_right : U ⊓ F.opens (u.cover z.val) ≤ F.opens (u.cover z.val))
        (sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) s) ⟨z.val, F.mem_inf_self z⟩ :=
    h1.trans h2
  unfold coord
  rw [h3, mul_assoc]

/-- The coordinates are additive.
Source: `frameValue_add`. -/
theorem coord_add (U : Opens (ComplexPoint X)) (s t : ((analytifyModules X).obj M).val.obj (op U))
    (z : u.domain 0 U) : F.coord U (s + t) z = F.coord U s z + F.coord U t z := by
  have hres : sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) (s + t) =
      sectionRes inf_le_left s + sectionRes inf_le_left t := map_add _ s t
  unfold coord
  rw [hres, frameValue_add, add_mul]

/-- The coordinate map on sections over `U`.
Source: `CousinFrames.coord_holomorphic`, `CousinFrames.coord_shift`, `CousinFrames.coord_add`. -/
def coordHom (U : Opens (ComplexPoint X)) :
    ((analytifyModules X).obj M).val.obj (op U) →+ u.cocycleSectionsOn F.factor U :=
  AddMonoidHom.mk' (fun s ↦ ⟨F.coord U s, F.coord_holomorphic U s, fun l z ↦ F.coord_shift U s l z⟩)
    (fun s t ↦ Subtype.ext (funext fun z ↦ F.coord_add U s t z))

/-- The coordinate map is injective: a section with zero frame values on a cover is zero.
Source: `ComplexRosatiCocycleFrames.frameCoeff_injective`,
`ComplexRosatiCocycleUnit.unitCoordinate_injective`; Mathlib `TopCat.Sheaf.eq_of_locally_eq'`. -/
theorem coordHom_injective (U : Opens (ComplexPoint X)) : Function.Injective (F.coordHom U) := by
  intro s t hst
  have hc : ∀ z, F.coord U s z = F.coord U t z := fun z ↦ congrFun (congrArg Subtype.val hst) z
  have hcover : U ≤ ⨆ x, U ⊓ F.opens x := fun p hp ↦
    Opens.mem_iSup.mpr ⟨p, Opens.mem_inf.mpr ⟨hp, F.mem p⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (F := ⟨((analytifyModules X).obj M).val.presheaf,
    ((analytifyModules X).obj M).isSheaf⟩) (fun x ↦ U ⊓ F.opens x) U
    (fun _ ↦ homOfLE inf_le_left) hcover s t fun x ↦ ?_
  apply ComplexRosatiCocycleFrames.frameCoeff_injective (F.frame x) (U ⊓ F.opens x) inf_le_right
  apply ComplexRosatiCocycleUnit.unitCoordinate_injective u
  refine Subtype.ext (funext fun z ↦ ?_)
  have hzU : z.val ∈ u.domain 0 U := (inf_le_left : U ⊓ F.opens x ≤ U) z.2
  have e1 := F.coord_eq U s x inf_le_left inf_le_right ⟨z.val, hzU⟩ z.2
  have e2 := F.coord_eq U t x inf_le_left inf_le_right ⟨z.val, hzU⟩ z.2
  have hne := F.ne_zero x z.val ((inf_le_right : U ⊓ F.opens x ≤ F.opens x) z.2)
  exact mul_right_cancel₀ hne (e1.symm.trans ((hc _).trans e2))

/-- The coordinate map is surjective: the local sections `(t / scale) · frame` glue.
Source: `ComplexRosatiCocycleUnit.unitCoordinate_surjective`, `frameValue_eq_transition_mul`;
Mathlib `TopCat.Sheaf.existsUnique_gluing'`. -/
theorem coordHom_surjective (U : Opens (ComplexPoint X)) : Function.Surjective (F.coordHom U) := by
  intro t
  have hq : ∀ x, (fun z : u.domain 0 (U ⊓ F.opens x) ↦
      t.val ⟨z.val, (inf_le_left : U ⊓ F.opens x ≤ U) z.2⟩ / F.scale x z.val) ∈
        u.cocycleSectionsOn (fun _ _ ↦ 1) (U ⊓ F.opens x) := by
    intro x
    refine ⟨?_, fun l z ↦ ?_⟩
    · obtain ⟨G, hG, hGv⟩ := t.2.1
      refine ⟨fun w ↦ G w * (F.scale x w)⁻¹,
        (hG.mono fun w hw ↦ (inf_le_left : U ⊓ F.opens x ≤ U) hw).mul
          (((F.differentiableOn x).mono fun w hw ↦
            (inf_le_right : U ⊓ F.opens x ≤ F.opens x) hw).inv
          (fun w hw ↦ F.ne_zero x w ((inf_le_right : U ⊓ F.opens x ≤ F.opens x) hw))),
        fun z ↦ ?_⟩
      change t.val ⟨z.val, _⟩ / F.scale x z.val = G z.val * (F.scale x z.val)⁻¹
      rw [hGv, div_eq_mul_inv]
    · have hzx : z.val ∈ u.domain 0 (F.opens x) := (inf_le_right : U ⊓ F.opens x ≤ F.opens x) z.2
      have ht := t.2.2 l ⟨z.val, (inf_le_left : U ⊓ F.opens x ≤ U) z.2⟩
      have hf := F.factor_eq hzx l
      have hb := F.ne_zero x z.val hzx
      have hbl := F.ne_zero x _ (F.shift_mem hzx l)
      change t.val (u.shift l ⟨z.val, (inf_le_left : U ⊓ F.opens x ≤ U) z.2⟩) /
          F.scale x (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l) =
        1 * (t.val ⟨z.val, (inf_le_left : U ⊓ F.opens x ≤ U) z.2⟩ / F.scale x z.val)
      rw [ht, hf]
      field_simp
  choose ψ hψ using fun x ↦
    ComplexRosatiCocycleUnit.unitCoordinate_surjective u (U ⊓ F.opens x) ⟨_, hq x⟩
  let σ : ∀ x, ((analytifyModules X).obj M).val.obj (op (U ⊓ F.opens x)) := fun x ↦
    (localSheafFrameCoordinate (F.frame x) (U ⊓ F.opens x) inf_le_right).symm (ψ x)
  have hσ : ∀ x (z : u.domain 0 (U ⊓ F.opens x)),
      frameValue u (F.frame x) inf_le_right (σ x) z =
        t.val ⟨z.val, (inf_le_left : U ⊓ F.opens x ≤ U) z.2⟩ / F.scale x z.val := by
    intro x z
    have h1 : ComplexRosatiCocycleFrames.frameCoeff (F.frame x) (U ⊓ F.opens x) inf_le_right (σ x) =
        ψ x := LinearEquiv.apply_symm_apply _ _
    have h2 := congrFun (congrArg Subtype.val (hψ x)) z
    change ComplexRosatiCocycleUnit.unitValue u
      (ComplexRosatiCocycleFrames.frameCoeff (F.frame x) (U ⊓ F.opens x) inf_le_right (σ x)) z = _
    rw [h1]
    exact h2
  have hcompat : ∀ x y,
      sectionRes (inf_le_left : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ U ⊓ F.opens x) (σ x) =
        sectionRes (inf_le_right : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ U ⊓ F.opens y) (σ y) := by
    intro x y
    have hWx : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ F.opens x := inf_le_left.trans inf_le_right
    have hWy : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ F.opens y := inf_le_right.trans inf_le_right
    apply ComplexRosatiCocycleFrames.frameCoeff_injective (F.frame x) _ hWx
    apply ComplexRosatiCocycleUnit.unitCoordinate_injective u
    refine Subtype.ext (funext fun z ↦ ?_)
    have hzx : z.val ∈ u.domain 0 (F.opens x) := hWx z.2
    have hzy : z.val ∈ u.domain 0 (F.opens y) := hWy z.2
    have e1 := frameValue_restrict u (F.frame x) inf_le_right
      (inf_le_left : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ U ⊓ F.opens x) (σ x) z
    have e2 := frameValue_eq_transition_mul u (F.frame x) (F.frame y) hWx hWy
      (sectionRes (inf_le_right : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ U ⊓ F.opens y) (σ y)) z
    have e3 := frameValue_restrict u (F.frame y) inf_le_right
      (inf_le_right : (U ⊓ F.opens x) ⊓ (U ⊓ F.opens y) ≤ U ⊓ F.opens y) (σ y) z
    have hg := transition_ne_zero u (F.frame x) (F.frame y) hzx hzy
    have hb := F.ne_zero x z.val hzx
    change frameValue u (F.frame x) hWx (sectionRes inf_le_left (σ x)) z =
      frameValue u (F.frame x) hWx (sectionRes inf_le_right (σ y)) z
    rw [e1, e2, e3, hσ, hσ, F.transition_mul x y z.val hzx hzy]
    field_simp
  have hcover : U ≤ ⨆ x, U ⊓ F.opens x := fun p hp ↦
    Opens.mem_iSup.mpr ⟨p, Opens.mem_inf.mpr ⟨hp, F.mem p⟩⟩
  obtain ⟨σ', hσ', -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (F := ⟨((analytifyModules X).obj M).val.presheaf, ((analytifyModules X).obj M).isSheaf⟩)
    (fun x ↦ U ⊓ F.opens x) U (fun _ ↦ homOfLE inf_le_left) hcover (sf := fun x ↦ σ x)
    (by intro x y; exact hcompat x y)
  refine ⟨σ', Subtype.ext (funext fun z ↦ ?_)⟩
  have e := F.coord_eq U σ' (u.cover z.val) inf_le_left inf_le_right z (F.mem_inf_self z)
  have hres : sectionRes (inf_le_left : U ⊓ F.opens (u.cover z.val) ≤ U) σ' = σ (u.cover z.val) :=
    hσ' (u.cover z.val)
  change F.coord U σ' z = t.val z
  rw [e, hres, hσ]
  exact div_mul_cancel₀ _ (F.ne_zero _ _ (F.mem_domain_self z.val))

/-- The cocycle coordinates of the Cousin frames, for their factor.
Source: `CousinFrames.coordHom` and its injectivity, surjectivity, restriction and scalar rules. -/
def toCoordinates : HasCocycleCoordinates X M u F.factor where
  sections U := AddEquiv.ofBijective (F.coordHom U) ⟨F.coordHom_injective U, F.coordHom_surjective U⟩
  restrict h s z := F.coord_restrict h s z
  smul U g s z := F.coord_smul U g s z

end CousinFrames

/-- **R2(b), filled.** Every invertible module has cocycle coordinates for some factor holomorphic and
nowhere zero in `z`: frames near every point, a solution of the multiplicative Cousin problem for
their transition functions on the cover, and the factor `scale (z + λ_l) / scale z`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Appendix B
(`H¹(V, 𝒪_V^*) = 0`, so every line bundle on `V/Λ` comes from a factor of automorphy), citation not
checked against the text. -/
theorem exists_hasCocycleCoordinates (hM : Scheme.Modules.IsInvertible M) :
    ∃ e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      (∀ l, Differentiable ℂ (e l)) ∧ (∀ l z, e l z ≠ 0) ∧
        Nonempty (HasCocycleCoordinates X M u e) := by
  obtain ⟨F⟩ := nonempty_cousinFrames u hM
  exact ⟨F.factor, F.factor_differentiable, F.factor_ne_zero, ⟨F.toCoordinates⟩⟩

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover.nonempty_cousinFrames
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover.exists_hasCocycleCoordinates
