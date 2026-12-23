module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuli
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameFibre
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridge
public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverBaseInstances

/-! # Checks for the paper's moduli space, its theta cover and the base hypotheses

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 and thm:transfer l.371; checked against source.

Named checks (this module imports only modules whose closure has no proof):
1. `discontinuous_map_leaves_component`: a map from `B` to the Noetherian space `Bool` that is not continuous and
   leaves the connected component of its value at `origin`. So M3b's continuity binder cannot be dropped.
2. `paperModuliClassifyingMap_left_fac` (M3): the classifying map into ℳ followed by the open immersion of ℳ into
   `MK` is the classifying map into `MK`.
3. `paperClassifyingMap_eq_comp_paperForget_of_continuous` (M3b feeding A1b): with `hmem` supplied by M3b from
   continuity alone, main's theta-type classifying map factors through ℳ.
4. `paperModuliClassifyingMap_factors_of_point_identities` (main's (a), A1b and A1a together): from the FLT point
   identities `hc`, `hq'` and W3's `hφpt`, the agreement `hagree` holds and the classifying map into ℳ factors through
   the theta cover `Hθ ×_M ℳ`.
5. `g34HModFamilyFibreIso_paperModuli_of_classifyingFibreIso` (A2 at the route (ii) conclusion): the conclusion shape
   of `g34HModFamilyFibreIso_paper_forgetFrameCarrier` at FLT's theta-type fine moduli `M`, with
   `classifyingFibreIso`, gives the H-mod family comparison at ℳ (through A1b and A2).
6. `flt_thetaCover_baseInstances_at_degree_three` (concrete instance): at `g = 1`, `δ = (3)`, `N = 2`, `n = 3` the
   base hypotheses hold at FLT's theta cover, together with the forget-frame map.
7. `hCycleLocallyConstant_at_paperModuli` (consumer contract): `G34PDBridge.g34_hCycleLocallyConstant_of_pd` at
   `M := paperModuli …`, with `hHMod` supplied by A2.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular NeronModelInfra
open GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Singular
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Program.G34Native.G34PaperModuli
open scoped Manifold ContDiff Topology

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)

variable {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
  {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)}

/-- **M3: the classifying map into ℳ lifts the classifying map into `MK`.** Followed by the open immersion of ℳ,
`paperModuliClassifyingMap` is `weilClassifyingMap`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked
against source); Mathlib `IsOpenImmersion.lift_fac`. -/
theorem paperModuliClassifyingMap_left_fac [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base) (m : B) :
    (paperModuliClassifyingMap ptK obj hQ w hmem m).left ≫ (paperModuliOpens ptK obj hQ w).ι =
      (weilClassifyingMap ptK obj hQ w m).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- **M3b feeding A1b: count condition (a) at ℳ from continuity alone.** With `hmem` supplied by
`weilClassifyingMap_mem_component` from continuity of the classifying map into `MK`, main's theta-type
classifying map (into FLT's theta-type fine moduli `M`) is the classifying map into ℳ followed by `paperForget`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 (checked against source); `weilClassifyingMap_mem_component`,
`paperClassifyingMap_eq_comp_paperForget`. -/
theorem paperClassifyingMap_eq_comp_paperForget_of_continuous [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hφpt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (ptK S s u).1 ≫ φ = (pt S s u.1).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hcont : Continuous (weilClassifyingMap ptK obj hQ w)) :
    G34PDBridge.paperClassifyingMap pt obj hQ =
      fun m ↦ paperModuliClassifyingMap ptK obj hQ w (weilClassifyingMap_mem_component ptK obj hQ w hcont) m ≫
        paperForget ptK obj hQ w φ hφ :=
  paperClassifyingMap_eq_comp_paperForget ptK φ hφ hφpt obj hQ w
    (weilClassifyingMap_mem_component ptK obj hQ w hcont)

/-- **Main's (a), A1b and A1a together: the classifying map into ℳ factors through the theta cover.** From the
point identity `hc` of the forget-frame map `c : Hθ ⟶ M` (to FLT's theta-type fine moduli `M`), B3's theta lift
`hq'` and W3's point identity `hφpt`, the agreement `hagree` of `paperCoverLift` holds, and the classifying map into
ℳ is the theta lift into `Hθ ×_M ℳ` followed by the cover map.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 (checked against source); `G34PDBridge.g34HMod_paperClassifyingMap_eq_comp`,
`paperClassifyingMap_eq_comp_paperForget`, `paperModuliClassifyingMap_eq_comp`. -/
theorem paperModuliClassifyingMap_factors_of_point_identities [TopologicalSpace.NoetherianSpace MK]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hφpt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (ptK S s u).1 ≫ φ = (pt S s u.1).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1) :
    ∃ hagree : ∀ m, q' m ≫ c =
        paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ,
      paperModuliClassifyingMap ptK obj hQ w hmem =
        fun m ↦ paperCoverLift ι c ptK obj hQ w φ hφ hmem q' hagree m ≫
          paperCoverMap ι c ptK obj hQ w φ hφ := by
  have hagree : ∀ m, q' m ≫ c =
      paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ := fun m ↦
    (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι c hc obj hQ q' hq') m).symm.trans
      (congrFun (paperClassifyingMap_eq_comp_paperForget ptK φ hφ hφpt obj hQ w hmem) m)
  exact ⟨hagree, paperModuliClassifyingMap_eq_comp ι c ptK obj hQ w φ hφ hmem q' hagree⟩

/-- **A2 at the route (ii) conclusion.** The conclusion shape of `g34HModFamilyFibreIso_paper_forgetFrameCarrier`
at FLT's theta-type fine moduli `M` (family `𝒜`, classifying map `paperClassifyingMap pt obj hQ`, fibre
identification `classifyingFibreIso 𝒜 e𝒜 obj hQ objIso`) gives the H-mod family comparison at ℳ, for the
base-changed family and the fibre identification that undoes the pasting iso and the equality of points of A1b.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 (checked against source); `paperClassifyingMap_eq_comp_paperForget`,
`g34HModFamilyFibreIso_paperModuli`; Mathlib `Iso.self_symm_id_assoc`. -/
theorem g34HModFamilyFibreIso_paperModuli_of_classifyingFibreIso [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hφpt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (ptK S s u).1 ≫ φ = (pt S s u.1).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (hcont : Continuous (paperModuliClassifyingMap ptK obj hQ w hmem))
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) 𝒜 (G34PDBridge.paperClassifyingMap pt obj hQ)
      (G34HModForgetFrameCarrier.classifyingFibreIso 𝒜 e𝒜 obj hQ objIso)) :
    G34PDBridge.G34HModFamilyFibreIso (paperModuli ptK obj hQ w)
      (b1_baseChange 𝒜 (paperForget ptK obj hQ w φ hφ).left)
      (paperModuliClassifyingMap ptK obj hQ w hmem)
      (fun m ↦ (b1_complexFiber_baseChangeIso 𝒜 (paperForget ptK obj hQ w φ hφ)
          (paperModuliClassifyingMap ptK obj hQ w hmem m)).symm ≪≫
        eqToIso (congrArg (fun t ↦ (b1_complexFiber (S := Over.mk πM) 𝒜 t).total)
          (congrFun (paperClassifyingMap_eq_comp_paperForget ptK φ hφ hφpt obj hQ w hmem) m)).symm ≪≫
        G34HModForgetFrameCarrier.classifyingFibreIso 𝒜 e𝒜 obj hQ objIso m) := by
  have key : ∀ (q q' : B → ComplexPoint (Over.mk πM)) (hq : q = q')
      (f : ∀ m : B, (b1_complexFiber 𝒜 (q m)).total ≅ ((F).univ m).X),
      G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) 𝒜 q f →
        G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) 𝒜 q'
          (fun m ↦ eqToIso (congrArg (fun t ↦ (b1_complexFiber (S := Over.mk πM) 𝒜 t).total)
            (congrFun hq m)).symm ≪≫ f m) := by
    rintro q _ rfl f hf
    simpa only [eqToIso_refl, Iso.refl_trans] using hf
  refine g34HModFamilyFibreIso_paperModuli ptK φ hφ obj hQ w hmem hcont 𝒜 _ ?_
  simpa only [Iso.self_symm_id_assoc] using
    key _ _ (paperClassifyingMap_eq_comp_paperForget ptK φ hφ hφpt obj hQ w hmem) _ hroute

/-- **Concrete instance of the base hypotheses.** At `g = 1`, `δ = (3)`, `N = 2`, `n = 3` (plane cubics with
level `3`), FLT's theta cover `ι : Hθ ⟶ H` is a closed immersion, `ι ≫ πH` is locally of finite type,
quasi-compact and separated, and a forget-frame map to FLT's theta-type fine moduli `M` exists.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked against
source); `forgetFrameCover_baseInstances_at_flt_moduli_complex`. -/
theorem flt_thetaCover_baseInstances_at_degree_three :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of ℂ)) (Hθ : Scheme.{0}) (ι : Hθ ⟶ H)
      (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of ℂ)),
      IsClosedImmersion ι ∧ LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom ∧
      QuasiCompact (Over.mk (ι ≫ πH)).hom ∧ IsSeparated (Over.mk (ι ≫ πH)).hom ∧
      Nonempty (Over.mk (ι ≫ πH) ⟶ Over.mk πM) := by
  obtain ⟨H, πH, -, Hθ, ι, M, πM, -, -, hιc, -, -, -, h12, h13, h14, -, -, c, -⟩ :=
    Library.Families.forgetFrameCover_baseInstances_at_flt_moduli_complex (g := 1) (N := 2) (n := 3)
      (fun _ : Fin 1 ↦ 3) (by simp) (Equiv.funUnique (Fin 1) (ZMod 3)).symm le_rfl
  exact ⟨H, πH, Hθ, ι, M, πM, hιc, h12, h13, h14, ⟨c⟩⟩

/-- **Consumer contract: row 47 at ℳ.** `G34PDBridge.g34_hCycleLocallyConstant_of_pd` at `M := paperModuli …`,
`relativeA := b1_baseChange relativeA (paperForget …).left`, `q := paperModuliClassifyingMap …` and
`fibreIso := fibreIsoℳ`, with `hHMod` supplied by A2 from the comparison at FLT's theta-type fine moduli `M`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and §6, proof
of Lemma 6.1 (lem:locus, TeX l.359; checked against source); `g34HModFamilyFibreIso_paperModuli`,
`G34PDBridge.g34_hCycleLocallyConstant_of_pd`. -/
theorem hCycleLocallyConstant_at_paperModuli [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (hcont : Continuous (paperModuliClassifyingMap ptK obj hQ w hmem))
    (relativeA : RelativeAbelianScheme M)
    (fibreIsoℳ : ∀ m : B, (b1_complexFiber (S := paperModuli ptK obj hQ w)
      (b1_baseChange relativeA (paperForget ptK obj hQ w φ hφ).left)
        (paperModuliClassifyingMap ptK obj hQ w hmem m)).total ≅ ((F).univ m).X)
    (h : G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) relativeA
      (fun m ↦ paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ)
      (fun m ↦ b1_complexFiber_baseChangeIso relativeA (paperForget ptK obj hQ w φ hφ)
        (paperModuliClassifyingMap ptK obj hQ w hmem m) ≪≫ fibreIsoℳ m))
    (hPD2 : Library.Hilbert.FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass)
    (hPD3 : Library.Hilbert.FlatFamilyFibreClassProps.PD3ComparisonNatural)
    (hPD4 : G34PDBridge.G34PD4LatticeCylinderMark)
    (hPD6 : G34PDBridge.G34PD6FrameCoherent)
    (hPullback : Library.Hilbert.FlatFamilyFibreClassProps.ComplexPointsPullbackHomeomorph)
    (cycleIndex : Type) (cycleDim : cycleIndex → ℕ) (cycleSpace : cycleIndex → Type)
    [cycleTopology : ∀ i, TopologicalSpace (cycleSpace i)]
    [cycleCharts : ∀ i, ChartedSpace (Fin (cycleDim i) → ℂ) (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → topBettiL.fiber origin)
    (wordLength : cycleIndex → ℕ)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData)
    (hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (hSlot : G34PDBridge.G34PDSlotRealization (paperModuli ptK obj hQ w)
      (b1_baseChange relativeA (paperForget ptK obj hQ w φ hφ).left)
      (paperModuliClassifyingMap ptK obj hQ w hmem) fibreIsoℳ cycleProjection wordLength cycleIdeal)
    (hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j))) :
    ∀ i, IsLocallyConstant (cycleClass i) :=
  G34PDBridge.g34_hCycleLocallyConstant_of_pd hPD2 hPD3 hPD4 hPD6 hPullback (paperModuli ptK obj hQ w)
    (b1_baseChange relativeA (paperForget ptK obj hQ w φ hφ).left)
    (paperModuliClassifyingMap ptK obj hQ w hmem) fibreIsoℳ cycleIndex cycleDim cycleSpace cycleProjection
    cycleClass wordLength cycleIdeal hCycleHolomorphic
    (g34HModFamilyFibreIso_paperModuli ptK φ hφ obj hQ w hmem hcont relativeA fibreIsoℳ h) hSlot hCycleClass

/-- **Falsifier: M3b needs continuity.** The indicator of `origin`, a map from `B` to the finite (so
Noetherian) discrete space `Bool`, is not continuous, and at a second point of `B` its value leaves the connected
component of its value at `origin`. `B` is open in `ℂ¹⁶` and contains `0`, so it has a second point.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (`ℋₙ` connected;
checked against source); `wtr_periodSet_convex`; Mathlib `IsClopen.connectedComponent_subset`. -/
theorem discontinuous_map_leaves_component :
    ∃ ind : B → Bool, ¬ Continuous ind ∧ ∃ m : B, ¬ (ind m ∈ connectedComponent (ind origin)) := by
  classical
  obtain ⟨z, hzD, hz0⟩ : ∃ z ∈ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)), z ≠ 0 := by
    have hD : ∀ᶠ z in 𝓝[≠] (0 : Fin (4 ^ 2) → ℂ), z ∈ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) ∧ z ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds
        (Filter.eventually_of_mem ((wtr_Domain 4).isOpen.mem_nhds (wtr_zero_mem 4)) fun z hz ↦ hz)).and
        (eventually_mem_nhdsWithin.mono fun z hz ↦ Set.mem_compl_singleton_iff.mp hz)
    obtain ⟨z, hz⟩ := hD.exists
    exact ⟨z, hz.1, hz.2⟩
  let ind : B → Bool := fun m ↦ decide (m = origin)
  have h1 : ind origin = true := decide_eq_true (Eq.refl _)
  have h2 : ind ⟨z, hzD⟩ = false := decide_eq_false fun hx ↦ hz0 (Subtype.mk.inj hx)
  have hm : ¬ (ind ⟨z, hzD⟩ ∈ connectedComponent (ind origin)) := by
    rw [h1, h2]
    intro hx
    have hsub := (isClopen_discrete ({true} : Set Bool)).connectedComponent_subset (Set.mem_singleton true)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp (hsub hx))
  refine ⟨ind, fun hf ↦ hm ?_, ⟨z, hzD⟩, hm⟩
  have hB : ContractibleSpace B := by
    have hconv : Convex ℝ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) := by
      rw [wtr_domain_coe]
      exact wtr_periodSet_convex 4
    exact hconv.contractibleSpace ⟨0, wtr_zero_mem 4⟩
  exact (isPreconnected_range hf).subset_connectedComponent (Set.mem_range_self origin)
    (Set.mem_range_self _)

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks

section AxiomAudit

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.componentOpens
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperModuliOpens
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperModuli
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperForget
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.objPair
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.weilClassifyingMap
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperModuliClassifyingMap
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.weilClassifyingMap_mem_component
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperClassifyingMap_eq_comp_paperForget
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.g34HModFamilyFibreIso_paperModuli
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperCover
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperCoverMap
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperCoverLift
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuli.paperModuliClassifyingMap_eq_comp
#print axioms HodgeLean.Foundations.Library.Families.thetaCover_locallyOfFiniteType
#print axioms HodgeLean.Foundations.Library.Families.thetaCover_quasiCompact
#print axioms HodgeLean.Foundations.Library.Families.thetaCover_isSeparated
#print axioms HodgeLean.Foundations.Library.Families.forgetFrameCover_baseInstances_at_flt_moduli_complex
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.discontinuous_map_leaves_component
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.paperModuliClassifyingMap_left_fac
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.paperClassifyingMap_eq_comp_paperForget_of_continuous
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.paperModuliClassifyingMap_factors_of_point_identities
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.g34HModFamilyFibreIso_paperModuli_of_classifyingFibreIso
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.flt_thetaCover_baseInstances_at_degree_three
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliChecks.hCycleLocallyConstant_at_paperModuli

end AxiomAudit

end
