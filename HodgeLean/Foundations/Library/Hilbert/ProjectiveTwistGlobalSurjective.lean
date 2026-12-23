module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafSerreVanishing
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentImage
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeKernel
public import HodgeLean.Foundations.Program.G32Native.PairedConormalGlobalSectionLift

@[expose] public section

/-! # Global sections of a twisted epimorphism on projective space

For a Noetherian ring `R` and an epimorphism `φ : F ⟶ G` of quasi-coherent modules on
`ℙⁿ_R = Proj R[X₀, …, Xₙ]` with `F` of finite type, the map on global sections of
`φ ⊗ O(d)` is surjective for every large `d`. The kernel of `φ` is coherent, Serre vanishing
kills its first Čech cohomology on the standard cover after a large twist, and the long exact
sequence lifts every global section. This is the Serre-vanishing step of unit U1b of the
H-hilb split.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For an epimorphism of quasi-coherent modules on `ℙⁿ_R`, `R` Noetherian, with finite-type source,
the global sections of the `d`-th twist are surjective for `d ≫ 0`. Source: Hartshorne, Algebraic
Geometry (1977), Theorem III.5.2(b) and the proof of Prop. II.5.15 (citation not checked against the
text); Stacks Project (2026), Tag 01YR, §30.14 (citation not checked against the text). -/
theorem projSpace_twist_sections_surjective_eventually
    (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    {F G : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules}
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) F]
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) G]
    (φ : F ⟶ G) [Epi φ] :
    ∃ c : ℕ, ∀ d ≥ c,
      Function.Surjective ((φ ▷ (ProjSpace.twistingSheaf R n).tensorPow d).app ⊤) := by
  let X := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π R n)
  let L := ProjSpace.twistingSheaf R n
  haveI hKqc : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (kernel φ) :=
    SheafOfModules.isQuasicoherent_kernel_native (X := X) φ
  haveI hKft : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) (kernel φ) :=
    SheafOfModules.isFiniteType_kernel_on_locallyNoetherian (X := X) φ
  obtain ⟨c, hc⟩ := @ProjSpace.exists_twisting_bound_subsingleton_HSucc R _ n _ (kernel φ) hKqc hKft
  refine ⟨c, fun d hd => ?_⟩
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel φ
      mono_f := inferInstance
      epi_g := inferInstance }
  have : (tensorRight (L.tensorPow d)).IsLeftAdjoint := inferInstance
  have : PreservesFiniteLimits (tensorRight (L.tensorPow d)) :=
    (ProjSpace.isInvertible_twistingSheaf R n).tensorRight_tensorPow_preservesFiniteLimits d
  let T : ShortComplex X.Modules := S.map (tensorRight (L.tensorPow d))
  have hT : T.ShortExact := hS.map_of_exact (tensorRight (L.tensorPow d))
  haveI : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) T.X₂ :=
    ProjSpace.isQuasicoherent_tensor_twistingSheaf R n F d
  haveI : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) T.X₃ :=
    ProjSpace.isQuasicoherent_tensor_twistingSheaf R n G d
  haveI : IsSeparated ((𝟙 X) ≫ ProjSpace.π R n) := by
    rw [Category.id_comp]
    infer_instance
  haveI : Subsingleton ((Scheme.Modules.toOModulePresheaf ((𝟙 X) ≫ ProjSpace.π R n) T.X₁).HSucc
      (ProjSpace.stdCoverPullback (𝟙 X)) 0) := hc d hd 0
  exact HodgeLean.Foundations.Program.G32Native.paired_global_sections_surjective_of_cech_h1
    ((𝟙 X) ≫ ProjSpace.π R n) (ProjSpace.stdCoverPullback (𝟙 X)) T hT

example (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (F : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) F] :
    ∃ c : ℕ, ∀ d ≥ c,
      Function.Surjective ((𝟙 F ▷ (ProjSpace.twistingSheaf R n).tensorPow d).app ⊤) :=
  projSpace_twist_sections_surjective_eventually R n (𝟙 F)

#print axioms projSpace_twist_sections_surjective_eventually

end HodgeLean.Foundations.Library.Hilbert
