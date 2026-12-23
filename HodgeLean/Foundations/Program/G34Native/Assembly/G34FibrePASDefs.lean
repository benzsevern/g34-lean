module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibres
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

/-! # A2-W, U3a: an FLT polarised abelian scheme of theta type on each G34 fibre (definitions and assembly)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (the polarized fibres that `ℳ` parametrizes) and lem:locus
l.354-360 (the fibre over a point).

- `g34FibrePAS_target n`: every G34 fibre carries an FLT `PolarisedAbelianScheme` of
  dimension `8`, `h⁰ = g34N + 1` and level `n`, of theta type `g34Delta`.
- `g34FibreGrpObj`, `g34FibreIsCommMonObj`: the fibre's group object on `Over.mk` of its structure morphism.
- `g34Fibre_topologicalKrullDim` (body): each fibre has topological Krull dimension `8`.
- `g34FibrePrincipalPolarisation_target` (U3a-P): each fibre has a principal polarization, an invertible
  sheaf `L`, ample by sections, with `h⁰(L) = 1` on geometric fibres (the Riemann form is unimodular).
- `g34FibreThetaPolarisation_target n` (U3a-T): the theta polarization `L³` on each fibre, embedding by its sections
  with `h⁰ = 3⁸` on geometric fibres, of theta type `g34Delta` with every level-`n` basis.
- `g34FibreThetaPolarisation_of_targets` (body): U3a-T from U3a-P and the generic cube targets U3a-V, U3a-R and
  U3a-Θ (`PolarisedAbelianSchemeOfGrpObjDefs`).
- `g34FibrePAS_of_targets` (body): the U3a target from U3a-T and the generic level-basis target
  `exists_levelBasis_complex_target` (U3a-L), for `0 < n`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34PaperModuliA2W

open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj

/-- The group object of a G34 fibre on `Over.mk` of its structure morphism (the fibre's own `GrpObj`).
Source: `g32t_Sixfold.grp` (`HodgeLean/Papers/WeilIsogenyInterfaces.lean`); Mathlib `Over.mk`. -/
instance g34FibreGrpObj (m : B) : GrpObj (Over.mk ((F).univ m).X.hom) :=
  inferInstanceAs (GrpObj ((F).univ m).X)

/-- The group object of a G34 fibre on `Over.mk` of its structure morphism is commutative.
Source: `g32t_Sixfold.comm` (`HodgeLean/Papers/WeilIsogenyInterfaces.lean`). -/
instance g34FibreIsCommMonObj (m : B) : IsCommMonObj (Over.mk ((F).univ m).X.hom) :=
  inferInstanceAs (IsCommMonObj ((F).univ m).X)

/-- **Each G34 fibre has topological Krull dimension `8` (body).**
Source: `weil_period_fibre_dimension` and `boundary_g34_universalFamily_fibres` (Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.1, as cited there); `topologicalKrullDim_eq_of_dim`. -/
theorem g34Fibre_topologicalKrullDim (m : B) :
    topologicalKrullDim ((F).univ m).X.left = ((8 : ℕ) : WithBot ℕ∞) := by
  refine topologicalKrullDim_eq_of_dim (by norm_num) ?_
  rw [boundary_g34_universalFamily_fibres]
  exact weil_period_fibre_dimension 3 1 (by norm_num) m

/-- U3a target (lattice-dependent): every G34 fibre carries a polarised abelian scheme structure of FLT type
`g34Delta` (group law from `GrpObj`, level basis from `FixedMarkings`, `pol = O(1)` of `b5_model`). Source: G34
v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked against source); Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), Thm. 4.5.1 and §3.6 (citation not checked against the text); Mumford, "On the
equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (citation not checked against the text). -/
def g34FibrePAS_target (n : ℕ) : Prop :=
  ∀ m : B, ∃ X : PolarisedAbelianScheme 8 (g34N + 1) n ℂ,
    PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ X ∧ Nonempty (Over.mk X.f ≅ ((F).univ m).X)

/-- **U3a-P target (G34): a principal polarization on each fibre.** The G34 fibre at `m` carries an invertible sheaf
`L`, ample by sections, with `h⁰(L) = 1` on every geometric fibre: the line bundle of the unimodular Riemann form
`weil_period_E (weil_period_diag 3 1)` (diagonal coefficients `±1`, `g34_riemannForm_diag`), algebraized. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.5 (Appell–Humbert), Thm. 3.2.7 and Cor. 3.2.8
(`h⁰(L) = Pf(E)` for positive `H`) and Thm. 4.5.1 (citation not checked against the text); Serre, "Géométrie
algébrique et géométrie analytique", Ann. Inst. Fourier 6 (1956), §12, Thm. 3 (GAGA; citation not checked against
the text). -/
def g34FibrePrincipalPolarisation_target : Prop :=
  ∀ m : B, ∃ L : ((F).univ m).X.left.Modules, Scheme.Modules.IsInvertible L ∧
    IsAmpleBySections L ((F).univ m).X.hom ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
      Scheme.Modules.geomFibreH0Finrank ((F).univ m).X.hom L k sk = 1

/-- **U3a-T (the theta polarization on each fibre).** On the G34 fibre at `m` there is an invertible sheaf `pol` (the
cube `L³` of the principal polarization, the `O(1)` of `b5_model`) that embeds the fibre by its sections and has
`h⁰ = 3⁸ = g34N + 1` on every geometric fibre, such that for every level-`n` basis `P` the FLT structure
`polarisedAbelianSchemeOfGrpObj` with this `pol` is of theta type `g34Delta = (3, …, 3)`. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), Thm. 4.5.1, Thm. 3.6.1 and §6.4 (citation not checked against the text);
Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (citation not checked against
the text). -/
def g34FibreThetaPolarisation_target (n : ℕ) : Prop :=
  ∀ m : B, ∃ (pol : ((F).univ m).X.left.Modules) (hinv : Scheme.Modules.IsInvertible pol)
    (hva : Scheme.Modules.ClosedImmersionBySections pol ((F).univ m).X.hom)
    (hfin : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
      Scheme.Modules.geomFibreH0Finrank ((F).univ m).X.hom pol k sk = g34N + 1),
    ∀ (P : Fin (2 * 8) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) ((F).univ m).X.hom)
      (hP : IsLevelBasis (relativeGroupLawOfGrpObj ℂ ((F).univ m).X.hom) 8 n P),
      PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ
        (polarisedAbelianSchemeOfGrpObj ((F).univ m).X.hom (g34Fibre_topologicalKrullDim m) (g34N + 1) n P hP
          pol hinv hva hfin)

/-- **U3a-T (body): the theta polarization from U3a-P and the generic cube targets.** For the principal polarization
`L` of U3a-P, `pol = L³` is invertible (`isInvertible_tensorPow`), embeds by its sections (U3a-V), has
`h⁰ = 3⁸ = g34N + 1` (U3a-R) and is of theta type `g34Delta` with every level basis (U3a-Θ).
Source: `closedImmersionBySections_tensorPow_three_target`, `geomFibreH0Finrank_tensorPow_three_target`,
`thetaTypeLocally_tensorPow_three_target` (`PolarisedAbelianSchemeOfGrpObjDefs`); `isInvertible_tensorPow`
(`HilbertCohomologyInputsProofs`). -/
theorem g34FibreThetaPolarisation_of_targets (hP : g34FibrePrincipalPolarisation_target)
    (hV : closedImmersionBySections_tensorPow_three_target) (hR : geomFibreH0Finrank_tensorPow_three_target)
    (hΘ : thetaTypeLocally_tensorPow_three_target) (n : ℕ) : g34FibreThetaPolarisation_target n := by
  intro m
  obtain ⟨L, hL, hamp, h1⟩ := hP m
  have hN : 3 ^ 8 = g34N + 1 := rfl
  have hinv : Scheme.Modules.IsInvertible (L.tensorPow 3) :=
    HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs.isInvertible_tensorPow hL 3
  have hva := hV ((F).univ m).X.hom L hL hamp
  have hfin : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
      Scheme.Modules.geomFibreH0Finrank ((F).univ m).X.hom (L.tensorPow 3) k sk = g34N + 1 :=
    fun k _ _ sk ↦ (hR ((F).univ m).X.hom (g34Fibre_topologicalKrullDim m) L hL hamp h1 k sk).trans hN
  exact ⟨L.tensorPow 3, hinv, hva, hfin, fun P hPl ↦
    hΘ ((F).univ m).X.hom (g34Fibre_topologicalKrullDim m) hN L hL hamp h1 hinv hva hfin n P hPl⟩

/-- **U3a (body): the U3a target from U3a-L and U3a-T.** At a level `n > 0`, a level basis of each fibre (generic
target `exists_levelBasis_complex_target`) and the theta polarization (`g34FibreThetaPolarisation_target`) give the
FLT structure `polarisedAbelianSchemeOfGrpObj`, of theta type `g34Delta`, whose total space is the fibre.
Source: `polarisedAbelianSchemeOfGrpObj` (`PolarisedAbelianSchemeOfGrpObjDefs`). -/
theorem g34FibrePAS_of_targets {n : ℕ} (hn : 0 < n) (hL : exists_levelBasis_complex_target)
    (hT : g34FibreThetaPolarisation_target n) : g34FibrePAS_target n := by
  intro m
  obtain ⟨pol, hinv, hva, hfin, hθ⟩ := hT m
  obtain ⟨P, hP⟩ := hL ((F).univ m).X.hom (g34Fibre_topologicalKrullDim m) n hn
  exact ⟨_, hθ P hP, ⟨Over.isoMk (Iso.refl _) (Category.id_comp _)⟩⟩

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34Fibre_topologicalKrullDim
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34FibreThetaPolarisation_of_targets
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34FibrePAS_of_targets
