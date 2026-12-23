module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.LocallyConstant.Basic

/-! # A2-W, U1 and U2: binders 22 and 28 of the route (ii) supplier

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 and lem:locus l.354-360.

- U1 `thetaTypeLocally_of_thetaAdapted_complex`: a theta-adapted framed object over `ℂ` is of theta type (FLT's
  `thetaTypeLocally_of_isThetaAdapted` at `ζ = exp(2πi/(N+1))`, `s = 𝟙`). This is binder 22 (`hQ`) from
  theta-adaptedness.
- U2 `g34FibreTransport_origin`, `markedComparison_origin`, `g34FibreIsoMarked_of_locallyConstant` and
  `hMarked_of_comparisonLocallyConstant`: since `B` is contractible, local constancy of the marked comparison gives
  the data condition `G34FibreIsoMarked`, which is binder 28 (`hMarked`).
The statements are generic in the lattice. Not landed here (they wait for that
ruling): U0 (`g34Delta`, `g34N`, the frame index), U3/U4 (the theta lift) and U6 (`routeII_at_flt_cover`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

namespace G34PaperModuliA2W

open G34HModFamilyIso

/-! ### U1: binder 22 from theta-adaptedness -/

/-- U1 (body): a theta-adapted framed object over `ℂ` is of theta type.
Source: FLT port at 6e837e75, `AlgebraicGeometry.FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted`
(statement checked against source); Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966),
§1 (theta groups; citation not checked against the text). -/
theorem thetaTypeLocally_of_thetaAdapted_complex {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (X : FramedPolarisedAbelianScheme g N n ℂ) (hX : X.IsThetaAdapted δ e) :
    PolarisedAbelianScheme.ThetaTypeLocally δ ℂ X.toPolarisedAbelianScheme := by
  have hN : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hprim := Complex.isPrimitiveRoot_exp (N + 1) hN
  exact FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e ℂ _ hprim.pow_eq_one
    (fun j hj0 hjN ↦ isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm))
    ℂ (𝟙 _) X hX

/-! ### U2: binder 28 from local constancy of the marked comparison -/

/-- U2 (body): a normalized fibre transport is the identity at `origin`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source);
`G34HModFamilyIso.g34FibreTransport`, `Point.map_comp_apply`. -/
theorem g34FibreTransport_origin (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _) :
    g34FibreTransport M relativeA q fibreIso φ origin = Homeomorph.refl _ := by
  refine Homeomorph.ext fun y ↦ ?_
  change Point.map (fibreIso origin).hom (φ origin (Point.map (fibreIso origin).inv y)) = y
  rw [hφ, Homeomorph.refl_apply, id_eq, ← Point.map_comp_apply, Iso.inv_hom_id, Point.map_id]

/-- U2 (body): at `origin` the marked comparison of a normalized transport is evaluation.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source);
`RationalSheafComparison.sheafPullback_id`, `g34FibreTransport_origin`. -/
theorem markedComparison_origin (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _) (f : weil_period_Lattice (Fin 4 ⊕ Fin 4) →+ ℚ)
    (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    markedComparison M relativeA q fibreIso φ origin f l = f l := by
  have hid : homeoHom (g34FibreTransport M relativeA q fibreIso φ origin) = 𝟙 _ := by
    rw [g34FibreTransport_origin M relativeA q fibreIso φ hφ]
    exact TopCat.ext fun _ ↦ rfl
  unfold markedComparison
  rw [hid]
  refine (congrArg (fun y ↦ abelianPeriodEquiv ((F).univ origin).X y (FixedMarkings origin l))
    (HodgeLean.Topology.RationalSheafComparison.sheafPullback_id _ 1 _)).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  simp

/-- U2 / MK-1 (body): local constancy of the marked comparison gives the data condition.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source);
Mathlib `IsLocallyConstant.apply_eq_of_preconnectedSpace`; `G34HModFamilyIso.contractibleSpace_domain`. -/
theorem g34FibreIsoMarked_of_locallyConstant (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (hlc : IsLocallyConstant (markedComparison M relativeA q fibreIso φ)) :
    G34FibreIsoMarked M relativeA q fibreIso φ := by
  have := contractibleSpace_domain
  intro m x l
  obtain ⟨f, hf⟩ : ∃ f : weil_period_Lattice (Fin 4 ⊕ Fin 4) →+ ℚ,
      f = (abelianPeriodEquiv ((F).univ m).X x).comp (FixedMarkings m).toAddMonoidHom := ⟨_, rfl⟩
  have hx : (abelianPeriodEquiv ((F).univ m).X).symm
      (f.comp (FixedMarkings m).symm.toAddMonoidHom) = x := by
    rw [LinearEquiv.symm_apply_eq]
    refine AddMonoidHom.ext fun v ↦ ?_
    simp [hf]
  have h := congrFun (congrFun (hlc.apply_eq_of_preconnectedSpace m origin) f) l
  rw [markedComparison_origin M relativeA q fibreIso φ hφ f l] at h
  unfold markedComparison at h
  rw [hx] at h
  rw [h, hf]
  simp

/-- U2 (body): the binder-28 shape.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source);
`g34FibreIsoMarked_of_locallyConstant`. -/
theorem hMarked_of_comparisonLocallyConstant (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (h : ComparisonLocallyConstant M relativeA q fibreIso) :
    ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber relativeA (q m)).total,
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
            Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
      G34FibreIsoMarked M relativeA q fibreIso φ :=
  fun φ h0 hΦ ↦ g34FibreIsoMarked_of_locallyConstant M relativeA q fibreIso φ h0 (h φ h0 hΦ)

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native
