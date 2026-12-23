module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
public import HodgeLean.Foundations.Library.Families.ThetaFramedForget
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective
public import Mathlib.Topology.Homotopy.Lifting

/-! # A2-W, U4a from its steps (body)

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150; checked against source. Steps: a holomorphic map `q'` to
the cover whose composite with `κ` classifies, and holomorphy of the period/classifying map; lift through the finite
étale `κ` over contractible `B`.

- `g34HolomorphicThetaPoint_of_targets`: U4a from U4a-1 (`g34HolomorphicClassifyingMap_target`) and U4a-2
  (`forgetFrame_analyticCovering_target` at `g34Delta`). The proof does not use the given `M`: it takes FLT's
  quasi-projective theta-type fine moduli `M₀` (so `M₀` is of finite type, quasi-compact and separated over `ℂ`),
  the forget-frame map `κ₀ : Hθ ⟶ M₀` of the base (`forgetFrame_classifyingMap`), the holomorphic classifying map
  `c : B → M₀(ℂ)` of U4a-1, and lifts `c` through the covering map `κ₀` with Mathlib's
  `IsCoveringMap.existsUnique_continuousMap_lifts` (`B` is contractible, so simply connected). U4a-2 makes the lift
  holomorphic. At each `m` the framed object at the lifted point is theta-adapted, of theta type (U1), classified by
  the given `κ` (by `hκ`) and isomorphic to the G34 fibre.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34PaperModuliA2W

open G34HModFamilyIso

/-- **U4a from U4a-1 and U4a-2 (body).** The holomorphic theta point of U4a exists for every `3 ≤ n` and frame
index `e`, given the holomorphic classifying map (U4a-1) and the analytic covering property of the forget-frame map
at `g34Delta` (U4a-2). Source: Hatcher, *Algebraic Topology* (2002), Prop. 1.33 (lifting
criterion), as Mathlib `IsCoveringMap.existsUnique_continuousMap_lifts`; FLT port at 6e837e75,
`AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`
(statement checked against source); `Library.Families.forgetFrame_classifyingMap`. -/
theorem g34HolomorphicThetaPoint_of_targets {n : ℕ} (hn : 3 ≤ n)
    (e : Fin (g34N + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i)))
    (hC : g34HolomorphicClassifyingMap_target n hn)
    (hK : forgetFrame_analyticCovering_target (n := n) g34Delta e) :
    g34HolomorphicThetaPoint_target n hn e := by
  intro H πH ptH hH Hθ ι hιc _ _ _ hιθ M πM pt hM κ hκ
  have hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : IsUnit ((g34N + 1 : ℕ) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  obtain ⟨M₀, πM₀, pt₀, hM₀, hsep, hqc, hfp, -, -⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective 8 g34N n g34Delta
      g34Delta_prod hn ℂ hn' hd
  have hprim := Complex.isPrimitiveRoot_exp (g34N + 1) (Nat.succ_ne_zero _)
  obtain ⟨c₀, hc₀w, hc₀⟩ := Library.Families.forgetFrame_classifyingMap g34Delta g34Delta_prod e _
    hprim.pow_eq_one
    (fun j hj0 hjN ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm))
    hH ι (fun S _ s X y hy ↦ (hιθ S s X).2 ⟨y, hy⟩) hM₀
  have : LocallyOfFinitePresentation (Over.mk πM₀).hom := hfp
  have : LocallyOfFiniteType (Over.mk πM₀).hom := inferInstance
  have : QuasiCompact (Over.mk πM₀).hom := hqc
  have : IsSeparated (Over.mk πM₀).hom := hsep
  obtain ⟨c, hchol, hccl⟩ := hC hM₀
  obtain ⟨hcov, hsurj, hlift⟩ := hK hH ι hιc hιθ hM₀ (Over.homMk c₀ hc₀w)
    (fun S _ s X hX y hy ↦ hc₀ S s X hX y hy)
  have := contractibleSpace_domain
  have : LocallyPathConnectedSpace B :=
    (wtr_Domain 4).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨y₀, hy₀⟩ := hsurj (c origin)
  obtain ⟨q', ⟨-, hq'⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨c, hchol.1⟩ origin y₀ hy₀
  refine ⟨q', hlift _ q' q'.continuous (by rw [hq']; exact hchol), fun m ↦ ?_⟩
  have hpt : ((q' m).left ≫ ι) ≫ πH = 𝟙 _ := by
    have h := Over.w (q' m)
    simpa using h
  obtain ⟨Y, hY⟩ := hH.pt_surjective ℂ (𝟙 _) ⟨(q' m).left ≫ ι, hpt⟩
  have hYι : (q' m).left ≫ ι = (ptH ℂ (𝟙 _) Y).1 := by rw [hY]
  have hθ : Y.IsThetaAdapted g34Delta e := (hιθ ℂ (𝟙 _) Y).2 ⟨(q' m).left, hYι⟩
  have hT := thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod e Y hθ
  refine ⟨⟨Y.toPolarisedAbelianScheme, hT⟩, hκ ℂ (𝟙 _) Y hT (q' m).left hYι, ?_⟩
  obtain ⟨X, hX, ⟨hXZ⟩⟩ := hccl m
  have h1 : (q' m).left ≫ c₀ = (pt₀ ℂ (𝟙 _) ⟨Y.toPolarisedAbelianScheme, hT⟩).1 := hc₀ ℂ (𝟙 _) Y hT _ hYι
  have h2 : (q' m).left ≫ c₀ = (c m).left := congrArg (fun z ↦ z.left) (congrFun hq' m)
  have heq : pt₀ ℂ (𝟙 _) ⟨Y.toPolarisedAbelianScheme, hT⟩ = pt₀ ℂ (𝟙 _) X :=
    Subtype.ext (h1.symm.trans (h2.trans hX))
  obtain ⟨e', he', -⟩ := hM₀.pt_injective ℂ (𝟙 _) _ _ heq
  exact ⟨Over.isoMk (f := Over.mk _) (g := Over.mk X.val.f) e' he' ≪≫ hXZ⟩

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34HolomorphicThetaPoint_of_targets
