module

public import HodgeLean.Foundations.Library.SheafLocalSystem.GroupCohomology
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicDefs
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

/-!
# Shrinking the punctured disc does not change `H¹` with local-system coefficients (foundation F-C of unit C10)

PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is
[DW1, Lemma 2.2 and Theorem 2.5]"), read through DW1 §1.3, proof of Lemma 1.2 (arXiv:math/0310139v2, p. 5: the
groups `Hⁿ(U_i^*, 𝒱|_{U_i^*})` "do not change if we shrink the disk `U_i`", with
`Hⁿ⁻¹(U_i^*, 𝒱) ≅ Hⁿ⁻¹(π₁(U_i^*), V)`).
Hatcher, *Algebraic Topology* (2002), §1.1, Prop. 1.18 and §1.3 (homotopy equivalences induce isomorphisms
on `π₁`; the punctured disc and its covering by a half-plane; citation not checked against the text).

`sheafH1Comap_puncturedDiscRestrict_injective`: for a rational local system `L` on the punctured unit disc and
`r > 0`, the pullback `H¹(D*, L) → H¹(D*_r, L)` to the punctured disc of radius `r` is injective. Route (DW1's):

* both discs satisfy the hypotheses of unit C9's comparison `sheafH1_localSystem_equiv_groupCohomology` (they are
  homeomorphic to `{0 < |z| < s}`, path-connected and locally path-connected, and covered by the half-plane
  `{Re w < log s}` through `exp`, which is convex, hence contractible);
* by its naturality, `sheafH1Comap` is the map on group cohomology along `π₁(D*_r) → π₁(D*)`;
* the inclusion `D*_r → D*` is a homotopy equivalence (scaling by `min r 1`), so the map on `π₁` is surjective, and
  the map on first group cohomology along a surjection with a bijective coefficient map is injective
  (`groupCohomology_map_one_injective`).

General topology and group cohomology, no family or paper object.
-/

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

/-- The inclusion of the punctured disc `{0 < |z| < r}` (inside the punctured unit disc) into the punctured unit
disc.
Source: Mathlib `continuous_subtype_val`. -/
def puncturedDiscRestrict (r : ℝ) :
    C({z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r}, puncturedUnitDisc) :=
  ⟨Subtype.val, continuous_subtype_val⟩

namespace PuncturedDiscRadius

/-! ### First group cohomology along a surjection -/

/-- The map on first group cohomology along a surjective group homomorphism, with a bijective coefficient map, is
injective.
Source: Mathlib `groupCohomology.H1π_comp_map`, `groupCohomology.H1π_eq_zero_iff`; Brown, *Cohomology of Groups*,
GTM 87 (1982), ch. IV, §2 (1-cocycles and coboundaries; citation not checked against the text). -/
theorem groupCohomology_map_one_injective {k G H : Type} [CommRing k] [Group G] [Group H]
    {A : Rep k G} {B : Rep k H} (φ : H →* G) (hφ : Function.Surjective φ) (ψ : Rep.res φ A ⟶ B)
    (hψ : Function.Bijective ψ.hom) : Function.Injective (groupCohomology.map φ ψ 1).hom := by
  refine (injective_iff_map_eq_zero (groupCohomology.map φ ψ 1).hom).2 fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.H1π A)).1 inferInstance y
  have hmap : (groupCohomology.map φ ψ 1).hom ((groupCohomology.H1π A).hom x) =
      (groupCohomology.H1π B).hom ((groupCohomology.mapCocycles₁ φ ψ).hom x) :=
    congrArg (fun m ↦ m.hom x) (groupCohomology.H1π_comp_map (f := φ) (φ := ψ))
  rw [hmap, groupCohomology.H1π_eq_zero_iff] at hy
  change (groupCohomology.H1π A) x = 0
  rw [groupCohomology.H1π_eq_zero_iff]
  obtain ⟨w, hw⟩ := hy
  obtain ⟨v, rfl⟩ := hψ.2 w
  refine ⟨v, funext fun g ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hφ g
  have h1 : B.ρ h (ψ.hom v) - ψ.hom v = ψ.hom (x (φ h)) := by
    have := congrFun hw h
    rwa [groupCohomology.d₀₁_hom_apply] at this
  apply hψ.1
  rw [groupCohomology.d₀₁_hom_apply, map_sub, ← h1, ← Rep.hom_comm_apply ψ h v]
  rfl

/-- Transport along the reversed path, the coefficient map of `monodromyH1Comap`, is bijective.
Source: `CategoryTheory.Functor.map_comp`, `CategoryTheory.Iso.hom_inv_id`. -/
theorem monodromyComapHom_bijective {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {B' : Type} [TopologicalSpace B'] (f : C(B', B)) {x₀ : B} (x' : B') (γ : Path x₀ (f x')) :
    Function.Bijective (L.monodromyComapHom f x' γ).hom := by
  let α := d1_LocalSystem.basePointIso f x' γ
  have h1 : ∀ v, (L.functor.map α.hom).hom ((L.functor.map α.inv).hom v) = v := fun v ↦ by
    change ((L.functor.map α.inv) ≫ (L.functor.map α.hom)).hom v = v
    rw [← L.functor.map_comp, Iso.inv_hom_id, L.functor.map_id]
    rfl
  have h2 : ∀ v, (L.functor.map α.inv).hom ((L.functor.map α.hom).hom v) = v := fun v ↦ by
    change ((L.functor.map α.hom) ≫ (L.functor.map α.inv)).hom v = v
    rw [← L.functor.map_comp, Iso.hom_inv_id, L.functor.map_id]
    rfl
  show Function.Bijective (L.functor.map α.inv).hom
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- A homotopy equivalence induces a surjection on fundamental groups.
Source: Mathlib `FundamentalGroupoidFunctor.equivOfHomotopyEquiv`, `CategoryTheory.Equivalence.fullyFaithfulFunctor`;
Hatcher, *Algebraic Topology* (2002), §1.1, Prop. 1.18 (citation not checked against the text). -/
theorem fundamentalGroup_map_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Surjective (FundamentalGroup.map e.toFun x) := by
  intro q
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact ⟨End.of (E.fullyFaithfulFunctor.preimage (X := FundamentalGroupoid.mk x)
    (Y := FundamentalGroupoid.mk x) q.asHom), congrArg End.of (E.fullyFaithfulFunctor.map_preimage _)⟩

/-- `monodromyH1Comap` along a map that is surjective on fundamental groups is injective.
Source: `groupCohomology_map_one_injective`, `monodromyComapHom_bijective`. -/
theorem monodromyH1Comap_injective {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B)
    {B' : Type} [TopologicalSpace B'] (f : C(B', B)) (x' : B')
    (hf : Function.Surjective (FundamentalGroup.map f x')) :
    Function.Injective (L.monodromyH1Comap f x' (Path.refl (f x'))) := by
  have hφ : Function.Surjective (d1_LocalSystem.fundamentalGroupComap f x' (Path.refl (f x'))) :=
    (d1_LocalSystem.basePointIso f x' (Path.refl (f x'))).conj.surjective.comp hf
  exact groupCohomology_map_one_injective _ hφ _ (monodromyComapHom_bijective L f x' _)

/-! ### Punctured discs in `ℂ` -/

/-- The punctured disc `{0 < |z| < s}` as a subset of `ℂ`.
Source: Mathlib `Metric.ball`. -/
def puncturedBall (s : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < s}

/-- `puncturedBall s` is open.
Source: Mathlib `isOpen_compl_singleton`, `isOpen_lt`. -/
theorem isOpen_puncturedBall (s : ℝ) : IsOpen (puncturedBall s) :=
  isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)

/-- The preimage of `puncturedBall s` under `exp` is the half-plane `{Re w < log s}`.
Source: Mathlib `Complex.norm_exp`, `Real.lt_log_iff_exp_lt`. -/
theorem exp_preimage_puncturedBall {s : ℝ} (hs : 0 < s) :
    Complex.exp ⁻¹' puncturedBall s = {w : ℂ | w.re < Real.log s} := by
  ext w
  simp only [puncturedBall, Set.mem_preimage, Set.mem_ofPred_eq, Complex.norm_exp]
  exact ⟨fun h ↦ (Real.lt_log_iff_exp_lt hs).2 h.2,
    fun h ↦ ⟨Complex.exp_ne_zero w, (Real.lt_log_iff_exp_lt hs).1 h⟩⟩

/-- `exp` restricted over `puncturedBall s` is a covering map.
Source: Mathlib `Complex.isCoveringMapOn_exp`, `IsCoveringMapOn.isCoveringMap_restrictPreimage`. -/
theorem isCoveringMap_exp_puncturedBall (s : ℝ) :
    IsCoveringMap ((puncturedBall s).restrictPreimage Complex.exp) :=
  IsCoveringMapOn.isCoveringMap_restrictPreimage (puncturedBall s)
    (fun z hz ↦ Complex.isCoveringMapOn_exp z hz.1)

/-- The covering space `exp⁻¹(puncturedBall s)`, a half-plane, is contractible.
Source: Mathlib `Convex.contractibleSpace`, `convex_halfSpace_re_lt`. -/
theorem contractibleSpace_exp_preimage {s : ℝ} (hs : 0 < s) :
    ContractibleSpace (Complex.exp ⁻¹' puncturedBall s) := by
  have hc : Convex ℝ (Complex.exp ⁻¹' puncturedBall s) := by
    rw [exp_preimage_puncturedBall hs]
    exact convex_halfSpace_re_lt _
  refine hc.contractibleSpace ⟨((Real.log s - 1 : ℝ) : ℂ), ?_⟩
  rw [exp_preimage_puncturedBall hs]
  show ((Real.log s - 1 : ℝ) : ℂ).re < Real.log s
  rw [Complex.ofReal_re]
  linarith

/-- `exp` maps `exp⁻¹(puncturedBall s)` onto `puncturedBall s`.
Source: Mathlib `Complex.exp_log`. -/
theorem restrictPreimage_exp_surjective (s : ℝ) :
    Function.Surjective ((puncturedBall s).restrictPreimage Complex.exp) := by
  rintro ⟨z, hz⟩
  refine ⟨⟨Complex.log z, ?_⟩, Subtype.ext (Complex.exp_log hz.1)⟩
  show Complex.exp (Complex.log z) ∈ puncturedBall s
  rw [Complex.exp_log hz.1]
  exact hz

/-- A space homeomorphic to `puncturedBall s`, `s > 0`, is path-connected.
Source: Mathlib `Function.Surjective.pathConnectedSpace`; `contractibleSpace_exp_preimage`. -/
theorem pathConnectedSpace_of_homeomorph {T : Type} [TopologicalSpace T] {s : ℝ} (hs : 0 < s)
    (e : T ≃ₜ puncturedBall s) : PathConnectedSpace T := by
  have := contractibleSpace_exp_preimage hs
  exact (e.symm.surjective.comp (restrictPreimage_exp_surjective s)).pathConnectedSpace
    (e.symm.continuous.comp (isCoveringMap_exp_puncturedBall s).continuous)

/-- A space homeomorphic to `puncturedBall s` is locally path-connected.
Source: Mathlib `IsOpen.locallyPathConnectedSpace`, `Topology.IsOpenEmbedding.locallyPathConnectedSpace`. -/
theorem locallyPathConnectedSpace_of_homeomorph {T : Type} [TopologicalSpace T] {s : ℝ}
    (e : T ≃ₜ puncturedBall s) : LocallyPathConnectedSpace T :=
  haveI := (isOpen_puncturedBall s).locallyPathConnectedSpace
  e.isOpenEmbedding.locallyPathConnectedSpace

/-- The covering of a space homeomorphic to `puncturedBall s` by the half-plane `exp⁻¹(puncturedBall s)`.
Source: Mathlib `IsCoveringMap.homeomorph_comp`; `isCoveringMap_exp_puncturedBall`. -/
theorem isCoveringMap_of_homeomorph {T : Type} [TopologicalSpace T] {s : ℝ}
    (e : T ≃ₜ puncturedBall s) :
    IsCoveringMap (e.symm ∘ (puncturedBall s).restrictPreimage Complex.exp) :=
  (isCoveringMap_exp_puncturedBall s).homeomorph_comp e.symm

/-- The punctured unit disc is `puncturedBall 1`.
Source: Mathlib `mem_ball_zero_iff`, `Continuous.subtype_mk`. -/
def puncturedUnitDiscHomeomorph : puncturedUnitDisc ≃ₜ puncturedBall 1 where
  toFun z := ⟨((z : unitDisc) : ℂ), z.2, mem_ball_zero_iff.1 (z : unitDisc).2⟩
  invFun w := ⟨⟨w.1, mem_ball_zero_iff.2 w.2.2⟩, w.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The punctured disc of radius `r` inside the punctured unit disc is `puncturedBall (min r 1)`.
Source: Mathlib `mem_ball_zero_iff`, `lt_min`, `Continuous.subtype_mk`. -/
def subdiscHomeomorph (r : ℝ) :
    {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r} ≃ₜ puncturedBall (min r 1) where
  toFun z := ⟨((z.1 : unitDisc) : ℂ), z.1.2, lt_min z.2 (mem_ball_zero_iff.1 (z.1 : unitDisc).2)⟩
  invFun w := ⟨⟨⟨w.1, mem_ball_zero_iff.2 (w.2.2.trans_le (min_le_right _ _))⟩, w.2.1⟩,
    w.2.2.trans_le (min_le_left _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _

/-! ### The inclusion of a smaller punctured disc is a homotopy equivalence -/

/-- Scaling by `l ∈ (0, 1]` keeps the norm below any bound it was below.
Source: Mathlib `norm_mul`, `Complex.norm_of_nonneg`. -/
theorem norm_scale_lt {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ < ρ) :
    ‖(l : ℂ) * z‖ < ρ := by
  rw [norm_mul, Complex.norm_of_nonneg hl0.le]
  calc l * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hl1 (norm_nonneg z)
    _ < ρ := by rwa [one_mul]

/-- Scaling by `min r 1` maps the punctured unit disc into the punctured disc of radius `r`.
Source: `norm_scale_lt`; Mathlib `mul_lt_mul_of_pos_left`. -/
def scaleIn {r : ℝ} (hr : 0 < r) :
    C(puncturedUnitDisc, {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r}) where
  toFun z := ⟨⟨⟨((min r 1 : ℝ) : ℂ) * ((z : unitDisc) : ℂ),
      mem_ball_zero_iff.2 (norm_scale_lt (lt_min hr one_pos) (min_le_right _ _)
        (mem_ball_zero_iff.1 (z : unitDisc).2))⟩,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (lt_min hr one_pos).ne') z.2⟩, by
    show ‖((min r 1 : ℝ) : ℂ) * ((z : unitDisc) : ℂ)‖ < r
    rw [norm_mul, Complex.norm_of_nonneg (lt_min hr one_pos).le]
    calc min r 1 * ‖((z : unitDisc) : ℂ)‖ < min r 1 * 1 :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (z : unitDisc).2) (lt_min hr one_pos)
      _ ≤ r := by rw [mul_one]; exact min_le_left _ _⟩
  continuous_toFun := by
    refine ((Continuous.subtype_mk ?_ _).subtype_mk _).subtype_mk _
    fun_prop

/-- The scaling factor `c + t (1 - c)` of the homotopies, between `c` and `1`.
Source: Mathlib `unitInterval`. -/
def lam (c : ℝ) (t : unitInterval) : ℝ := c + (t : ℝ) * (1 - c)

/-- `lam c t ∈ [c, 1]` for `c ≤ 1`.
Source: Mathlib `unitInterval.nonneg`, `unitInterval.le_one`. -/
theorem lam_bounds {c : ℝ} (hc1 : c ≤ 1) (t : unitInterval) : c ≤ lam c t ∧ lam c t ≤ 1 := by
  have h1 : 0 ≤ (t : ℝ) * (1 - c) := mul_nonneg t.2.1 (by linarith)
  have h2 : (t : ℝ) * (1 - c) ≤ 1 - c := mul_le_of_le_one_left (by linarith) t.2.2
  exact ⟨by unfold lam; linarith, by unfold lam; linarith⟩

/-- The straight scaling homotopy on the punctured unit disc from `z ↦ min r 1 · z` to the identity.
Source: `lam_bounds`, `norm_scale_lt`. -/
def scaleHomotopyDisc {r : ℝ} (hr : 0 < r) :
    ContinuousMap.Homotopy ((puncturedDiscRestrict r).comp (scaleIn hr))
      (ContinuousMap.id puncturedUnitDisc) where
  toFun p := ⟨⟨((lam (min r 1) p.1 : ℝ) : ℂ) * ((p.2 : unitDisc) : ℂ),
      mem_ball_zero_iff.2 (norm_scale_lt
        ((lt_min hr one_pos).trans_le (lam_bounds (min_le_right _ _) p.1).1)
        (lam_bounds (min_le_right _ _) p.1).2 (mem_ball_zero_iff.1 (p.2 : unitDisc).2))⟩,
      mul_ne_zero (Complex.ofReal_ne_zero.2
        ((lt_min hr one_pos).trans_le (lam_bounds (min_le_right _ _) p.1).1).ne') p.2.2⟩
  continuous_toFun := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    unfold lam
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Subtype.ext
    simp [lam, puncturedDiscRestrict, scaleIn]
  map_one_left z := by
    apply Subtype.ext
    apply Subtype.ext
    simp [lam]

/-- The straight scaling homotopy on the punctured disc of radius `r` from `z ↦ min r 1 · z` to the identity.
Source: `lam_bounds`, `norm_scale_lt`. -/
def scaleHomotopySubdisc {r : ℝ} (hr : 0 < r) :
    ContinuousMap.Homotopy ((scaleIn hr).comp (puncturedDiscRestrict r))
      (ContinuousMap.id {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r}) where
  toFun p := ⟨⟨⟨((lam (min r 1) p.1 : ℝ) : ℂ) * (((p.2 : puncturedUnitDisc) : unitDisc) : ℂ),
      mem_ball_zero_iff.2 (norm_scale_lt
        ((lt_min hr one_pos).trans_le (lam_bounds (min_le_right _ _) p.1).1)
        (lam_bounds (min_le_right _ _) p.1).2
        (mem_ball_zero_iff.1 ((p.2 : puncturedUnitDisc) : unitDisc).2))⟩,
      mul_ne_zero (Complex.ofReal_ne_zero.2
        ((lt_min hr one_pos).trans_le (lam_bounds (min_le_right _ _) p.1).1).ne') p.2.1.2⟩,
      norm_scale_lt ((lt_min hr one_pos).trans_le (lam_bounds (min_le_right _ _) p.1).1)
        (lam_bounds (min_le_right _ _) p.1).2 p.2.2⟩
  continuous_toFun := by
    refine ((Continuous.subtype_mk ?_ _).subtype_mk _).subtype_mk _
    unfold lam
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simp [lam, puncturedDiscRestrict, scaleIn]
  map_one_left z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simp [lam]

/-- The inclusion of the punctured disc of radius `r > 0` into the punctured unit disc is a homotopy equivalence.
Source: `scaleHomotopyDisc`, `scaleHomotopySubdisc`; Hatcher, *Algebraic Topology* (2002), ch. 0 (deformation
retractions; citation not checked against the text). -/
def puncturedDiscHomotopyEquiv {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r} puncturedUnitDisc where
  toFun := puncturedDiscRestrict r
  invFun := scaleIn hr
  left_inv := ⟨scaleHomotopySubdisc hr⟩
  right_inv := ⟨scaleHomotopyDisc hr⟩

end PuncturedDiscRadius

open PuncturedDiscRadius in
/-- **F-C: shrinking the punctured disc.** For a rational local system `L` on the punctured unit disc and `r > 0`,
the pullback `H¹(D*, L) → H¹(D*_r, L)` along the inclusion of the punctured disc of radius `r` is injective.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §1.3, proof of Lemma 1.2, p. 5 (the groups
`Hⁿ(U_i^*, 𝒱|_{U_i^*})` do not change when the disc is shrunk, and `Hⁿ⁻¹(U_i^*, 𝒱) ≅ Hⁿ⁻¹(π₁(U_i), V)`; checked
against source); Hatcher, *Algebraic Topology* (2002), §1.1, Prop. 1.18 (citation not checked against the text).
PAPER: lem:gm (weil-qsqrt3-v1.5.tex §8.1, l.466-474), proof l.473 ("The description of the monodromy is [DW1,
Lemma 2.2 and Theorem 2.5]"). -/
theorem sheafH1Comap_puncturedDiscRestrict_injective (L : d1_LocalSystem puncturedUnitDisc)
    {r : ℝ} (hr : 0 < r) : Function.Injective (L.sheafH1Comap (puncturedDiscRestrict r)) := by
  have hc : 0 < min r 1 := lt_min hr one_pos
  have : PathConnectedSpace puncturedUnitDisc :=
    pathConnectedSpace_of_homeomorph one_pos puncturedUnitDiscHomeomorph
  have : LocallyPathConnectedSpace puncturedUnitDisc :=
    locallyPathConnectedSpace_of_homeomorph puncturedUnitDiscHomeomorph
  have : PathConnectedSpace {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r} :=
    pathConnectedSpace_of_homeomorph hc (subdiscHomeomorph r)
  have : LocallyPathConnectedSpace {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r} :=
    locallyPathConnectedSpace_of_homeomorph (subdiscHomeomorph r)
  have := contractibleSpace_exp_preimage (s := 1) one_pos
  have := contractibleSpace_exp_preimage hc
  obtain ⟨x'⟩ := (inferInstance :
    PathConnectedSpace {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r}).nonempty
  obtain ⟨e, e', he⟩ := L.sheafH1_localSystem_equiv_groupCohomology
    (puncturedUnitDiscHomeomorph.symm ∘ (puncturedBall 1).restrictPreimage Complex.exp)
    (isCoveringMap_of_homeomorph puncturedUnitDiscHomeomorph) (puncturedDiscRestrict r x') (ι := Unit)
    (fun _ ↦ {z : puncturedUnitDisc // ‖((z : unitDisc) : ℂ)‖ < r})
    (fun _ ↦ ↥(Complex.exp ⁻¹' puncturedBall (min r 1)))
    (fun _ ↦ (subdiscHomeomorph r).symm ∘ (puncturedBall (min r 1)).restrictPreimage Complex.exp)
    (fun _ ↦ isCoveringMap_of_homeomorph (subdiscHomeomorph r))
    (fun _ ↦ puncturedDiscRestrict r) (fun _ ↦ x') (fun _ ↦ Path.refl _)
  have hinj := monodromyH1Comap_injective L (puncturedDiscRestrict r) x'
    (fundamentalGroup_map_surjective (puncturedDiscHomotopyEquiv hr) x')
  intro a b hab
  apply e.injective
  apply hinj
  exact (he () a).symm.trans ((congrArg (e' ()) hab).trans (he () b))

end HodgeLean.Foundations.Library.SheafLocalSystem
