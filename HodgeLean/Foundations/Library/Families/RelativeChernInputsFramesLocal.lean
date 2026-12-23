module

public import HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocalProofs
import HodgeLean.Foundations.Library.Families.RelativeTorusKernelBasis
import Mathlib.Topology.Covering.Quotient
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

/-! # Local covering maps of relative fibre exponentials -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj Topology

namespace HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocal

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

private theorem covering_of_continuous_periodBasis {B V X I : Type*}
    [TopologicalSpace B] [NormedAddCommGroup V] [TopologicalSpace X] [Fintype I]
    {f : B × V → X} (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f)
    (K : B → Submodule ℤ V) (β : ∀ b, Module.Basis I ℤ (K b))
    (hβ : ∀ i, Continuous fun b ↦ (β b i : V))
    (hrel : ∀ p q, f p = f q ↔ p.1 = q.1 ∧ p.2 - q.2 ∈ K q.1) :
    IsCoveringMap f := by
  let translation (b : B) : (I → ℤ) →ₗ[ℤ] V := (K b).subtype.comp (β b).equivFun.symm.toLinearMap
  letI : AddAction (I → ℤ) (B × V) :=
    { vadd := fun n p ↦ (p.1, p.2 + translation p.1 n)
      zero_vadd := fun p ↦ Prod.ext rfl (by
        change p.2 + translation p.1 0 = p.2
        rw [map_zero, add_zero])
      add_vadd := fun n m p ↦ Prod.ext rfl (by
        change p.2 + translation p.1 (n + m) = (p.2 + translation p.1 m) + translation p.1 n
        rw [add_comm n m, map_add, add_assoc]) }
  have horbit {p q : B × V} : f p = f q ↔ p ∈ AddAction.orbit (I → ℤ) q := by
    rw [AddAction.mem_orbit_iff, hrel]
    constructor
    · rintro ⟨hb, hk⟩
      let k : K q.1 := ⟨p.2 - q.2, hk⟩
      refine ⟨(β q.1).equivFun k, Prod.ext hb.symm ?_⟩
      change q.2 + ((β q.1).equivFun.symm ((β q.1).equivFun k) : V) = p.2
      rw [LinearEquiv.symm_apply_apply]
      rw [add_comm q.2, sub_add_cancel]
    · rintro ⟨n, hn⟩
      change (q.1, q.2 + translation q.1 n) = p at hn
      subst p
      refine ⟨rfl, ?_⟩
      change q.2 + translation q.1 n - q.2 ∈ K q.1
      rw [add_sub_cancel_left]
      exact ((β q.1).equivFun.symm n).2
  have hquot : IsAddQuotientCoveringMap f (I → ℤ) :=
    { toIsQuotientMap := hf.isOpenMap.isQuotientMap hf.continuous hsurj
      continuous_const_vadd := fun n ↦ continuous_fst.prodMk (continuous_snd.add
        (show Continuous (fun p : B × V ↦ translation p.1 n) from by
          simp only [translation, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Module.Basis.equivFun_symm_apply, map_sum, map_smul, Submodule.subtype_apply]
          exact continuous_finsetSum _ (fun i _ ↦ ((hβ i).comp continuous_fst).const_smul (n i))))
      apply_eq_iff_mem_orbit := horbit
      disjoint := by
        intro p
        obtain ⟨U, hU, hpU, hinj⟩ := hf.isLocallyInjective p
        refine ⟨U, hU.mem_nhds hpU, ?_⟩
        rintro n ⟨_, ⟨q, hq, rfl⟩, hnq⟩
        have he : n +ᵥ q = q := hinj hnq hq (horbit.mpr ⟨n, rfl⟩)
        have hz : translation q.1 n = 0 :=
          add_left_cancel ((congrArg Prod.snd he).trans (add_zero q.2).symm)
        apply (β q.1).equivFun.symm.injective
        exact Subtype.ext (hz.trans (congrArg Subtype.val (map_zero (β q.1).equivFun.symm)).symm) }
  exact hquot.isCoveringMap

private theorem exists_local_covering_of_period_kernel {B V X I : Type*}
    [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [Fintype I] {b₀ : B}
    (pr : X → B) (hpr : Continuous pr) (f : B × V → X) (hf : IsLocalHomeomorph f)
    (hsurj : Function.Surjective f) (hbase : ∀ p, pr (f p) = p.1)
    (K : B → Submodule ℤ V) (hclosed : IsClosed {p : B × V | p.2 ∈ K p.1})
    (hrel : ∀ p q, f p = f q ↔ p.1 = q.1 ∧ p.2 - q.2 ∈ K q.1)
    (β : Module.Basis I ℤ (K b₀)) (βR : Module.Basis I ℝ V)
    (hβ : ∀ i, βR i = (β i : V)) :
    ∃ (W : Opens B), b₀ ∈ W ∧ IsCoveringMapOn f (pr ⁻¹' (W : Set B)) := by
  have hisolated : ∀ᶠ p : B × V in 𝓝 (b₀, (0 : V)), p.2 ∈ K p.1 → p.2 = 0 := by
    obtain ⟨N, hN, hmem, hInj⟩ := hf.isLocallyInjective (b₀, 0)
    have hzero : Continuous (fun p : B × V ↦ (p.1, (0 : V))) :=
      continuous_fst.prodMk continuous_const
    filter_upwards [hN.mem_nhds hmem, hzero.continuousAt.preimage_mem_nhds (hN.mem_nhds hmem)]
      with p hp hpzero hk
    have he : f p = f (p.1, 0) := (hrel _ _).mpr ⟨rfl, by rwa [sub_zero]⟩
    exact congrArg Prod.snd (hInj hp hpzero he)
  have hextend (i : I) : ∃ (W : Set B) (s : B → V), IsOpen W ∧ b₀ ∈ W ∧
      ContinuousOn s W ∧ s b₀ = (β i : V) ∧ ∀ b ∈ W, s b ∈ K b := by
    let v : V := β i
    let e := hf.localInverseAt (b₀, v)
    let z (b : B) := f (b, 0)
    have hz : Continuous z := hf.continuous.comp (continuous_id.prodMk continuous_const)
    let W := z ⁻¹' e.source
    have hcentre : z b₀ = f (b₀, v) :=
      ((hrel (b₀, v) (b₀, 0)).mpr ⟨rfl, by simpa only [sub_zero] using (β i).2⟩).symm
    have hmem : b₀ ∈ W := by
      change z b₀ ∈ e.source
      rw [hcentre]
      exact hf.apply_self_mem_localInverseAt_source
    let s (b : B) := (e (z b)).2
    refine ⟨W, s, e.open_source.preimage hz, hmem,
      continuous_snd.comp_continuousOn (e.continuousOn.comp hz.continuousOn (fun _ h ↦ h)), ?_, ?_⟩
    · change (e (z b₀)).2 = v
      rw [hcentre]
      exact congrArg Prod.snd (hf.localInverseAt_apply_self (x := (b₀, v)))
    · intro b hb
      have he : f (e (z b)) = z b := hf.apply_localInverseAt_of_mem hb
      have hk := ((hrel (e (z b)) (b, 0)).mp he).2
      rwa [sub_zero] at hk
  obtain ⟨W, hW, hb, basis, _, hBasis, _, _⟩ :=
    exists_fibrewiseKernelBasis K β βR hβ hclosed hisolated hextend
  let S := pr ⁻¹' W
  have hS : IsOpen S := hW.preimage hpr
  have hpre : f ⁻¹' S = W ×ˢ (Set.univ : Set V) := by
    ext p
    simp only [S, Set.mem_preimage, hbase, Set.mem_prod, Set.mem_univ, and_true]
  let e : (f ⁻¹' S) ≃ₜ (W × V) := (Homeomorph.setCongr hpre).trans
    ((Homeomorph.Set.prod W Set.univ).trans
      ((Homeomorph.refl W).prodCongr (Homeomorph.Set.univ V)))
  let g := S.restrictPreimage f ∘ e.symm
  have hgval (p : W × V) : (g p : X) = f (p.1.1, p.2) := rfl
  have hg : IsLocalHomeomorph g := by
    have hdom := (hS.preimage hf.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hcomp : IsLocalHomeomorph (Subtype.val ∘ g) := hf.comp (hdom.comp e.symm.isLocalHomeomorph)
    exact hcomp.of_comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ((hf.continuous.comp (continuous_subtype_val.comp e.symm.continuous)).subtype_mk _)
  have hgsurj : Function.Surjective g := by
    intro x
    obtain ⟨p, hp⟩ := hsurj x.1
    let y : f ⁻¹' S := ⟨p, by
      change f p ∈ S
      rw [hp]
      exact x.2⟩
    refine ⟨e y, Subtype.ext ?_⟩
    change f (e.symm (e y)).1 = x.1
    rw [e.symm_apply_apply]
    exact hp
  have hgrelation (p q : W × V) : g p = g q ↔ p.1 = q.1 ∧ p.2 - q.2 ∈ K q.1 := by
    rw [Subtype.ext_iff, hgval, hgval, hrel, Subtype.ext_iff]
  have hcover := covering_of_continuous_periodBasis hg hgsurj (fun b : W ↦ K b) basis hBasis hgrelation
  have heq : g ∘ e = S.restrictPreimage f := by
    funext p
    change S.restrictPreimage f (e.symm (e p)) = S.restrictPreimage f p
    rw [e.symm_apply_apply]
  refine ⟨⟨W, hW⟩, hb, IsCoveringMapOn.of_isCoveringMap_restrictPreimage S hS
    (hS.preimage hf.continuous) ?_⟩
  rw [← heq]
  exact hcover.comp_homeomorph e

/-- The exponential is a local homeomorphism in a local Lie frame, with the coordinates
compared to the actual fibre exponential after continuous base change.
Source: SGA 7 I (1972), Exposé IX, §§13.1.3–13.1.5, and Stacks Project (2026),
Lemma 32.10.1 (Tag 01ZM), for descent of finitely presented schemes. -/
theorem exists_local_fibreExp_localHomeomorph
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ)),
      IsLocalHomeomorph (fun p : U × (Fin r → ℂ) ↦
        pointInPullback A (fun b : U ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) :=
  exists_local_fibreExp_localHomeomorph_aux M A q hq hP b₀

private theorem fibreExp_zero_section_closed {B : Type} [TopologicalSpace B]
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) :
    IsClosed {z : PullbackPoints M A q | z = pointInPullback A q z.1.1 1} := by
  letI : GrpObj A.total := A.group
  letI : IsProper A.total.hom := A.proper
  let T := Over.mk (A.total.hom ≫ M.hom)
  let zero : M ⟶ T := Over.homMk η[A.total].left (by
    change η[A.total].left ≫ (A.total.hom ≫ M.hom) = M.hom
    rw [← Category.assoc, Over.w η[A.total]]
    exact Category.id_comp _)
  have hsplit : zero.left ≫ A.total.hom = 𝟙 M.left := Over.w η[A.total]
  letI : IsClosedImmersion (zero.left ≫ A.total.hom) := hsplit.symm ▸ inferInstance
  letI : IsClosedImmersion zero.left := IsClosedImmersion.of_comp zero.left A.total.hom
  have hzero (b : B) : Point.map zero (q b) = relTorus_fibreIncl M A (q b) 1 := by
    apply Over.OverMorphism.ext
    let f := b1_fiber_complexPoints_group A (q b)
    change (q b).left ≫ η[A.total].left = (f 1).left
    exact congrArg (fun a : Over.mk (q b).left ⟶ A.total ↦ a.left) f.map_one.symm
  have hproj (σ : ComplexPoint M) : Point.map (relTorus_totalProj M A) (Point.map zero σ) = σ := by
    apply Over.OverMorphism.ext
    change (σ.left ≫ zero.left) ≫ A.total.hom = σ.left
    rw [Category.assoc, hsplit, Category.comp_id]
  have hclosed := (ComplexPoint.isClosed_range_map_of_closedImmersion zero).preimage
    (continuous_snd.comp continuous_subtype_val : Continuous (fun z : PullbackPoints M A q ↦ z.1.2))
  convert hclosed using 1
  ext z
  change z = pointInPullback A q z.1.1 1 ↔ z.1.2 ∈ Set.range (Point.map zero)
  constructor
  · intro hz
    exact ⟨q z.1.1, (hzero z.1.1).trans (congrArg (fun w : PullbackPoints M A q ↦ w.1.2) hz).symm⟩
  · rintro ⟨σ, hσ⟩
    have hb : σ = q z.1.1 := (hproj σ).symm.trans
      ((congrArg (Point.map (relTorus_totalProj M A)) hσ).trans z.2)
    rw [hb, hzero] at hσ
    exact Subtype.ext (Prod.ext rfl hσ.symm)

/-- A local homeomorphism of framed fibre exponentials becomes a covering after shrinking
around the chosen point. The full lattice basis continues by local inverses at its periods.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1,
and `exists_fibrewiseKernelBasis`. -/
theorem exists_local_covering_of_fibreExp_localHomeomorph
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B)
    {U : Opens B} (hb₀ : b₀ ∈ U) {r : ℕ}
    (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (hf : IsLocalHomeomorph (fun p : U × (Fin r → ℂ) ↦
      pointInPullback A (fun b : U ↦ q b) p.1
        (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2)))) :
    ∃ (W : Opens B) (_ : b₀ ∈ W) (hWU : W ≤ U),
      IsCoveringMap (fun p : W × (Fin r → ℂ) ↦
        pointInPullback A (fun b : W ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame (Opens.inclusion hWU p.1) p.2))) := by
  classical
  let V := Fin r → ℂ
  let T := PullbackPoints M A (fun b : U ↦ q b)
  let pr (z : T) := z.1.1
  let X (b : U) := (b1_complexFiber A (q b)).total
  letI (b : U) : IsProjective (X b).hom := hP b
  letI (b : U) : IsIntegral (X b).left := b1_baseChange_isIntegral_of_field A (q b).left
  letI (b : U) : IsCommMonObj (X b) := isCommMonObj_of_complexSelfProductIntegral _
    (complexSelfProductIntegral_of_isIntegral _)
  let exp (b : U) : V →+ Additive (ComplexPoint (X b)) :=
    (RelativeTorusLieCharts.fibreExpHom A (q b) (hP b)).comp (frame b).toLinearMap.toAddMonoidHom
  let K (b : U) := (exp b).ker.toIntSubmodule
  let f (p : U × V) : T := pointInPullback A (fun b : U ↦ q b) p.1 (exp p.1 p.2).toMul
  have hlocal : IsLocalHomeomorph f := hf
  choose incl hincl using fun b : U ↦ relTorus_fibreHomeomorph M A (q b)
  have hpoint (b : U) (x y : ComplexPoint (X b)) :
      pointInPullback A (fun t : U ↦ q t) b x = pointInPullback A (fun t : U ↦ q t) b y ↔ x = y := by
    constructor
    · intro h
      apply (incl b).injective
      apply Subtype.ext
      rw [hincl b x, hincl b y]
      exact congrArg (fun z : T ↦ z.1.2) h
    · rintro rfl
      rfl
  have hsurj : Function.Surjective f := by
    intro z
    let x := (incl z.1.1).symm ⟨z.1.2, z.2⟩
    obtain ⟨v, hv⟩ := surjective_complexExponential (X z.1.1) (fibreDimension A (q z.1.1)) x
    refine ⟨(z.1.1, (frame z.1.1).symm v), Subtype.ext (Prod.ext rfl ?_)⟩
    have hvalue : (exp z.1.1 ((frame z.1.1).symm v)).toMul = x := by
      change fibreExp A (q z.1.1) (hP z.1.1) (frame z.1.1 ((frame z.1.1).symm v)) = x
      rw [LinearEquiv.apply_symm_apply]
      exact hv
    change relTorus_fibreIncl M A (q z.1.1) ((exp z.1.1 ((frame z.1.1).symm v)).toMul) = z.1.2
    rw [hvalue, ← hincl z.1.1 x]
    exact congrArg Subtype.val ((incl z.1.1).apply_symm_apply ⟨z.1.2, z.2⟩)
  have hsame (b : U) (v w : V) : f (b, v) = f (b, w) ↔ v - w ∈ K b := by
    change pointInPullback A (fun t : U ↦ q t) b (exp b v).toMul =
      pointInPullback A (fun t : U ↦ q t) b (exp b w).toMul ↔ exp b (v - w) = 0
    rw [hpoint, Additive.toMul.injective.eq_iff, map_sub, sub_eq_zero]
  have hrel (p t : U × V) : f p = f t ↔ p.1 = t.1 ∧ p.2 - t.2 ∈ K t.1 := by
    constructor
    · intro h
      have hb : p.1 = t.1 := congrArg pr h
      obtain ⟨b, v⟩ := p
      obtain ⟨b', w⟩ := t
      change b = b' at hb
      subst b'
      exact ⟨rfl, (hsame b v w).mp h⟩
    · rintro ⟨hb, hk⟩
      obtain ⟨b, v⟩ := p
      obtain ⟨b', w⟩ := t
      change b = b' at hb
      subst b'
      exact (hsame b v w).mpr hk
  have hclosed : IsClosed {p : U × V | p.2 ∈ K p.1} := by
    have hc := (fibreExp_zero_section_closed A (fun b : U ↦ q b)).preimage hlocal.continuous
    convert hc using 1
    ext p
    have hz : (exp p.1 0).toMul = 1 := congrArg Additive.toMul (map_zero (exp p.1))
    change exp p.1 p.2 = 0 ↔ pointInPullback A (fun t : U ↦ q t) p.1 (exp p.1 p.2).toMul =
      pointInPullback A (fun t : U ↦ q t) p.1 1
    rw [← hz, hpoint, Additive.toMul.injective.eq_iff, map_zero]
  let c : U := ⟨b₀, hb₀⟩
  let L := fibreLattice A (q c) (hP c)
  letI : DiscreteTopology L := discrete_complexExponentialLattice (X c) (fibreDimension A (q c))
  letI : IsZLattice ℝ L := isZLattice_complexExponentialLattice (X c) (fibreDimension A (q c))
  let F := (frame c).restrictScalars ℝ
  have hF (v : V) : v ∈ K c ↔ F v ∈ L := Iff.rfl
  let Lmap : K c ≃ₗ[ℤ] L := (F.restrictScalars ℤ).ofSubmodules (K c) L (by
    ext w
    change (∃ v ∈ K c, F v = w) ↔ w ∈ L
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hF v).mp hv
    · intro hw
      exact ⟨F.symm w, (hF _).mpr (by rwa [F.apply_symm_apply]), F.apply_symm_apply w⟩)
  let β := abelianLatticeBasis (X c)
  let βZ := β.map Lmap.symm
  let βR := (β.ofZLatticeBasis ℝ L).map F.symm
  have hβ i : βR i = (βZ i : V) := by
    simp only [βR, βZ, Module.Basis.map_apply, Module.Basis.ofZLatticeBasis_apply]
    rfl
  obtain ⟨W, hcW, hcover⟩ := exists_local_covering_of_period_kernel pr
    (continuous_fst.comp continuous_subtype_val) f hlocal hsurj (fun _ ↦ rfl) K hclosed hrel βZ βR hβ
  let S := pr ⁻¹' (W : Set U)
  let W' : Opens B := ⟨Subtype.val '' (W : Set U), U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
  have hWU : W' ≤ U := by
    rintro _ ⟨b, _, rfl⟩
    exact b.2
  have hWmem (b : W') : Opens.inclusion hWU b ∈ W := by
    obtain ⟨u, hu, he⟩ := b.2
    have he' : u = Opens.inclusion hWU b := Subtype.ext he
    exact he' ▸ hu
  have hinc : Continuous (Opens.inclusion hWU) := continuous_inclusion hWU
  let domain : W' × V ≃ₜ (f ⁻¹' S) :=
    { toFun := fun p ↦ ⟨(Opens.inclusion hWU p.1, p.2), hWmem p.1⟩
      invFun := fun p ↦ (⟨p.1.1.1, ⟨p.1.1, p.2, rfl⟩⟩, p.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((hinc.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val) }
  let total : S ≃ₜ PullbackPoints M A (fun b : W' ↦ q b) :=
    { toFun := fun z ↦ ⟨(⟨z.1.1.1.1, ⟨z.1.1.1, z.2, rfl⟩⟩, z.1.1.2), z.1.2⟩
      invFun := fun z ↦ ⟨⟨(Opens.inclusion hWU z.1.1, z.1.2), z.2⟩, hWmem z.1.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (((continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := (((hinc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  exact ⟨W', ⟨c, hcW, rfl⟩, hWU,
    ((hcover.isCoveringMap_restrictPreimage).comp_homeomorph domain).homeomorph_comp total⟩

#print axioms exists_local_fibreExp_localHomeomorph
#print axioms exists_local_covering_of_fibreExp_localHomeomorph

end HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocal
