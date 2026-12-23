module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionDefs
import HodgeLean.Foundations.Program.SchoenCycleC11Pre
import HodgeLean.Foundations.AlgebraicGeometry.SingularCycles.EtaleSectionHolomorphic
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_univ
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Reduction of G34 U4a-1 and U4a-2

The classifying map transports from one presentation by the map of affine-point functors.
Forgetting the frame is surjective by FLT's faithfully flat frame construction on residue-field points.
The topological covering follows from finiteness and étaleness, and holomorphy of a continuous lift follows
from descent of holomorphic germs.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Topology TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Analytic
open scoped AlgebraicGeometry BigOperators TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

/-- Two theta-type fine moduli `M₀`, `M` of the same moduli problem are compared by a morphism
`f : M₀ ⟶ M` over `ℂ` that carries the classifying point of every `ℂ`-object in `M₀` to its
classifying point in `M`.
Source: G34 v1.5, §2.1 (`subsec:moduli`), TeX 148–150 (checked against source); FLT port at
6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`Scheme.existsUnique_hom_over_of_forall_schemeHomOver`. -/
theorem exists_thetaClassifyingHom {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {M₀ M : Scheme.{0}} {π₀ : M₀ ⟶ Spec (CommRingCat.of ℂ)} {π : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s π₀}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s π}
    (h₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M₀ π₀ pt₀)
    (h : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M π pt) :
    ∃ f : Over.mk π₀ ⟶ Over.mk π,
      ∀ X, (pt₀ ℂ (𝟙 _) X).1 ≫ f.left = (pt ℂ (𝟙 _) X).1 := by
  classical
  let obj (T : Type) [CommRing T] (s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of ℂ))
      (x : SchemeHomOver s π₀) := (h₀.pt_surjective T s x).choose
  have obj_spec (T : Type) [CommRing T] (s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of ℂ))
      (x : SchemeHomOver s π₀) : pt₀ T s (obj T s x) = x := (h₀.pt_surjective T s x).choose_spec
  have pt_eq (T : Type) [CommRing T] (s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of ℂ))
      (x : SchemeHomOver s π₀)
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) T)
      (hx : pt₀ T s X = x) :
      pt T s (obj T s x) = pt T s X :=
    h.pt_iso T s _ _ (h₀.pt_injective T s _ _ ((obj_spec T s x).trans hx.symm))
  let mapPt (T : Type) [CommRing T] (φ : ℂ →+* T)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) π₀) :=
    pt T (Spec.map (CommRingCat.ofHom φ)) (obj T _ x)
  obtain ⟨f, hf, hfpt, -⟩ :=
    Scheme.existsUnique_hom_over_of_forall_schemeHomOver π₀ π mapPt (by
      intro T T' _ _ φ ψ x
      let s := Spec.map (CommRingCat.ofHom φ)
      let s' := Spec.map (CommRingCat.ofHom (ψ.comp φ))
      have hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s' := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      let X := obj T s x
      obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback_univ ψ X.val
      let X' : PolarisedAbelianScheme.Satisfying g (N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally δ) T' :=
        ⟨u', PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ ψ X.val u' hu' X.prop⟩
      have hX' := h₀.pt_pullback T T' ψ s s' hs X X' hu'
      rw [obj_spec T s x] at hX'
      change (pt T' s' (obj T' s' _)).1 = _
      exact (congrArg Subtype.val (pt_eq T' s' _ X' (Subtype.ext hX'))).trans
        (h.pt_pullback T T' ψ s s' hs X X' hu'))
  refine ⟨Over.homMk f hf, fun X ↦ ?_⟩
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have at_id_spec (s : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ))
      (hs : s = Spec.map (CommRingCat.ofHom (RingHom.id ℂ)))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) ℂ) :
      (pt₀ ℂ s X).1 ≫ f = (pt ℂ s X).1 := by
    subst s
    exact (hfpt ℂ (RingHom.id ℂ) (pt₀ ℂ _ X)).trans
      (congrArg Subtype.val (pt_eq ℂ _ _ X rfl))
  exact at_id_spec _ hid.symm X

/-- A continuous map from a reduced complex space to the analytification of a separated scheme of
finite type over `ℂ` is holomorphic when every regular function on every affine open evaluates
holomorphically along it.
Source: Serre, GAGA (1956), §2, and SGA 1 (1971), Exposé XII, §1.1 (the analytification is glued
from affine charts given by regular coordinates; citation not checked against the text). -/
theorem isHom_of_affineEvaluations {Z : Type} [TopologicalSpace Z] (S : an_ReducedSpace Z)
    (M : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (c : Z → ComplexPoint M) (hc : Continuous c)
    (hcoords : ∀ (U : M.left.Opens), IsAffineOpen U → ∀ a : Γ(M.left, U),
      S.IsHolFun (fun z : c ⁻¹' Point.overOpen U ↦ Point.evaluate U a (c z))) :
    an_IsHom S (f4_analytification M) c := by
  refine ⟨hc, fun V hV g hg ↦ ?_⟩
  apply SingularCycles.holFun_of_local S
  intro x
  obtain ⟨j, hxj⟩ := (f4_analytification M).atlas.covers (c x)
  let C := (f4_analytification M).atlas.chart j
  obtain ⟨N, hN, hxN, G, hG, hgG⟩ := hg ⟨c x, x.2⟩ j hxj
  obtain ⟨R, hR, hRo, hxR⟩ := eventually_nhds_iff.mp hG.eventually_analyticAt
  let W := c ⁻¹' (V ∩ (N ∩ (C.dom ∩ C.toFun ⁻¹' R)))
  have hW : IsOpen W :=
    (hV.inter (hN.inter ((anb_continuousOn_toFun C).isOpen_inter_preimage C.isOpen_dom hRo))).preimage hc
  refine ⟨W, fun z hz ↦ hz.1, hW, ⟨x.2, hxN, hxj, hxR⟩, ?_⟩
  have hC : ∀ k, S.IsHolFun (fun z : W ↦ C.toFun (c z) k) := by
    intro k
    have hsub : W ⊆ c ⁻¹' Point.overOpen j.1.U.1 := fun z hz ↦ hz.2.2.1
    exact anb_isHolFun_restrict S.atlas hsub (hcoords j.1.U.1 j.1.U.2 (j.1.coord k))
  have hcomp := SingularCycles.holFun_analytic_comp S
    (fun z : W ↦ C.toFun (c z)) hC G (fun z ↦ hR _ z.2.2.2.2)
  have heq : (fun z : W ↦ g ⟨c z, z.2.1⟩) = fun z : W ↦ G (C.toFun (c z)) := by
    funext z
    exact hgG ⟨c z, z.2.1⟩ ⟨z.2.2.1, z.2.2.2.1⟩
  rw [heq]
  exact hcomp

/-- A holomorphic classifying map for one fine moduli presentation gives the map for every presentation.
Source: G34 v1.5, §2.1 (`subsec:moduli`), checked against source; FLT at `6e837e75`,
`Scheme.existsUnique_hom_over_of_forall_schemeHomOver`; Serre, GAGA (1956), §2, analytification of morphisms. -/
theorem g34HolomorphicClassifyingMap_of_presentation {n : ℕ} {hn : 3 ≤ n}
    (hP : g34ClassifyingAffineCoordinates_target n hn) :
    g34HolomorphicClassifyingMap_target n hn := by
  intro M π pt hM _ _ _
  obtain ⟨M₀, π₀, pt₀, hft, hqc, hsep, hM₀, c, hc, hcoords, hcl⟩ := hP
  have := hft
  have := hqc
  have := hsep
  obtain ⟨f, hf⟩ := exists_thetaClassifyingHom g34Delta hM₀ hM
  have hhol := isHom_of_affineEvaluations _ (Over.mk π₀) c hc hcoords
  refine ⟨Point.map f ∘ c, AnalytificationAn3.isHom_comp _ _ _ hhol (f4_map_isHom f), ?_⟩
  intro m
  obtain ⟨X, hX, hIso⟩ := hcl m
  refine ⟨X, ?_, hIso⟩
  change (c m).left ≫ f.left = (pt ℂ (𝟙 _) X).1
  exact (congrArg (fun y ↦ y ≫ f.left) hX).trans (hf X)

private theorem isHom_lift_of_finiteEtale
    {X Y : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : X ⟶ Y) [IsFinite p.left] [Etale p.left]
    {Z : Type} [TopologicalSpace Z] (SZ : an_ReducedSpace Z) (f : Z → ComplexPoint X)
    (hf : Continuous f) (hpf : an_IsHom SZ (f4_analytification Y) (Point.map p ∘ f)) :
    an_IsHom SZ (f4_analytification X) f := by
  have hlocal := (s2e_c11_finite_etale_analytic_cover X Y p).1.isLocalHomeomorph
  refine ⟨hf, ?_⟩
  intro U hU g hg x i hxi
  obtain ⟨u, hxu, hpu⟩ := hlocal (f x)
  have hp : ∀ z, Point.map p z = u z := congrFun hpu
  let V := u.target ∩ u.symm ⁻¹' U
  have hV : IsOpen V := u.continuousOn_symm.isOpen_inter_preimage u.open_target hU
  have hxV : Point.map p (f x) ∈ V := by
    rw [hp]
    refine ⟨u.map_source hxu, ?_⟩
    change u.symm (u (f x)) ∈ U
    rw [u.left_inv hxu]
    exact x.2
  have hs : Continuous (fun y : V ↦ u.symm y) :=
    u.continuousOn_symm.comp_continuous continuous_subtype_val (fun y ↦ y.2.1)
  have hsection (y : V) : Point.map p (u.symm y) = y := (hp _).trans (u.right_inv y.2.1)
  have hg' := SingularCycles.etale_section_holFun p hV _ hs hsection g hg (fun y ↦ y.2.2)
  have hPull := hpf.2 V hV _ hg'
  obtain ⟨N, hN, hxN, G, hGa, hGeq⟩ := hPull ⟨x, hxV⟩ i hxi
  refine ⟨N ∩ f ⁻¹' u.source, hN.inter (u.open_source.preimage hf), ⟨hxN, hxu⟩, G, hGa, ?_⟩
  intro z hz
  have hInv : u.symm (Point.map p (f z)) = f z := (congrArg u.symm (hp _)).trans (u.left_inv hz.1.2)
  have hzV : Point.map p (f z) ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [hp]
      exact u.map_source hz.1.2
    · change u.symm (Point.map p (f z)) ∈ U
      rw [hInv]
      exact z.2
  exact (congrArg g (Subtype.ext hInv.symm)).trans (hGeq ⟨z, hzV⟩ ⟨hz.1.1, hz.2⟩)

/-- The given forget-frame map is surjective on complex points by faithfully flat local existence of frames.
The argument applies at a residue-field point of the target before passage to complex points.
Source: FLT at `6e837e75`,
`PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally`
(checked against source); Serre, GAGA (1956), §2, passage to complex points. -/
theorem forgetFrame_pointMap_surjective {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e → ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    Function.Surjective (Point.map κ) := by
  classical
  have hδd : ∏ i, δ i = N + 1 := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card] at hcard
    exact hcard.symm
  obtain ⟨ζ, hprim⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (N + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero N)⟩
  have hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j) := fun j hj0 hjN ↦
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)
  have : Surjective κ.left := by
    constructor
    intro m
    let S := M.residueField m
    let q := M.fromSpecResidueField m
    let s := q ≫ πM
    obtain ⟨X, hX⟩ := hM.pt_surjective S s ⟨q, rfl⟩
    obtain ⟨T, hT, hST, hff, Y, hY, hpb⟩ :=
      PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
        δ hδd e ℂ ζ hprim.pow_eq_one hζu S s X.val X.prop
    let : CommRing T := hT
    let : Algebra S T := hST
    have : Module.FaithfullyFlat S T := hff
    have : Nontrivial T := (TensorProduct.lid S T).symm.toEquiv.nontrivial
    obtain ⟨I, hI⟩ := Ideal.exists_maximal T
    let a : Spec (CommRingCat.of T) := ⟨I, hI.isPrime⟩
    let p := Spec.map (CommRingCat.ofHom (algebraMap S T))
    obtain ⟨y, hy⟩ := hιθ T (p ≫ s) Y hY
    have hTY := PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ (algebraMap S T)
      X.val Y.toPolarisedAbelianScheme hpb X.prop
    have heq : y ≫ κ.left = p ≫ q :=
      (hκ T (p ≫ s) Y hTY y hy).trans
        ((hM.pt_pullback S T (algebraMap S T) s (p ≫ s) rfl X ⟨Y.toPolarisedAbelianScheme, hTY⟩ hpb).trans
          (congrArg (fun t ↦ p ≫ t.1) hX))
    refine ⟨y a, ?_⟩
    change (y ≫ κ.left) a = m
    rw [heq, Scheme.Hom.comp_apply]
    exact M.fromSpecResidueField_apply m _
  exact f4_map_surjective κ

/-- A finite étale forget-frame map supplies U4a-2.
Source: SGA 1 (1971), Exposé XII, Proposition 3.1 and §5, citation not checked against the text. -/
theorem forgetFrame_analyticCovering_of_finiteEtale {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))}
    (hE : forgetFrame_finiteEtale_target (n := n) δ e) :
    forgetFrame_analyticCovering_target (n := n) δ e := by
  intro H πH ptH hH Hθ ι hιc _ _ _ hιθ M πM pt hM _ _ _ κ hκ
  obtain ⟨hF, hEt⟩ := hE hH ι hιc hιθ hM κ hκ
  have := hF
  have := hEt
  exact ⟨(s2e_c11_finite_etale_analytic_cover _ _ κ).1,
    forgetFrame_pointMap_surjective δ e ι (fun S _ s X ↦ (hιθ S s X).1) hM κ hκ,
    fun SZ f hf hpf ↦ isHom_lift_of_finiteEtale κ SZ f hf hpf⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.g34HolomorphicClassifyingMap_of_presentation
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.forgetFrame_pointMap_surjective
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.forgetFrame_analyticCovering_of_finiteEtale
