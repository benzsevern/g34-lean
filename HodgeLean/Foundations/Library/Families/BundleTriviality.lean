module

public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! # Locally trivial maps: pullbacks, slices and normalization

Generic topology for the trivialization of the pulled-back relative abelian family
(`Library/Families/RelativeTorusTrivialization.lean`). A map `proj : Z → T` is *locally trivial*
here when every `t : T` lies in the base set of a Mathlib `Bundle.Trivialization` of `proj` whose
fibre is `proj ⁻¹' {t}`.
- `ofHomeomorph`: a homeomorphism `Z ≃ₜ B × F` over `B` as a global trivialization.
- `sliceHomeomorph`: for `Φ : B × F ≃ₜ Z` over `B`, the slice `F ≃ₜ proj ⁻¹' {b}`.
- `pullbackFibreHomeomorph`: the fibre of `B ×_T Z → B` over `b` is the fibre of `proj` over `q b`.
- `pullback_locallyTrivial`: the pullback of a surjective locally trivial map along a continuous
  map is locally trivial.
- `trivial_of_homotopy`: a locally trivial map `pr : Z → B` is trivial with fibre `pr ⁻¹' {y}`
  if `id_B` is homotopic to the constant map at `y` and the pullback of `pr` along the homotopy,
  a locally trivial map onto `B × [0, 1]`, is the product of `[0, 1]` with its part over `t = 0`.
- `normalize_trivial`: a trivialization `B × pr ⁻¹' {b₀} ≃ₜ Z` over `B` can be chosen to be the
  identity on the slice over `b₀`. -/

noncomputable section

open Set Topology Bundle

namespace HodgeLean.Foundations.Library.Families.BundleTriviality

variable {B Z T F : Type*} [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace T]
  [TopologicalSpace F]

/-- A homeomorphism `Z ≃ₜ B × F` over `B`, as a trivialization with base set `univ`.
Source: Mathlib `Bundle.Trivialization` (`Mathlib/Topology/FiberBundle/Trivialization.lean`). -/
def ofHomeomorph (proj : Z → B) (h : Z ≃ₜ B × F) (hp : ∀ z, (h z).1 = proj z) :
    Trivialization F proj where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun p _ := hp p

example (proj : Z → B) (h : Z ≃ₜ B × F) (hp : ∀ z, (h z).1 = proj z) :
    (ofHomeomorph proj h hp).baseSet = univ := rfl

/-- The slice over `b` of a homeomorphism `Φ : B × F ≃ₜ Z` over `B`.
Source: Mathlib `Homeomorph` (restriction to `{b} × F`). -/
def sliceHomeomorph (proj : Z → B) (Φ : B × F ≃ₜ Z) (hΦ : ∀ b y, proj (Φ (b, y)) = b) (b : B) :
    F ≃ₜ proj ⁻¹' {b} where
  toFun y := ⟨Φ (b, y), hΦ b y⟩
  invFun z := (Φ.symm z.1).2
  left_inv y := by simp
  right_inv z := by
    apply Subtype.ext
    have h0 := hΦ (Φ.symm z.1).1 (Φ.symm z.1).2
    rw [Prod.mk.eta, Homeomorph.apply_symm_apply] at h0
    have h1 : (b, (Φ.symm z.1).2) = Φ.symm z.1 := Prod.ext (h0.symm.trans z.2).symm rfl
    show Φ (b, (Φ.symm z.1).2) = z.1
    rw [h1, Homeomorph.apply_symm_apply]
  continuous_toFun := (Φ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_snd.comp (Φ.symm.continuous.comp continuous_subtype_val)

example (proj : Z → B) (Φ : B × F ≃ₜ Z) (hΦ : ∀ b y, proj (Φ (b, y)) = b) (b : B) (y : F) :
    (sliceHomeomorph proj Φ hΦ b y : Z) = Φ (b, y) := rfl

/-- The fibre over `b` of the pullback `{(b, z) | proj z = q b} → B` is the fibre of `proj`
over `q b`, through the second coordinate.
Source: Mathlib `Homeomorph`, subspace topology of `B × Z`. -/
def pullbackFibreHomeomorph (proj : Z → T) (q : B → T) (b : B) :
    (fun x : {x : B × Z // proj x.2 = q x.1} ↦ x.1.1) ⁻¹' {b} ≃ₜ proj ⁻¹' {q b} where
  toFun x := ⟨x.1.1.2, x.1.2.trans (congrArg q x.2)⟩
  invFun z := ⟨⟨(b, z.1), z.2⟩, rfl⟩
  left_inv x := by
    obtain ⟨⟨⟨b', z⟩, h⟩, hb⟩ := x
    change b' = b at hb
    subst hb
    rfl
  right_inv z := rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

example (proj : Z → T) (q : B → T) (b : B) (z : proj ⁻¹' {q b}) :
    ((pullbackFibreHomeomorph proj q b).symm z : {x : B × Z // proj x.2 = q x.1}).1 =
      (b, z.1) := rfl

/-- **Pullback of a locally trivial map.** If `proj : Z → T` is surjective and every `t` lies in the
base set of a trivialization of `proj` with fibre `proj ⁻¹' {t}`, then for continuous `q : B → T`
the pullback `{(b, z) | proj z = q b} → B` has the same property. Source: Husemoller, Fibre Bundles,
3rd ed. (1994), Ch. 2, §5 (induced bundles; citation not checked against the text); Mathlib
`Bundle.Trivialization.codExtend`, `Bundle.Trivialization.domExtend`. -/
theorem pullback_locallyTrivial (proj : Z → T) (hsurj : Function.Surjective proj)
    (hloc : ∀ t, ∃ e : Trivialization (proj ⁻¹' {t}) proj, t ∈ e.baseSet)
    (q : B → T) (hq : Continuous q) (b : B) :
    ∃ e : Trivialization ((fun x : {x : B × Z // proj x.2 = q x.1} ↦ x.1.1) ⁻¹' {b})
        (fun x : {x : B × Z // proj x.2 = q x.1} ↦ x.1.1), b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := hloc (q b)
  obtain ⟨z₀, hz₀⟩ := hsurj (q b)
  let pr : {x : B × Z // proj x.2 = q x.1} → B := fun x ↦ x.1.1
  have hpr : Continuous pr := continuous_fst.comp continuous_subtype_val
  let U : Set B := q ⁻¹' e.baseSet
  have hU : IsOpen U := e.open_baseSet.preimage hq
  have hbU : b ∈ U := he
  have hsrc : ∀ x : pr ⁻¹' U, x.1.1.2 ∈ e.source := fun x ↦ by
    rw [e.mem_source, x.1.2]
    exact x.2
  let H : pr ⁻¹' U ≃ₜ U × proj ⁻¹' {q b} :=
    { toFun := fun x ↦ (⟨pr x.1, x.2⟩, (e x.1.1.2).2)
      invFun := fun p ↦ ⟨⟨(p.1.1, e.toOpenPartialHomeomorph.symm (q p.1.1, p.2)),
        e.proj_symm_apply' p.1.2⟩, p.1.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        show e.toOpenPartialHomeomorph.symm (q x.1.1.1, (e x.1.1.2).2) = x.1.1.2
        rw [← x.1.2]
        exact e.symm_apply_mk_proj (hsrc x)
      right_inv := fun p ↦ by
        obtain ⟨u, f⟩ := p
        have h := congrArg Prod.snd (e.apply_symm_apply' (x := f) u.2)
        exact Prod.ext rfl h
      continuous_toFun := by
        refine Continuous.prodMk ((hpr.comp continuous_subtype_val).subtype_mk _) ?_
        refine continuous_snd.comp
          (e.toOpenPartialHomeomorph.continuousOn.comp_continuous ?_ hsrc)
        exact (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
          (continuous_subtype_val.comp continuous_fst) ?_) _) _
        refine e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous ?_ (fun p ↦ e.mem_target.2 p.1.2)
        exact (hq.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd }
  let e₁ : Trivialization (proj ⁻¹' {q b}) (fun x : pr ⁻¹' U ↦ (⟨pr x.1, x.2⟩ : U)) :=
    ofHomeomorph _ H (fun _ ↦ rfl)
  let e₂ : Trivialization (proj ⁻¹' {q b}) (fun x : pr ⁻¹' U ↦ pr x.1) :=
    e₁.codExtend hU ⟨b, hbU⟩
  haveI : Nonempty ({x : B × Z // proj x.2 = q x.1} → proj ⁻¹' {q b}) :=
    ⟨fun _ ↦ ⟨z₀, hz₀⟩⟩
  let e₃ : Trivialization (proj ⁻¹' {q b}) pr := Trivialization.domExtend (hU.preimage hpr) e₂
  refine ⟨e₃.transFiberHomeomorph (pullbackFibreHomeomorph proj q b).symm, ?_⟩
  show b ∈ e₃.baseSet
  exact ⟨⟨b, hbU⟩, mem_univ _, rfl⟩

/-- **Triviality from a contraction.** Let `pr : Z → B` be locally trivial and let
`h : B × [0, 1] → B` be continuous with `h (b, 0) = b` and `h (b, 1) = y`. If the pullback
`W = {((b, t), z) | pr z = h (b, t)} → B × [0, 1]` is homeomorphic over `B × [0, 1]` to the product
of `[0, 1]` with its part over `t = 0` (hypothesis `hI`, the homotopy invariance of bundles), then
`Z` is homeomorphic over `B` to `B × pr ⁻¹' {y}`: the part of `W` over `t = 0` is `Z`, the part over
`t = 1` is `B × pr ⁻¹' {y}`, and `hI` identifies the two slices over `B`. Source: Husemoller, Fibre
Bundles, 3rd ed. (1994), Ch. 4, proof of Corollary 10.3 (citation not checked against the text). -/
theorem trivial_of_homotopy (pr : Z → B)
    (hloc : ∀ b, ∃ e : Trivialization (pr ⁻¹' {b}) pr, b ∈ e.baseSet) (y : B)
    (h : B × unitInterval → B) (hh : Continuous h) (h0 : ∀ b, h (b, 0) = b)
    (h1 : ∀ b, h (b, 1) = y)
    (hI : (∀ x, ∃ e : Trivialization
        ((fun w : {w : (B × unitInterval) × Z // pr w.2 = h w.1} ↦ w.1.1) ⁻¹' {x})
        (fun w : {w : (B × unitInterval) × Z // pr w.2 = h w.1} ↦ w.1.1), x ∈ e.baseSet) →
      ∃ Φ : unitInterval × (fun w : {w : (B × unitInterval) × Z // pr w.2 = h w.1} ↦ w.1.1.2) ⁻¹'
          {0} ≃ₜ {w : (B × unitInterval) × Z // pr w.2 = h w.1},
        ∀ t w, (Φ (t, w)).1.1 = (w.1.1.1.1, t)) :
    ∃ Φ : B × pr ⁻¹' {y} ≃ₜ Z, ∀ b v, pr (Φ (b, v)) = b := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · haveI : IsEmpty (pr ⁻¹' {y}) := ⟨fun v ↦ hZ.false v.1⟩
    exact ⟨Homeomorph.empty, fun b v ↦ (IsEmpty.false v).elim⟩
  have hsurj : Function.Surjective pr := fun b ↦ by
    obtain ⟨e, -⟩ := hloc b
    exact ⟨(e z₀).2.1, (e z₀).2.2⟩
  have hpr : Continuous pr := continuous_iff_continuousAt.2 fun z ↦ by
    obtain ⟨e, he⟩ := hloc (pr z)
    exact e.continuousAt_proj (e.mem_source.2 he)
  obtain ⟨Φ, hΦ⟩ := hI (pullback_locallyTrivial pr hsurj hloc h hh)
  let t : {w : (B × unitInterval) × Z // pr w.2 = h w.1} → unitInterval := fun w ↦ w.1.1.2
  have hΦt : ∀ s w, t (Φ (s, w)) = s := fun s w ↦ congrArg Prod.snd (hΦ s w)
  have hB : ∀ s w, (Φ (s, w)).1.1.1 = w.1.1.1.1 := fun s w ↦ by rw [hΦ s w]
  let S0 := sliceHomeomorph t Φ hΦt 0
  let S1 := sliceHomeomorph t Φ hΦt 1
  have hA0 : ∀ w : t ⁻¹' {0}, pr w.1.1.2 = w.1.1.1.1 := fun w ↦
    w.1.2.trans ((congrArg h (Prod.ext rfl w.2 : w.1.1.1 = (w.1.1.1.1, 0))).trans (h0 _))
  have hA1 : ∀ w : t ⁻¹' {1}, pr w.1.1.2 = y := fun w ↦
    w.1.2.trans ((congrArg h (Prod.ext rfl w.2 : w.1.1.1 = (w.1.1.1.1, 1))).trans (h1 _))
  let A0 : t ⁻¹' {0} ≃ₜ Z :=
    { toFun := fun w ↦ w.1.1.2
      invFun := fun z ↦ ⟨⟨((pr z, 0), z), (h0 (pr z)).symm⟩, rfl⟩
      left_inv := fun w ↦ Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (hA0 w) w.2.symm) rfl))
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
      continuous_invFun :=
        (((hpr.prodMk continuous_const).prodMk continuous_id).subtype_mk _).subtype_mk _ }
  let A1 : t ⁻¹' {1} ≃ₜ B × pr ⁻¹' {y} :=
    { toFun := fun w ↦ (w.1.1.1.1, ⟨w.1.1.2, hA1 w⟩)
      invFun := fun p ↦ ⟨⟨((p.1, 1), p.2.1), p.2.2.trans (h1 p.1).symm⟩, rfl⟩
      left_inv := fun w ↦ Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl w.2.symm) rfl))
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.prodMk
        (((continuous_fst.comp continuous_fst).comp continuous_subtype_val).comp
          continuous_subtype_val)
        (((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((((continuous_fst.prodMk continuous_const).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _) }
  refine ⟨A1.symm.trans (S1.symm.trans (S0.trans A0)), fun b v ↦ ?_⟩
  let u : t ⁻¹' {1} := A1.symm (b, v)
  show pr (S0 (S1.symm u)).1.1.2 = b
  rw [hA0]
  show (Φ (0, (Φ.symm u.1).2)).1.1.1 = b
  rw [hB]
  have hu := hB (Φ.symm u.1).1 (Φ.symm u.1).2
  rw [Prod.mk.eta, Homeomorph.apply_symm_apply] at hu
  exact hu.symm

/-- **Normalization at a base point.** A homeomorphism `B × pr ⁻¹' {b₀} ≃ₜ Z` over `B` can be
replaced by one that is the identity on the slice over `b₀`: precompose with the inverse of its
slice at `b₀`, constant in `b`.
Source: Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 2, §2 (bundle isomorphisms over the
identity; citation not checked against the text). -/
theorem normalize_trivial (pr : Z → B) (b₀ : B) (Φ₀ : B × pr ⁻¹' {b₀} ≃ₜ Z)
    (hΦ₀ : ∀ b y, pr (Φ₀ (b, y)) = b) :
    ∃ Φ : B × pr ⁻¹' {b₀} ≃ₜ Z, (∀ b y, pr (Φ (b, y)) = b) ∧ ∀ y, Φ (b₀, y) = y := by
  let g := sliceHomeomorph pr Φ₀ hΦ₀ b₀
  refine ⟨((Homeomorph.refl B).prodCongr g.symm).trans Φ₀, fun b y ↦ hΦ₀ b _, fun y ↦ ?_⟩
  show Φ₀ (b₀, g.symm y) = y
  exact congrArg Subtype.val (g.apply_symm_apply y)

end HodgeLean.Foundations.Library.Families.BundleTriviality
