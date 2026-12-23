module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2ContinuousProduct
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2DifferentialComparison
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2Defs
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

@[expose] public section

/-! # Reformulated bridge of A3-B4a: derivatives along the reduced special fibre

Let `i : K ⟶ Z` be a closed immersion, `g₀, …, g_r` sections of `𝒪_Z` on `U`, and `w` a complex
point of `K` at which the slice ideal of the `g_j` together with the radical of the germ of `g_r`
is the maximal ideal of `𝒪_{K,w}`. Along any continuous family `γ` of complex points of `Z`
through `w`, lying in `K` with `g_r = 0`, the derivative of every regular function vanishing at
`w` is a linear combination of the derivatives of `g₀, …, g_{r−1}`: modulo the radical of `g_r`,
which vanishes on such points, the function is a combination of the `g_j`. Source: Serre,
*Géométrie algébrique et géométrie analytique*, §2; Matsumura, *Commutative Ring Theory*, §14. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Point Topology Filter

/-- Evaluation of a section is continuous on the complex points over its open. -/
theorem a3b4g_continuousOn_evaluate (X : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (W : X.left.Opens)
    (s : Γ(X.left, W)) : ContinuousOn (fun z => evaluate W s z) (overOpen (X := X) W) := by
  rw [continuousOn_iff_continuous_restrict]
  exact HodgeLean.Foundations.Analytic.anb_isHolFun_continuous _
    (HodgeLean.Foundations.Analytic.f4_isHolFun_evaluate X W s)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derivatives along the reduced special fibre are combinations of those of the coordinates. -/
theorem a3b4g_span_derivative_of_generation
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} (i : K ⟶ Z) [IsClosedImmersion i]
    [LocallyOfFiniteType (i ≫ q)] [QuasiCompact (i ≫ q)] [IsSeparated (i ≫ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Z.Opens) {r : ℕ} (g : Fin (r + 1) → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hgen : a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔
      a3b4g_familyRadical q i U g 0 wC.underlying hw =
        maximalIdeal (K.presheaf.stalk wC.underlying))
    (γ : E → ComplexPoint (Over.mk q)) (a : E)
    (hγa : γ a = Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) wC)
    (hγc : ContinuousAt γ a)
    (hγK : ∀ᶠ u in 𝓝 a,
      γ u ∈ Set.range (Point.map (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q)))
    (hγr : ∀ᶠ u in 𝓝 a, evaluate (X := Over.mk q) U (g (Fin.last r)) (γ u) = 0)
    (hgd : ∀ k : Fin r,
      DifferentiableAt ℂ (fun u => evaluate (X := Over.mk q) U (g k.castSucc) (γ u)) a)
    (hg0 : ∀ k : Fin r, evaluate (X := Over.mk q) U (g k.castSucc) (γ a) = 0)
    (W : Z.Opens) (F : Γ(Z, W)) (hxW : i.base wC.underlying ∈ W)
    (hF0 : evaluate (X := Over.mk q) W F (γ a) = 0) :
    ∃ α : Fin r → ℂ, HasFDerivAt (fun u => evaluate (X := Over.mk q) W F (γ u))
      (∑ k, α k • fderiv ℂ (fun u => evaluate (X := Over.mk q) U (g k.castSucc) (γ u)) a) a := by
  classical
  let XK := Over.mk (i ≫ q)
  let φ : XK ⟶ Over.mk q := Over.homMk i rfl
  haveI : LocallyOfFiniteType XK.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ q))
  haveI : QuasiCompact XK.hom := inferInstanceAs (QuasiCompact (i ≫ q))
  haveI : IsSeparated XK.hom := inferInstanceAs (IsSeparated (i ≫ q))
  set w := wC.underlying with hwdef
  let gs : Fin (r + 1) → Γ(K, i ⁻¹ᵁ U) := fun j =>
    i.app U (g j - a3b4a_gysin_sectionConst q U ((0 : Fin (r + 1) → ℂ) j))
  have hgs : ∀ j, gs j = i.app U (g j) := fun j => by
    simp only [gs, Pi.zero_apply, map_zero, sub_zero]
  let γj : Fin (r + 1) → K.presheaf.stalk w := fun j => K.presheaf.germ (i ⁻¹ᵁ U) w hw (gs j)
  have hFm : K.presheaf.germ (i ⁻¹ᵁ W) w hxW (i.app W F) ∈ maximalIdeal (K.presheaf.stalk w) := by
    apply a3b4g_mem_of_stalkHom_eq_zero wC
    refine (a3b4g_stalkHom_germ (X := XK) (i ⁻¹ᵁ W) (i.app W F) wC hxW).trans ?_
    change evaluate (φ.left ⁻¹ᵁ W) (φ.left.app W F) wC = 0
    rw [← Point.evaluate_map, ← hγa, hF0]
  rw [← hgen, Submodule.mem_sup] at hFm
  obtain ⟨y, hy, z, hz, hyz⟩ := hFm
  have hslice : a3b4g_sliceIdeal q i U g 0 w hw = Ideal.span (Set.range γj) := by
    rw [a3b4g_sliceIdeal, Ideal.ofList]
    congr 1
    ext t
    simp only [a3b4a_gysin_sliceSequence, List.mem_ofFn, Set.mem_range, Set.mem_setOf_eq, γj, gs]
  rw [hslice] at hy
  obtain ⟨cc, hcc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hy
  obtain ⟨N, hN⟩ := hz
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp hN
  -- sections representing the coefficients
  choose Wc hwc sc hsc using fun j => K.presheaf.exists_germ_eq (cc j)
  obtain ⟨Wz, hwz, sz, hsz⟩ := K.presheaf.exists_germ_eq z
  obtain ⟨Wd, hwd, sd, hsd⟩ := K.presheaf.exists_germ_eq c'
  let W₀ : K.Opens := i ⁻¹ᵁ W ⊓ i ⁻¹ᵁ U ⊓ Wz ⊓ Wd ⊓ ⨅ j, Wc j
  have hwW₀ : w ∈ W₀ := ⟨⟨⟨⟨hxW, hw⟩, hwz⟩, hwd⟩, by
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hwc⟩
  have hW₀W : W₀ ≤ i ⁻¹ᵁ W := fun _ h => h.1.1.1.1
  have hW₀U : W₀ ≤ i ⁻¹ᵁ U := fun _ h => h.1.1.1.2
  have hW₀z : W₀ ≤ Wz := fun _ h => h.1.1.2
  have hW₀d : W₀ ≤ Wd := fun _ h => h.1.2
  have hW₀c : ∀ j, W₀ ≤ Wc j := fun j => inf_le_right.trans (iInf_le _ j)
  let res : ∀ {V : K.Opens}, W₀ ≤ V → Γ(K, V) → Γ(K, W₀) := fun h t =>
    K.presheaf.map (homOfLE h).op t
  have hgerm_res : ∀ {V : K.Opens} (h : W₀ ≤ V) (hwV : w ∈ V) (t : Γ(K, V)),
      K.presheaf.germ W₀ w hwW₀ (res h t) = K.presheaf.germ V w hwV t := fun h hwV t =>
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  let F₀ := res hW₀W (i.app W F)
  let g₀ : Fin (r + 1) → Γ(K, W₀) := fun j => res hW₀U (gs j)
  let c₀ : Fin (r + 1) → Γ(K, W₀) := fun j => res (hW₀c j) (sc j)
  let z₀ := res hW₀z sz
  let d₀ := res hW₀d sd
  have hE1 : K.presheaf.germ W₀ w hwW₀ F₀ =
      K.presheaf.germ W₀ w hwW₀ (∑ j, c₀ j * g₀ j + z₀) := by
    rw [map_add, map_sum, hgerm_res hW₀W hxW, hgerm_res hW₀z hwz, ← hyz, ← hcc, hsz]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hgerm_res (hW₀c j) (hwc j), hgerm_res hW₀U hw, hsc j]
  have hE2 : K.presheaf.germ W₀ w hwW₀ (z₀ ^ N) =
      K.presheaf.germ W₀ w hwW₀ (d₀ * g₀ (Fin.last r)) := by
    rw [map_pow, map_mul, hgerm_res hW₀z hwz, hgerm_res hW₀d hwd, hgerm_res hW₀U hw, hsz, hsd, hc']
  obtain ⟨W₁, hw₁, i₁, i₁', heq₁⟩ := TopCat.Presheaf.germ_eq _ w hwW₀ hwW₀ _ _ hE1
  obtain ⟨W₂, hw₂, i₂, i₂', heq₂⟩ := TopCat.Presheaf.germ_eq _ w hwW₀ hwW₀ _ _ hE2
  let W₃ : K.Opens := W₁ ⊓ W₂
  have hw₃ : w ∈ W₃ := ⟨hw₁, hw₂⟩
  have h31 : W₃ ≤ W₁ := inf_le_left
  have h32 : W₃ ≤ W₂ := inf_le_right
  have hW₃₀ : W₃ ≤ W₀ := h31.trans i₁.le
  -- evaluation identities at complex points of `K` over `W₃`
  have hev1 : ∀ p : ComplexPoint XK, p.underlying ∈ W₃ →
      evaluate (X := XK) W₀ F₀ p = ∑ j, evaluate (X := XK) W₀ (c₀ j) p *
        evaluate (X := XK) W₀ (g₀ j) p + evaluate (X := XK) W₀ z₀ p := by
    intro p hp
    have hA := Point.evaluate_res (X := XK) i₁.le F₀ p (h31 hp)
    have hB := Point.evaluate_res (X := XK) i₁.le (∑ j, c₀ j * g₀ j + z₀) p (h31 hp)
    have hC : evaluate (X := XK) W₁ (XK.left.presheaf.map (homOfLE i₁.le).op F₀) p =
        evaluate (X := XK) W₁ (XK.left.presheaf.map (homOfLE i₁.le).op
          (∑ j, c₀ j * g₀ j + z₀)) p := congrArg (fun t => evaluate (X := XK) W₁ t p) heq₁
    rw [hA, hC, ← hB, a3b4g_evaluate_add, a3b4g_evaluate_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => a3b4g_evaluate_mul _ _ _ _
  have hev2 : ∀ p : ComplexPoint XK, p.underlying ∈ W₃ →
      evaluate (X := XK) W₀ z₀ p ^ N = evaluate (X := XK) W₀ d₀ p *
        evaluate (X := XK) W₀ (g₀ (Fin.last r)) p := by
    intro p hp
    have hA := Point.evaluate_res (X := XK) i₂.le (z₀ ^ N) p (h32 hp)
    have hB := Point.evaluate_res (X := XK) i₂.le (d₀ * g₀ (Fin.last r)) p (h32 hp)
    have hC : evaluate (X := XK) W₂ (XK.left.presheaf.map (homOfLE i₂.le).op (z₀ ^ N)) p =
        evaluate (X := XK) W₂ (XK.left.presheaf.map (homOfLE i₂.le).op
          (d₀ * g₀ (Fin.last r))) p := congrArg (fun t => evaluate (X := XK) W₂ t p) heq₂
    have hpow : ∀ (t : Γ(K, W₀)) (n : ℕ), evaluate (X := XK) W₀ (t ^ n) p =
        evaluate (X := XK) W₀ t p ^ n := by
      intro t n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        unfold evaluate
        rw [dif_pos (hW₃₀ hp), map_one, map_one]
      | succ n ih => rw [pow_succ, a3b4g_evaluate_mul, ih, pow_succ]
    rw [← hpow, hA, hC, ← hB, a3b4g_evaluate_mul]
  have hevF : ∀ p : ComplexPoint XK, p.underlying ∈ W₀ →
      evaluate (X := XK) W₀ F₀ p = evaluate (X := Over.mk q) W F (Point.map φ p) := by
    intro p hp
    rw [Point.evaluate_map]
    exact (Point.evaluate_res (X := XK) hW₀W (i.app W F) p hp).symm
  have hevg : ∀ j, ∀ p : ComplexPoint XK, p.underlying ∈ W₀ →
      evaluate (X := XK) W₀ (g₀ j) p = evaluate (X := Over.mk q) U (g j) (Point.map φ p) := by
    intro j p hp
    rw [Point.evaluate_map]
    refine (Point.evaluate_res (X := XK) hW₀U (gs j) p hp).symm.trans ?_
    rw [hgs j]
    rfl
  -- the points of `K` over the family
  haveI : IsClosedImmersion φ.left := inferInstanceAs (IsClosedImmersion i)
  have hemb : Topology.IsEmbedding (Point.map φ) :=
    ComplexPoint.isEmbedding_map_of_closedImmersion φ
  let κ : E → ComplexPoint XK := fun u =>
    if h : γ u ∈ Set.range (Point.map φ) then h.choose else wC
  have hκ : ∀ᶠ u in 𝓝 a, Point.map φ (κ u) = γ u := hγK.mono fun u hu => by
    change Point.map φ (dite _ _ _) = _
    rw [dif_pos hu]
    exact hu.choose_spec
  have hκa : κ a = wC := by
    apply hemb.injective
    rw [hκ.self_of_nhds, hγa]
  have hκc : ContinuousAt κ a := by
    rw [hemb.isInducing.continuousAt_iff]
    exact hγc.congr (hκ.mono fun u h => h.symm)
  have hκW : ∀ᶠ u in 𝓝 a, (κ u).underlying ∈ W₃ :=
    hκc.preimage_mem_nhds ((isOpen_overOpen (X := XK) W₃).mem_nhds (by
      change (κ a).underlying ∈ W₃
      rw [hκa]
      exact hw₃))
  let C : Fin r → E → ℂ := fun k u => evaluate (X := XK) W₀ (c₀ k.castSucc) (κ u)
  let G : Fin r → E → ℂ := fun k u => evaluate (X := Over.mk q) U (g k.castSucc) (γ u)
  have hFeq : (fun u => evaluate (X := Over.mk q) W F (γ u)) =ᶠ[𝓝 a]
      (fun u => ∑ k, C k u * G k u) := by
    filter_upwards [hκ, hκW, hγr] with u hu hW hr
    have hW0 : (κ u).underlying ∈ W₀ := hW₃₀ hW
    have hz0 : evaluate (X := XK) W₀ z₀ (κ u) = 0 := by
      apply IsReduced.eq_zero
      refine ⟨N, ?_⟩
      rw [hev2 _ hW, hevg _ _ hW0, hu, hr, mul_zero]
    rw [← hu, ← hevF _ hW0, hev1 _ hW, hz0, add_zero, Fin.sum_univ_castSucc, hevg _ _ hW0, hu, hr,
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hevg _ _ hW0, hu]
  have hderiv : HasFDerivAt (fun u => ∑ k, C k u * G k u)
      (∑ k, C k a • fderiv ℂ (G k) a) a := by
    apply HasFDerivAt.fun_sum
    intro k _
    have hCc : ContinuousAt (C k) a := by
      have h1 : ContinuousAt (fun p => evaluate (X := XK) W₀ (c₀ k.castSucc) p) (κ a) :=
        (a3b4g_continuousOn_evaluate XK W₀ _).continuousAt
          ((isOpen_overOpen (X := XK) W₀).mem_nhds (by
            change (κ a).underlying ∈ W₀
            rw [hκa]
            exact hwW₀))
      exact h1.comp hκc
    exact a3b4g_hasFDerivAt_mul_of_continuousAt hCc (hgd k).hasFDerivAt (hg0 k)
  exact ⟨fun k => C k a, hderiv.congr_of_eventuallyEq hFeq⟩

end HodgeLean.Adapters
