module

public import HodgeLean.Adapters.IntersectionProductCCGerms
public import HodgeLean.Adapters.IntersectionProductCCZero
public import HodgeLean.Adapters.IntersectionProductCCUnit
public import HodgeLean.Adapters.IntersectionProductCCDiagonalLocal
public import HodgeLean.Adapters.IntersectionProductCCExternalNormal
public import HodgeLean.Adapters.IntersectionProductCCNormalProduct
public import HodgeLean.Adapters.IntersectionProductDefs
public import HodgeLean.Adapters.IntersectionProductMovingRoberts
public import HodgeLean.Adapters.IntersectionProductCMComponent
public import HodgeLean.Adapters.KleimanProduct
public import HodgeLean.Adapters.IntersectionProductTor
public import HodgeLean.Adapters.IntersectionProductStalk
public import HodgeLean.Adapters.IntersectionProductCycle
public import HodgeLean.Adapters.IntersectionProductRatEquivMoving
public import HodgeLean.Adapters.IntersectionProductBlochGraph
public import HodgeLean.Adapters.IntersectionProductBlochHomotopy
public import HodgeLean.Adapters.IntersectionProductBlochResidual
public import HodgeLean.Adapters.IntersectionProductScaf
public import HodgeLean.Adapters.IntersectionProductLocalAssembly

@[expose] public section

/-! # Proof obligations for Serre's intersection product on cycles -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.RealDefs

namespace HodgeLean.Adapters

universe u

/-! ## Local algebra -/

theorem a3i_stalkIdeal_isPrime_aux (X : Scheme.{u}) (z u : X) (h : u ⤳ z) :
    (a3i_stalkIdeal X z u).IsPrime := by
  classical
  have hex : ∃ p : Spec (X.presheaf.stalk z), X.fromSpecStalk z p = u := by
    have : u ∈ Set.range (X.fromSpecStalk z) := by
      rw [Scheme.range_fromSpecStalk]; exact h
    exact this
  rw [a3i_stalkIdeal]
  split
  · exact PrimeSpectrum.isPrime _
  · exact absurd hex ‹_›

theorem a3i_stalkIdeal_eq_top_aux (X : Scheme.{u}) (z u : X) (h : ¬ u ⤳ z) :
    a3i_stalkIdeal X z u = ⊤ := by
  classical
  have hex : ¬ ∃ p : Spec (X.presheaf.stalk z), X.fromSpecStalk z p = u := by
    rintro ⟨p, hp⟩
    have : u ∈ Set.range (X.fromSpecStalk z) := ⟨p, hp⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact h this
  simp [a3i_stalkIdeal, hex]

theorem a3i_torLength_zero_aux (X : Scheme.{u}) [IsLocallyNoetherian X] (u v : X)
    (y : (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subscheme) :
    Module.length (X.presheaf.stalk ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y))
        (a3i_torModule X ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y) u v 0) =
      ccm11_intersectionLength X (ccm3_primeIdeal X u) (ccm3_primeIdeal X v) y := by
  obtain ⟨hzu, hzv⟩ := a3l_specializes_of_subscheme u v y
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y)) isOpen_univ
  have hker := a3l_ker_stalkMap_subschemeι _ y ⟨U, hU⟩ hzU
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup,
    a3l_map_primeIdeal_eq_stalkIdeal hzu, a3l_map_primeIdeal_eq_stalkIdeal hzv] at hker
  unfold a3i_torModule ccm11_intersectionLength
  rw [(a3l_tor0Iso _ _).toLinearEquiv.length_eq]
  exact (a3l_length_tensor_quot _ _).trans
    (a3l_length_quot_ker _
      ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι.stalkMap_surjective y) _ hker)

theorem a3i_torLength_succ_eq_zero_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hu : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u))
    (hv : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) (i : ℕ) :
    Module.length
        (X.left.presheaf.stalk ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y))
        (a3i_torModule X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
          u v (i + 1)) = 0 := by
  set z := (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y with hzdef
  have : IsRegularLocalRing (X.left.presheaf.stalk z) := a3c_isRegularLocalRing_stalk X z
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨-, -, n, a, b, hn, ha, hb, hnab⟩ := a3c_component_dims X u v hp y hy
  have hdim : ringKrullDim (X.left.presheaf.stalk z) ≤
      ringKrullDim (X.left.presheaf.stalk z ⧸ a3i_stalkIdeal X.left z u) +
        ringKrullDim (X.left.presheaf.stalk z ⧸ a3i_stalkIdeal X.left z v) := by
    rw [hn, ha, hb, hnab]
    exact_mod_cast le_rfl
  have hfin := (ccm11_intersectionLength_finite_pos X.left _ _ y hy).2
  rw [← a3i_torLength_zero_aux X.left u v y, a3i_torModule, a3c_length_tor_zero] at hfin
  obtain ⟨K, hK⟩ := a3c_exists_pow_le_annihilator (Module.length_ne_top_iff.mp hfin.ne)
  rw [Ideal.annihilator_quotient] at hK
  rw [Module.length_eq_zero_iff, a3i_torModule]
  exact ModuleCat.isZero_iff_subsingleton.mp
    (a3c_isZero_tor_succ_of_isCMQuotient _ _ hu hv K hK hdim i)

theorem a3i_serreMult_eq_intersectionLength_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hu : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u))
    (hv : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) :
    a3i_serreMult X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
        u v =
      ((ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
        (ccm3_primeIdeal X.left v) y).toNat : ℤ) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [a3i_serreMult, Finset.sum_range_succ', Finset.sum_eq_zero (fun i _ => by
    rw [a3i_torLength_succ_eq_zero_aux X u v hp y hy hu hv i]
    simp), zero_add, pow_zero, one_mul, a3i_torLength_zero_aux X.left u v y]

theorem a3i_isCMQuotient_of_intersectionLength_eq_one_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (h1 : ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y = 1) :
    a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u) ∧
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v) := by
  set z := (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y with hzdef
  have : IsRegularLocalRing (X.left.presheaf.stalk z) := a3c_isRegularLocalRing_stalk X z
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨huz, hvz, n, a, b, hn, ha, hb, hnab⟩ := a3c_component_dims X u v hp y hy
  have h0 := a3i_torLength_zero_aux X.left u v y
  rw [h1, a3i_torModule, a3c_length_tor_zero] at h0
  have hmax : a3i_stalkIdeal X.left z u ⊔ a3i_stalkIdeal X.left z v =
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk z) := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def] at h0
    exact IsLocalRing.eq_maximalIdeal h0
  have hle : ∀ w, w ⤳ z → a3i_stalkIdeal X.left z w ≤
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk z) := fun w hw => by
    obtain ⟨p, -, heq⟩ := a3c_stalkIdeal_spec X.left z w hw
    rw [heq]
    exact IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime p).ne_top
  exact a3c_isCMQuotient_pair _ _ (hle u huz) (hle v hvz) hmax a b n hn ha hb hnab.le

theorem a3i_serreMult_eq_one_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (h1 : ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y = 1) :
    a3i_serreMult X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
      u v = 1 := by
  obtain ⟨hu, hv⟩ := a3i_isCMQuotient_of_intersectionLength_eq_one_aux X u v hp y hy h1
  rw [a3i_serreMult_eq_intersectionLength_aux X u v hp y hy hu hv, h1]
  rfl

/-! ## The intersection cycle -/

theorem a3i_intersectPrime_eq_intersectionCycle_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [QuasiCompact X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (hcm : ∀ y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme,
      closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme →
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
          ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u) ∧
        a3i_IsCMQuotient (a3i_stalkIdeal X.left
          ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) :
    a3i_intersectPrime X.left u v =
      ccm11_intersectionCycle X.left (ccm3_primeIdeal X.left u) (ccm3_primeIdeal X.left v) := by
  classical
  unfold a3i_intersectPrime ccm11_intersectionCycle
  refine finsum_congr fun y => ?_
  split_ifs with hy
  · rw [a3i_serreMult_eq_intersectionLength_aux X u v hp y hy (hcm y hy).1 (hcm y hy).2]
    rfl
  · rfl

theorem a3i_intersect_mem_codimCycles_aux (X : Scheme.{u}) [IsNoetherian X] (p q : ℕ)
    (c d : AlgebraicCycle X ℚ) (hc : c ∈ a3i_codimCycles X ℚ p) (hd : d ∈ a3i_codimCycles X ℚ q)
    (hcd : a3i_CyclesMeetProperly X c d) :
    a3i_intersect X c d ∈ a3i_codimCycles X ℚ (p + q) := by
  classical
  intro x hx
  obtain ⟨u, hu⟩ := a3c_exists_of_finsum_apply_ne_zero _ x hx
  obtain ⟨v, hv⟩ := a3c_exists_of_finsum_apply_ne_zero _ x hu
  rw [Function.locallyFinsuppWithin.mapRange_apply] at hv
  have hcu : c u ≠ 0 := fun h => hv (by rw [h, zero_mul, zero_mul])
  have hdv : d v ≠ 0 := fun h => hv (by rw [h, mul_zero, zero_mul])
  have hI : a3i_intersectPrime X u v x ≠ 0 := fun h => hv (by rw [h, mul_zero])
  unfold a3i_intersectPrime at hI
  obtain ⟨y, hy⟩ := a3c_exists_of_finsum_apply_ne_zero _ x hI
  split_ifs at hy with hcomp
  · have hx' : (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y = x := by
      by_contra hne
      exact hy (by rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right (Ne.symm hne)])
    rw [← hx', hcd u v hcu hdv y hcomp, hc u hcu, hd v hdv]
    push_cast
    rfl
  · exact (hy rfl).elim

theorem a3i_meetProperly_self_iff_aux (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (u : X.left) :
    a3i_MeetProperly X.left u u ↔ Order.coheight u = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hJ := a3c_support_primeIdeal X.left u
  unfold a3i_MeetProperly
  rw [sup_idem]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := a3c_exists_subschemeι_eq _ u hJ
    have h2 := h w ((a3c_mem_irreducibleComponents_iff _ u hJ w).2 hw)
    rw [hw] at h2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top X.left u)
    rw [← hn] at h2 ⊢
    norm_cast at h2 ⊢
    omega
  · intro h0 w hw
    rw [(a3c_mem_irreducibleComponents_iff _ u hJ w).1 hw, h0, add_zero]

theorem a3i_intersect_fundamental_left_aux (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    (c : AlgebraicCycle X ℚ) :
    a3i_intersect X (a3i_fundamental X) c = c := by
  classical
  let t := (a3c_support_finite c).toFinset
  have ht : ∀ v ∉ t, c v = 0 := fun v hv => by simpa [t] using hv
  have hs : ∀ u ∉ ({genericPoint X} : Finset X), a3i_fundamental X u = 0 := fun u hu => by
    rw [Finset.mem_singleton] at hu
    simp [a3i_fundamental, hu]
  have hη : a3i_fundamental X (genericPoint X) = 1 := by simp [a3i_fundamental]
  rw [a3c_intersect_eq_sum X _ c {genericPoint X} t hs ht, Finset.sum_singleton]
  ext x
  rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  simp only [Function.locallyFinsuppWithin.mapRange_apply, a3c_intersectPrime_genericPoint,
    a3i_serreMult_symm_aux X _ (genericPoint X), a3c_serreMult_self_genericPoint, hη,
    Function.locallyFinsuppWithin.single_apply]
  by_cases hx : x ∈ t
  · rw [Finset.sum_eq_single x]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · exact fun h => (h hx).elim
  · rw [ht x hx]
    refine Finset.sum_eq_zero fun v hv => ?_
    have : x ≠ v := fun h => hx (h ▸ hv)
    simp [this]

/-! ## Moving, independence and the ring structure -/

theorem a3i_moving_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (p : ℕ) (α β : AlgebraicCycle X.left ℚ)
    (hα : α ∈ a3i_codimCycles X.left ℚ p) :
    ∃ α' ∈ a3i_codimCycles X.left ℚ p, α' - α ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left α' β :=
  a3m_moving X p α β hα

/-- Translation operators for a general projection (`a3h_GeneralTranslation`), from translation
operators up to cone residuals and Roberts' main lemma over the line for the residuals
(`a3h_generalTranslation_of_residual`, `a3h_roberts_points`).
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, §2; J. Roberts, *Chow's moving lemma*, in *Algebraic Geometry, Oslo 1970* (1972),
89–96, Main Lemma. -/
theorem a3h_generalTranslation_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3h_GeneralTranslation X :=
  a3h_generalTranslation_of_residual X (a3h_generalTranslationR_aux X)

/-- Bloch's homotopy operators (`a3k_HomotopyOperators`): for finitely many members `S` of
`X × ℙ¹` dominating `ℙ¹` of excess at most `k + 1` against `β`, `H y = Θ₁ ((π × id)_*[Y])` and
`h D = Θ₀ (π_*[D])` for a general finite projection `π : X → ℙⁿ` and its translation operator
(`a3h_homotopyOperators_of_translation`); `∂_t (H y) = h(∂ y)` by the face compatibility of `Θ`
and `π_* ∂ = ∂ (π × id)_*` (`a3h_push_bd`).
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, §2; J. Roberts, *Chow's moving lemma*, in *Algebraic Geometry, Oslo 1970* (1972),
89–96, Main Lemma. -/
theorem a3k_homotopyOperators_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3k_HomotopyOperators X :=
  a3h_homotopyOperators_of_translation X (a3h_generalTranslation_aux X)

/-- The homotopy of the relative moving step (`a3k_Homotopy`), from Bloch's homotopy operators
(`a3k_homotopy_of_operators`): `W = Σ_y Z(y) H(y)` has `∂_t W = h(∂Z)`, and the components of
`∂Z` meet `β` properly.
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, §2. -/
theorem a3k_homotopy_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3k_Homotopy X :=
  a3k_homotopy_of_operators X (a3k_homotopyOperators_aux X)

/-- The relative moving step (`a3k_Step`): a chain on `X × ℙ¹` of excess at most `k + 1`
against `β` whose boundary meets `β` properly has the same boundary, modulo boundaries of members
in good position, as a chain of excess at most `k` whose boundary meets `β` properly. From the
homotopy `a3k_homotopy_aux` and `∂∂ = 0` on `X × ℙ¹ × ℙ¹` (`a3k_bd_bd`), by
`a3k_step_of_homotopy`.
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, §2; J. Roberts, *Chow's moving lemma*, in *Algebraic Geometry, Oslo 1970* (1972),
89–96, Main Lemma. -/
theorem a3k_step_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3k_Step X :=
  a3k_step_of_homotopy X (a3k_homotopy_aux X)

/-- The moving lemma for rational equivalence in families over `ℙ¹` (`a3o_MovingRatEquiv`), the
input of `a3o_intersect_ratEquiv_of_moving`: the degree-one case of Bloch's moving lemma, from
the relative moving step (`a3k_step_aux`, by induction on the excess,
`a3k_movingRatEquiv_of_step`) and Fulton's description of the cycles rationally equivalent to
zero as boundaries of chains on `X × ℙ¹` (`a3k_ratAll_bd`).
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, main theorem; Fulton, *Intersection Theory*, second edition, Proposition 1.6. -/
theorem a3o_movingRatEquiv_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3o_MovingRatEquiv X :=
  a3k_movingRatEquiv_of_step X (a3k_step_aux X) (a3k_ratAll_bd X)

theorem a3i_intersect_ratEquiv_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α α' β : AlgebraicCycle X.left ℚ) (hα : α - α' ∈ a3i_ratAll X.left)
    (h : a3i_CyclesMeetProperly X.left α β) (h' : a3i_CyclesMeetProperly X.left α' β) :
    a3i_intersect X.left α β - a3i_intersect X.left α' β ∈ a3i_ratAll X.left :=
  a3o_intersect_ratEquiv_of_moving X (a3o_movingRatEquiv_aux X) α α' β hα h h'

namespace IntersectionProductRing

theorem pair_independence (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α α' β β' : AlgebraicCycle X.left ℚ)
    (hα : α - α' ∈ a3i_ratAll X.left) (hβ : β - β' ∈ a3i_ratAll X.left)
    (hαβ : a3i_CyclesMeetProperly X.left α β)
    (hα'β : a3i_CyclesMeetProperly X.left α' β)
    (hβα' : a3i_CyclesMeetProperly X.left β α')
    (hβ'α' : a3i_CyclesMeetProperly X.left β' α') :
    a3i_intersect X.left α β - a3i_intersect X.left α' β' ∈ a3i_ratAll X.left := by
  have h₁ := a3i_intersect_ratEquiv_aux X α α' β hα hαβ hα'β
  have h₂ := a3i_intersect_ratEquiv_aux X β β' α' hβ hβα' hβ'α'
  rw [a3i_intersect_symm_aux X.left β α', a3i_intersect_symm_aux X.left β' α'] at h₂
  rw [← sub_add_sub_cancel (a3i_intersect X.left α β)
    (a3i_intersect X.left α' β) (a3i_intersect X.left α' β')]
  exact add_mem h₁ h₂

end IntersectionProductRing

theorem a3i_chowMul_mk_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α β : AlgebraicCycle X.left ℚ)
    (h : a3i_CyclesMeetProperly X.left α β) :
    a3i_chowMul X.left (QuotientAddGroup.mk α) (QuotientAddGroup.mk β) =
      QuotientAddGroup.mk (a3i_intersect X.left α β) := by
  classical
  unfold a3i_chowMul
  have hex : ∃ αβ : AlgebraicCycle X.left ℚ × AlgebraicCycle X.left ℚ,
      (QuotientAddGroup.mk αβ.1 : a3i_ChowTotal X.left) = QuotientAddGroup.mk α ∧
        (QuotientAddGroup.mk αβ.2 : a3i_ChowTotal X.left) = QuotientAddGroup.mk β ∧
        a3i_CyclesMeetProperly X.left αβ.1 αβ.2 := ⟨(α, β), rfl, rfl, h⟩
  rw [dif_pos hex]
  let c := (Classical.choose hex).1
  let d := (Classical.choose hex).2
  have hcd : a3i_CyclesMeetProperly X.left c d := (Classical.choose_spec hex).2.2
  have hc : c - α ∈ a3i_ratAll X.left :=
    (QuotientAddGroup.eq_iff_sub_mem).1 (Classical.choose_spec hex).1
  have hd : d - β ∈ a3i_ratAll X.left :=
    (QuotientAddGroup.eq_iff_sub_mem).1 (Classical.choose_spec hex).2.1
  obtain ⟨α', hα', hα'd, hα'β⟩ := IntersectionProductRing.moving_total_pair X α d β
  have hcα' : c - α' ∈ a3i_ratAll X.left := by
    rw [← sub_add_sub_cancel c α α']
    exact add_mem hc (by simpa [neg_sub] using neg_mem_iff.mpr hα')
  have h₁ := IntersectionProductRing.pair_independence X c α' d d hcα'
    (by simpa using (a3i_ratAll X.left).zero_mem) hcd hα'd
    (IntersectionProductRing.cyclesMeetProperly_symm X.left α' d hα'd)
    (IntersectionProductRing.cyclesMeetProperly_symm X.left α' d hα'd)
  have h₂ := IntersectionProductRing.pair_independence X α α' β d
    (by simpa [neg_sub] using neg_mem_iff.mpr hα')
    (by simpa [neg_sub] using neg_mem_iff.mpr hd) h hα'β
    (IntersectionProductRing.cyclesMeetProperly_symm X.left α' β hα'β)
    (IntersectionProductRing.cyclesMeetProperly_symm X.left α' d hα'd)
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  rw [← sub_add_sub_cancel (a3i_intersect X.left c d)
    (a3i_intersect X.left α' d) (a3i_intersect X.left α β)]
  exact add_mem h₁ (by simpa [neg_sub] using neg_mem_iff.mpr h₂)

theorem a3i_chowMul_comm_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b : a3i_ChowTotal X.left) :
    a3i_chowMul X.left a b = a3i_chowMul X.left b a := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    induction b using QuotientAddGroup.induction_on with
    | _ β =>
      obtain ⟨α', hr, hp⟩ := IntersectionProductRing.moving_total X α β
      have heq : (QuotientAddGroup.mk α' : a3i_ChowTotal X.left) = QuotientAddGroup.mk α :=
        (QuotientAddGroup.eq_iff_sub_mem).2 hr
      rw [← heq, a3i_chowMul_mk_aux X α' β hp,
        a3i_chowMul_mk_aux X β α' (IntersectionProductRing.cyclesMeetProperly_symm X.left α' β hp),
        a3i_intersect_symm_aux]

theorem a3i_chowMul_assoc_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b c : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a3i_chowMul X.left a b) c =
      a3i_chowMul X.left a (a3i_chowMul X.left b c) :=
  a3i_assoc_global_assembly X (a3i_chowMul_mk_aux X) a b c

theorem a3i_chowMul_fundamental_left_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (a : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (QuotientAddGroup.mk (a3i_fundamental X.left)) a = a := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    obtain ⟨α', hr, hp⟩ := IntersectionProductRing.moving_total X α (a3i_fundamental X.left)
    have heq : (QuotientAddGroup.mk α' : a3i_ChowTotal X.left) = QuotientAddGroup.mk α :=
      (QuotientAddGroup.eq_iff_sub_mem).2 hr
    rw [a3i_chowMul_comm_aux, ← heq, a3i_chowMul_mk_aux X α' (a3i_fundamental X.left) hp,
      a3i_intersect_symm_aux, a3i_intersect_fundamental_left_aux]

theorem a3i_chowMul_add_left_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a a' b : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a + a') b = a3i_chowMul X.left a b + a3i_chowMul X.left a' b := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    induction a' using QuotientAddGroup.induction_on with
    | _ α' =>
      induction b using QuotientAddGroup.induction_on with
      | _ β =>
        obtain ⟨β', hr, hpα, hpα'⟩ := IntersectionProductRing.moving_total_pair X β α α'
        have heq : (QuotientAddGroup.mk β' : a3i_ChowTotal X.left) = QuotientAddGroup.mk β :=
          (QuotientAddGroup.eq_iff_sub_mem).2 hr
        have hα := IntersectionProductRing.cyclesMeetProperly_symm X.left β' α hpα
        have hα' := IntersectionProductRing.cyclesMeetProperly_symm X.left β' α' hpα'
        have hadd := IntersectionProductRing.cyclesMeetProperly_add_left X.left α α' β' hα hα'
        change a3i_chowMul X.left (QuotientAddGroup.mk (α + α')) (QuotientAddGroup.mk β) =
          a3i_chowMul X.left (QuotientAddGroup.mk α) (QuotientAddGroup.mk β) +
            a3i_chowMul X.left (QuotientAddGroup.mk α') (QuotientAddGroup.mk β)
        rw [← heq, a3i_chowMul_mk_aux X (α + α') β' hadd,
          a3i_chowMul_mk_aux X α β' hα, a3i_chowMul_mk_aux X α' β' hα',
          a3i_intersect_add_left_aux]
        rfl

/-! ## Projection formula and cycle classes -/

theorem a3i_projection_formula_aux {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : X ⟶ Y)
    [Flat f.left] [IsProper f.left] (α : AlgebraicCycle X.left ℚ)
    (β : AlgebraicCycle Y.left ℚ)
    (h₁ : a3i_CyclesMeetProperly X.left α (ccm3_flatPullback f.left β))
    (h₂ : a3i_CyclesMeetProperly Y.left (a1p_pushforward f.left α) β) :
    a1p_pushforward f.left (a3i_intersect X.left α (ccm3_flatPullback f.left β)) -
        a3i_intersect Y.left (a1p_pushforward f.left α) β ∈ a3i_ratAll Y.left := by
  rw [a3i_projection_global_assembly f α β h₁ h₂, sub_self]
  exact (a3i_ratAll Y.left).zero_mem

/-! ## Cycle-class comparison through translation -/

open AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3cc_exists_good_translate (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c d : AlgebraicCycle X.left ℚ) :
    ∃ t : ComplexPoint X,
      (∀ x y, c x ≠ 0 → d y ≠ 0 → t ∈ hc9k_transverseLocus X x y) ∧
      (∀ x y, c x ≠ 0 → d y ≠ 0 →
      ∀ w : (ccm3_primeIdeal X.left x ⊔
        ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme,
        closure ({w} : Set (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme) ∈
            irreducibleComponents (ccm3_primeIdeal X.left x ⊔
              ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme →
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) ∧
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X
              (hc9k_translatePoint X t y) 0 : Set X.left)) := by
  classical
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose U hU hUt using fun e : X.left × X.left ↦
    hc9k_transverseLocus_contains_nonempty_open_aux X e.1 e.2
  choose W hW hWt using fun e : X.left × X.left ↦
    hc9k_singular_intersections_smaller_aux X e.1 e.2
  let S : Set (X.left × X.left) := Function.support c ×ˢ Function.support d
  have hS : S.Finite := c.finite_support.prod d.finite_support
  let s : Set (Set X.left) := (fun e ↦ ((U e ⊓ W e : X.left.Opens) : Set X.left)) '' S
  have hs : s.Finite := hS.image _
  have hso : ∀ u ∈ s, IsOpen u := by
    rintro _ ⟨e, -, rfl⟩
    exact (U e ⊓ W e).isOpen
  have hdense : Dense (⋂₀ s) := hs.dense_sInter hso (by
    rintro _ ⟨e, -, rfl⟩
    show Dense ((U e ⊓ W e : X.left.Opens) : Set X.left)
    rw [Opens.coe_inf]
    exact (hU e).inter_of_isOpen_left (hW e) (U e).isOpen)
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hdense.nonempty
    (hs.isOpen_sInter hso).isLocallyClosed
  let t₀ := (pointEquivClosedPoint X.hom).symm ⟨z, hzc⟩
  let t : ComplexPoint X := Over.homMk t₀.1 t₀.2
  have htz : t.underlying = z := pointOfClosedPoint_apply X.hom z hzc _
  have hmem : ∀ x y, c x ≠ 0 → d y ≠ 0 → t.underlying ∈ U (x, y) ⊓ W (x, y) := by
    intro x y hx hy
    rw [htz]
    exact Set.mem_sInter.mp hz _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have ht : ∀ x y, c x ≠ 0 → d y ≠ 0 → t ∈ hc9k_transverseLocus X x y :=
    fun x y hx hy ↦ hUt (x, y) t (hmem x y hx hy).1
  have hreg : ∀ x y, c x ≠ 0 → d y ≠ 0 →
      ∀ w : (ccm3_primeIdeal X.left x ⊔
        ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme,
        closure ({w} : Set (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme) ∈
            irreducibleComponents (ccm3_primeIdeal X.left x ⊔
              ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme →
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) ∧
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X
              (hc9k_translatePoint X t y) 0 : Set X.left) := by
    intro x y hx hy w hw
    have hcod := (ht x y hx hy).1 w hw
    obtain ⟨h₁, h₂⟩ := hWt (x, y) t (hmem x y hx hy).2
    exact ⟨fun hsx ↦ (h₁ w hsx).ne' hcod, fun hsz ↦ (h₂ w hsz).ne' hcod⟩
  exact ⟨t, ht, hreg⟩

theorem a3cc_transverse_prime_eq (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x y : X.left) (t : ComplexPoint X) (ht : t ∈ hc9k_transverseLocus X x y)
    (hregular : ∀ w : (ccm3_primeIdeal X.left x ⊔
        ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme,
        closure ({w} : Set (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme) ∈
            irreducibleComponents (ccm3_primeIdeal X.left x ⊔
              ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme →
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) ∧
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X
              (hc9k_translatePoint X t y) 0 : Set X.left)) :
    a3i_intersectPrime X.left x (hc9k_translatePoint X t y) =
      hc9k_primeIntersectionCycle X x (hc9k_translatePoint X t y) := by
  have hp : a3i_MeetProperly X.left x (hc9k_translatePoint X t y) := by
    intro w hw
    simpa only [hc9k_translate_coheight] using ht.1 w hw
  apply a3i_intersectPrime_eq_intersectionCycle_aux X x (hc9k_translatePoint X t y) hp
  intro w hw
  exact a3i_isCMQuotient_of_intersectionLength_eq_one_aux X x
    (hc9k_translatePoint X t y) hp w hw
    (hc9k_transverse_generic_length_one X x y t ht w hw
      (hregular w hw).1 (hregular w hw).2)

open Classical in
theorem a3cc_intersectPrime_generic_left (X : Scheme.{u}) [IsIntegral X]
    (y : X) :
    a3i_intersectPrime X (genericPoint X) y =
      Function.locallyFinsuppWithin.single y (1 : ℚ) := by
  classical
  rw [a3c_intersectPrime_genericPoint, a3i_serreMult_symm_aux,
    a3c_serreMult_self_genericPoint]
  rfl

theorem a3cc_prime_specialization_zero_left
    (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (q : ℕ) (x y : X.left) (hx : Order.coheight x = 0)
    (hy : Order.coheight y = q) (t : ComplexPoint X) :
    ccm3_cycleClass X q (a3i_intersectPrime X.left x (hc9k_translatePoint X t y)) =
      ccm3_cycleClass X q (a3i_intersectPrime X.left x y) := by
  classical
  rw [eq_genericPoint_of_coheight_zero x hx,
    a3cc_intersectPrime_generic_left, a3cc_intersectPrime_generic_left,
    ← hc9k_translate_flatPullbackPrime X t y, hc9k_translate_cycleClass X t q y hy,
    a3cc_cycleClass_single X q y hy, one_smul]

theorem a3cc_intersectPrime_translate_zero_right
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    (x y : X.left) (hy : Order.coheight y = 0) (t : ComplexPoint X) :
    a3i_intersectPrime X.left x (hc9k_translatePoint X t y) =
      a3i_intersectPrime X.left x y := by
  have hty : hc9k_translatePoint X t y = y :=
    (eq_genericPoint_of_coheight_zero _ ((hc9k_translate_coheight X t y).trans hy)).trans
      (eq_genericPoint_of_coheight_zero y hy).symm
  rw [hty]

set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
theorem a3cc_supportedSerreClass_eq_length (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (hxy : a3i_MeetProperly X.left x y)
    (hcm : ∀ w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme,
      closure ({w} : Set (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme →
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w) x) ∧
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w) y)) :
    a3cc_supportedSerreClass X p q x y hx hy hxy =
      hc9k_supportedIntersectionClass X p q x y
        (fun w hw => by simpa only [hx, hy, Nat.cast_add] using hxy w hw)
        (fun w _ => a3cc_intersection_support_le X x y w) := by
  classical
  have hcodim : ∀ w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme,
      closure ({w} : Set (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme →
      Order.coheight ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w) = ((p + q : ℕ) : ℕ∞) :=
    fun w hw => by simpa only [hx, hy, Nat.cast_add] using hxy w hw
  change a3cc_supportedIntersectionSum X (p + q) x y hcodim _ =
    hc9k_supportedIntersectionClass X p q x y hcodim _
  unfold a3cc_supportedIntersectionSum hc9k_supportedIntersectionClass
  apply finsum_congr
  intro w
  split_ifs with hw
  · have hcoeff : (a3i_serreMult X.left
        ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w) x y : ℚ) =
        ((ccm11_intersectionLength X.left (ccm3_primeIdeal X.left x)
          (ccm3_primeIdeal X.left y) w).toNat : ℚ) := by
      exact_mod_cast a3i_serreMult_eq_intersectionLength_aux X x y hxy w hw
        (hcm w hw).1 (hcm w hw).2
    exact congrArg (fun z : ℚ => z •
      supportEnlarge X (a3cc_intersection_support_le X x y w) (2 * (p + q))
        (cycleComponentSupportedInjectiveClass X
          ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w)
          (hcodim w hw))) hcoeff
  · rfl

set_option maxRecDepth 4000 in
theorem a3cc_supportedSerre_transverse (X : Over (Spec ↧ℂ))
    [GrpObj X] [IsCommMonObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (h : 2 * p + 2 * q = 2 * (p + q))
    (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (t : ComplexPoint X) (ht : t ∈ hc9k_transverseLocus X x y)
    (hregular : ∀ w : (ccm3_primeIdeal X.left x ⊔
        ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme,
        closure ({w} : Set (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme) ∈
            irreducibleComponents (ccm3_primeIdeal X.left x ⊔
              ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme →
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left) ∧
        (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
            (cycleComponentSingularAmbientClosedFiltration X
              (hc9k_translatePoint X t y) 0 : Set X.left)) :
    ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X (hc9k_translatePoint X t y)) (2 * p) (2 * q)
        (cycleComponentSupportedInjectiveClass X x hx)
        (cycleComponentSupportedInjectiveClass X (hc9k_translatePoint X t y)
          ((hc9k_translate_coheight X t y).trans hy)) =
      h.symm ▸ a3cc_supportedSerreClass X p q x (hc9k_translatePoint X t y) hx
        ((hc9k_translate_coheight X t y).trans hy)
        (by intro w hw; simpa only [hc9k_translate_coheight] using ht.1 w hw) := by
  have hp : a3i_MeetProperly X.left x (hc9k_translatePoint X t y) := by
    intro w hw
    simpa only [hc9k_translate_coheight] using ht.1 w hw
  rw [a3cc_supportedSerreClass_eq_length X p q x (hc9k_translatePoint X t y) hx
    ((hc9k_translate_coheight X t y).trans hy) hp (fun w hw =>
      a3i_isCMQuotient_of_intersectionLength_eq_one_aux X x (hc9k_translatePoint X t y)
        hp w hw (hc9k_transverse_generic_length_one X x y t ht w hw
          (hregular w hw).1 (hregular w hw).2))]
  exact hc9k_supported_intersection_product X p q h x y hx hy t ht hregular _ _

theorem a3cc_weighted_class_congr
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (c d : AlgebraicCycle X.left ℚ)
    (F G : X.left → X.left → AlgebraicCycle X.left ℚ)
    (hFG : ∀ x y, c x ≠ 0 → d y ≠ 0 →
      ccm3_cycleClass X n (F x y) = ccm3_cycleClass X n (G x y)) :
    ccm3_cycleClass X n
        (∑ᶠ x, ∑ᶠ y, (F x y).mapRange (c x * d y * ·) (mul_zero _)) =
      ccm3_cycleClass X n
        (∑ᶠ x, ∑ᶠ y, (G x y).mapRange (c x * d y * ·) (mul_zero _)) := by
  classical
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let L : AlgebraicCycle X.left ℚ →+ HQ X (2 * n) :=
    { toFun := ccm3_cycleClass X n
      map_zero' := by
        unfold ccm3_cycleClass
        apply finsum_eq_zero_of_forall_eq_zero
        intro z
        exact zero_smul ℚ _
      map_add' := fun a b => (ccm6_cycleClass_linear X n 0 a b).1 }
  let M (K : X.left → X.left → AlgebraicCycle X.left ℚ) (x y : X.left) :=
    (K x y).mapRange (c x * d y * ·) (mul_zero _)
  have hz (K : X.left → X.left → AlgebraicCycle X.left ℚ) (x y : X.left)
      (h : c x = 0 ∨ d y = 0) : M K x y = 0 := by
    ext z
    rcases h with h | h <;>
      simp only [M, Function.locallyFinsuppWithin.mapRange_apply, h,
        zero_mul, mul_zero, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  have hi (K : X.left → X.left → AlgebraicCycle X.left ℚ) (x : X.left) :
      (Function.support (M K x)).Finite := by
    apply d.finite_support.subset
    intro y hy hdy
    exact hy (hz K x y (Or.inr hdy))
  have ho (K : X.left → X.left → AlgebraicCycle X.left ℚ) :
      (Function.support (fun x => ∑ᶠ y, M K x y)).Finite := by
    apply c.finite_support.subset
    intro x hx hcx
    exact hx (finsum_eq_zero_of_forall_eq_zero (fun y => hz K x y (Or.inl hcx)))
  change L (∑ᶠ x, ∑ᶠ y, M F x y) = L (∑ᶠ x, ∑ᶠ y, M G x y)
  rw [L.map_finsum (ho F), L.map_finsum (ho G)]
  apply finsum_congr
  intro x
  rw [L.map_finsum (hi F x), L.map_finsum (hi G x)]
  apply finsum_congr
  intro y
  by_cases hcx : c x = 0
  · rw [hz F x y (Or.inl hcx), hz G x y (Or.inl hcx)]
  by_cases hdy : d y = 0
  · rw [hz F x y (Or.inr hdy), hz G x y (Or.inr hdy)]
  change ccm3_cycleClass X n ((F x y).mapRange _ _) =
    ccm3_cycleClass X n ((G x y).mapRange _ _)
  rw [(ccm6_cycleClass_linear X n (c x * d y) (F x y) 0).2,
    (ccm6_cycleClass_linear X n (c x * d y) (G x y) 0).2, hFG x y hcx hdy]

end HodgeLean.Adapters
