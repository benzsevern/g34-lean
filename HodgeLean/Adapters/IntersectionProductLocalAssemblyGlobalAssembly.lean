module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyAffineStalks

@[expose] public section

/-! # Local intersection assembly: GlobalAssembly

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

/-- IntersectionProductLoc2 P2: the residue-degree weighted coefficient formula
for a prime cycle and the inverse image of a prime cycle. -/
theorem a3i_proper_pushforward_mult {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w) :
    (∑ᶠ t : f.left ⁻¹' {z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t) *
        (a1p_degree f.left t : ℚ)) =
      (a1p_degree f.left u : ℚ) * a3i_intersectPrime Y.left (f.left u) v z := by
  classical
  by_cases hd : a1p_degree f.left u = 0
  · exact a3sv_proper_pushforward_mult_of_degree_zero f u v z hp hd
  by_cases hz : z ∈ a3y_comps (f.left u) v
  · have hd' := Nat.pos_of_ne_zero hd
    have hpY := a3sv_image_meetProperly f u v hp hd'
    obtain ⟨huz, hvz, _⟩ := a3y_comps_spec (f.left u) v hz
    have hcz := a3y_coheight_comps (f.left u) v hpY hz
    let U := cycleComponent X.left u
    let ι := cycleComponentι X.left u
    let g := ι ≫ f.left
    have hgen : g (genericPoint U) = f.left u := by
      simp only [g, Scheme.Hom.comp_apply, ι, U, a3m_cycleComponentι_genericPoint]
    have hfin : (g ⁻¹' {z}).Finite := by
      apply Set.Finite.of_finite_image (f := ι) _ ι.isClosedEmbedding.injective.injOn
      apply (a3sv_finite_source_prime_fiber f u v z hp hd' hz).subset
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, hq⟩
      have h := (genericPoint_specializes q).map ι.continuous
      simpa only [ι, U, a3m_cycleComponentι_genericPoint] using h
    have hcod (t : {t : U // g t = z}) :
        Order.coheight (ι t.val) = Order.coheight u + Order.coheight v := by
      apply a3sv_source_prime_fiber_coheight f u v z hp hd' hz (ι t.val) ?_ t.property
      have h := (genericPoint_specializes t.val).map ι.continuous
      simpa only [ι, U, a3m_cycleComponentι_genericPoint] using h
    obtain ⟨nx, hnx⟩ := ENat.ne_top_iff_exists.mp
      (show Order.coheight u + Order.coheight v ≠ ⊤ from
        fun h => (ENat.add_eq_top.mp h).elim
          (a3c_coheight_ne_top X.left u) (a3c_coheight_ne_top Y.left v))
    obtain ⟨ny, hny⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left z)
    let m := nx + ny
    have hmY : ringKrullDim (Y.left.presheaf.stalk z) ≤ m := by
      rw [ringKrullDim_stalk_eq_coheight, ← hny]
      exact_mod_cast Nat.le_add_left ny nx
    have hmX (t : {t : U // g t = z}) :
        ringKrullDim (X.left.presheaf.stalk (ι t.val)) ≤ m := by
      rw [ringKrullDim_stalk_eq_coheight, hcod t, ← hnx]
      exact_mod_cast Nat.le_add_right nx ny
    have ht := a3sv_proper_integral_tor_fiber Y g z v hfin
      (by rw [hgen]; exact huz) (by rw [hgen]; exact hpY) hvz
      (by rw [hgen]; exact hcz) m hmY
    have hgdeg : a1p_degree g (genericPoint U) = a1p_degree f.left u := by
      simp only [g, a1p_degree_comp_aux, a3m_degree_closedImmersion,
        ι, U, a3m_cycleComponentι_genericPoint, one_mul, mul_one]
    rw [hgen, hgdeg] at ht
    haveI : Finite {t : U // g t = z} := hfin.to_subtype
    letI : Fintype {t : U // g t = z} := Fintype.ofFinite _
    have htQ := congrArg (fun n : ℤ => (n : ℚ)) ht
    simp only [finsum_eq_sum_of_fintype, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at htQ
    rw [a3sv_pullback_fiber_reindex,
      a3z_intersectPrime_apply_of_proper Y.left (f.left u) v z hpY huz hvz hcz]
    change (∑ᶠ t : {t : U // g t = z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w *
        a3i_intersectPrime X.left u w (ι t.val)) * (a1p_degree f.left (ι t.val) : ℚ)) = _
    rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ t : {t : U // g t = z},
          (a3s_chi m ((ModuleCat.restrictScalars (g.stalkMap t.val).hom).obj
            (ModuleCat.of (U.presheaf.stalk t.val) (U.presheaf.stalk t.val)))
            (ModuleCat.of (Y.left.presheaf.stalk (g t.val))
              (Y.left.presheaf.stalk (g t.val) ⧸ a3i_stalkIdeal Y.left (g t.val) v)) : ℚ) := by
        apply Finset.sum_congr rfl
        intro t _
        exact a3sv_pullback_weighted_point f u t.val v hp
          (by change v ⤳ g t.val; rw [t.property]; exact hvz) (hcod t) m (hmX t)
      _ = _ := htQ
  · exact a3sv_proper_pushforward_mult_of_not_component f u v z hp hz

theorem a3i_intersect_symm_aux (X : Scheme.{u}) [IsNoetherian X] (c d : AlgebraicCycle X ℚ) :
    a3i_intersect X c d = a3i_intersect X d c := by
  classical
  let s := (a3c_support_finite c).toFinset
  let t := (a3c_support_finite d).toFinset
  have hs : ∀ u ∉ s, c u = 0 := fun u hu => by simpa [s] using hu
  have ht : ∀ v ∉ t, d v = 0 := fun v hv => by simpa [t] using hv
  rw [a3c_intersect_eq_sum X c d s t hs ht, a3c_intersect_eq_sum X d c t s ht hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [a3i_intersectPrime_symm_aux X u v]
  ext x
  simp only [Function.locallyFinsuppWithin.mapRange_apply]
  ring

theorem a3i_intersect_add_left_aux (X : Scheme.{u}) [IsNoetherian X]
    (c c' d : AlgebraicCycle X ℚ) :
    a3i_intersect X (c + c') d = a3i_intersect X c d + a3i_intersect X c' d := by
  classical
  let s := ((a3c_support_finite c).union (a3c_support_finite c')).toFinset
  let t := (a3c_support_finite d).toFinset
  have hs : ∀ u ∉ s, c u = 0 := fun u hu => by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support, not_or,
      not_not] at hu
    exact hu.1
  have hs' : ∀ u ∉ s, c' u = 0 := fun u hu => by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support, not_or,
      not_not] at hu
    exact hu.2
  have hs'' : ∀ u ∉ s, (c + c') u = 0 := fun u hu => by
    rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hs u hu, hs' u hu, add_zero]
  have ht : ∀ v ∉ t, d v = 0 := fun v hv => by simpa [t] using hv
  rw [a3c_intersect_eq_sum X _ d s t hs'' ht, a3c_intersect_eq_sum X c d s t hs ht,
    a3c_intersect_eq_sum X c' d s t hs' ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ext x
  simp only [Function.locallyFinsuppWithin.mapRange_apply, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply]
  ring

/-- IntersectionProductLoc2: scalar multiplication in the first cycle argument. -/
theorem a3i_intersect_smul_left (X : Scheme.{u}) [IsNoetherian X]
    (q : ℚ) (a b : AlgebraicCycle X ℚ) :
    a3i_intersect X (a3m_smul q a) b = a3m_smul q (a3i_intersect X a b) := by
  classical
  let s := (a3c_support_finite a).toFinset
  let t := (a3c_support_finite b).toFinset
  have hs : ∀ x ∉ s, a x = 0 := fun x hx => by simpa [s] using hx
  have ht : ∀ x ∉ t, b x = 0 := fun x hx => by simpa [t] using hx
  rw [a3c_intersect_eq_sum X _ b s t (fun x hx => by simp [hs x hx]) ht,
    a3c_intersect_eq_sum X a b s t hs ht, a3m_smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [a3m_smul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ext z
  simp only [a3m_smul_apply, Function.locallyFinsuppWithin.mapRange_apply]
  ring

/-- IntersectionProductLoc2: scalar multiplication in the second cycle argument. -/
theorem a3i_intersect_smul_right (X : Scheme.{u}) [IsNoetherian X]
    (q : ℚ) (a b : AlgebraicCycle X ℚ) :
    a3i_intersect X a (a3m_smul q b) = a3m_smul q (a3i_intersect X a b) := by
  rw [a3i_intersect_symm_aux X a, a3i_intersect_smul_left, a3i_intersect_symm_aux X b]

/-- IntersectionProductLoc2: the first intersection argument as an additive map. -/
def a3i_intersectAddLeft (X : Scheme.{u}) [IsNoetherian X] (b : AlgebraicCycle X ℚ) :
    AlgebraicCycle X ℚ →+ AlgebraicCycle X ℚ :=
  AddMonoidHom.mk' (fun a => a3i_intersect X a b) (fun a a' => a3i_intersect_add_left_aux X a a' b)

/-- IntersectionProductLoc2: the second intersection argument as an additive map. -/
def a3i_intersectAddRight (X : Scheme.{u}) [IsNoetherian X] (a : AlgebraicCycle X ℚ) :
    AlgebraicCycle X ℚ →+ AlgebraicCycle X ℚ :=
  AddMonoidHom.mk' (fun b => a3i_intersect X a b) (fun b b' => by
    rw [a3i_intersect_symm_aux X a, a3i_intersect_add_left_aux,
      a3i_intersect_symm_aux X b, a3i_intersect_symm_aux X b'])

/-- IntersectionProductLoc2: finite additivity in the first cycle argument. -/
theorem a3i_intersect_sum_left (X : Scheme.{u}) [IsNoetherian X] {ι : Type*}
    (s : Finset ι) (a : ι → AlgebraicCycle X ℚ) (b : AlgebraicCycle X ℚ) :
    a3i_intersect X (∑ i ∈ s, a i) b = ∑ i ∈ s, a3i_intersect X (a i) b :=
  map_sum (a3i_intersectAddLeft X b) a s

/-- IntersectionProductLoc2: finite additivity in the second cycle argument. -/
theorem a3i_intersect_sum_right (X : Scheme.{u}) [IsNoetherian X] {ι : Type*}
    (s : Finset ι) (a : AlgebraicCycle X ℚ) (b : ι → AlgebraicCycle X ℚ) :
    a3i_intersect X a (∑ i ∈ s, b i) = ∑ i ∈ s, a3i_intersect X a (b i) :=
  map_sum (a3i_intersectAddRight X a) b s

/-- IntersectionProductLoc2: the product of basis cycles is the prime intersection. -/
theorem a3i_intersect_single_single (X : Scheme.{u}) [DecidableEq X] (u v : X) :
    a3i_intersect X (Function.locallyFinsuppWithin.single u (1 : ℚ))
      (Function.locallyFinsuppWithin.single v (1 : ℚ)) = a3i_intersectPrime X u v := by
  classical
  rw [a3c_intersect_eq_sum X _ _ {u} {v}
    (fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx])
    (fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx])]
  ext z
  simp

/-- IntersectionProductLoc2: coefficients of a product with a basis cycle. -/
theorem a3i_intersect_single_right_apply (X : Scheme.{u}) [IsNoetherian X] [DecidableEq X]
    (a : AlgebraicCycle X ℚ) (w z : X) :
    a3i_intersect X a (Function.locallyFinsuppWithin.single w (1 : ℚ)) z =
      ∑ᶠ t : X, a t * a3i_intersectPrime X t w z := by
  classical
  let s := (a3c_support_finite a).toFinset
  have hs : ∀ x ∉ s, a x = 0 := fun x hx => by simpa [s] using hx
  rw [a3c_intersect_eq_sum X _ _ s {w} hs
    (fun x hx => by simp only [Finset.mem_singleton] at hx; simp [hx]), a3m_sum_apply,
    finsum_eq_sum_of_support_subset (s := s)]
  · apply Finset.sum_congr rfl
    intro t ht
    simp
  · intro t ht
    by_contra h
    exact ht (by simp [hs t h])

/-- IntersectionProductLoc2 S6a: finite-sum assembly of local associativity.
Only the coefficients of supported prime triples enter the bilinear expansion. -/
theorem a3i_assoc_cycle_of_coeff (X : Scheme) [IsNoetherian X]
    (a b c : AlgebraicCycle X ℚ)
    (h : ∀ u v w, a u ≠ 0 → b v ≠ 0 → c w ≠ 0 → ∀ z,
      (∑ᶠ t : X, a3i_intersectPrime X u v t * a3i_intersectPrime X t w z) =
        ∑ᶠ t : X, a3i_intersectPrime X v w t * a3i_intersectPrime X u t z) :
    a3i_intersect X (a3i_intersect X a b) c =
      a3i_intersect X a (a3i_intersect X b c) := by
  classical
  let s := (a3c_support_finite a).toFinset
  let t := (a3c_support_finite b).toFinset
  let r := (a3c_support_finite c).toFinset
  have ha := a3m_eq_sum_single a s (fun x hx => by simpa [s] using hx)
  have hb := a3m_eq_sum_single b t (fun x hx => by simpa [t] using hx)
  have hc := a3m_eq_sum_single c r (fun x hx => by simpa [r] using hx)
  have hbase (u v w : X) (hu : u ∈ s) (hv : v ∈ t) (hw : w ∈ r) :
      a3i_intersect X
        (a3i_intersect X (Function.locallyFinsuppWithin.single u (1 : ℚ))
          (Function.locallyFinsuppWithin.single v (1 : ℚ)))
        (Function.locallyFinsuppWithin.single w (1 : ℚ)) =
      a3i_intersect X (Function.locallyFinsuppWithin.single u (1 : ℚ))
        (a3i_intersect X (Function.locallyFinsuppWithin.single v (1 : ℚ))
          (Function.locallyFinsuppWithin.single w (1 : ℚ))) := by
    rw [a3i_intersect_single_single, a3i_intersect_single_single]
    ext z
    rw [a3i_intersect_single_right_apply,
      a3i_intersect_symm_aux X (Function.locallyFinsuppWithin.single u 1),
      a3i_intersect_single_right_apply]
    have he := h u v w (by simpa [s] using hu) (by simpa [t] using hv)
      (by simpa [r] using hw) z
    rw [he]
    apply finsum_congr
    intro x
    rw [a3i_intersectPrime_symm_aux X x u]
  conv_lhs => rw [ha, hb, hc]
  conv_rhs => rw [ha, hb, hc]
  simp only [a3i_intersect_sum_left, a3i_intersect_sum_right,
    a3i_intersect_smul_left, a3i_intersect_smul_right, a3m_smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  rw [hbase w v u hw hv hu]

/-- IntersectionProductLoc2 S6b: a nonzero coefficient of a product sits at a component of the
intersection of two supporting primes. -/
theorem a3i_intersect_support_comps (X : Scheme) [IsNoetherian X]
    (c d : AlgebraicCycle X ℚ) (x : X)
    (hx : a3i_intersect X c d x ≠ 0) : ∃ u v, c u ≠ 0 ∧ d v ≠ 0 ∧ x ∈ a3y_comps u v := by
  classical
  obtain ⟨u, hu⟩ := a3c_exists_of_finsum_apply_ne_zero _ x hx
  obtain ⟨v, hv⟩ := a3c_exists_of_finsum_apply_ne_zero _ x hu
  rw [Function.locallyFinsuppWithin.mapRange_apply] at hv
  exact ⟨u, v, fun h => hv (by rw [h, zero_mul, zero_mul]),
    fun h => hv (by rw [h, mul_zero, zero_mul]),
    a3z_intersectPrime_ne_zero X u v x fun h => hv (by rw [h, mul_zero])⟩

/-- Properness of a triple intersection is independent of parenthesization.
IntersectionProductSE. -/
theorem a3i_components_meet_reassoc (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] (u v w : X.left)
    (huv : a3i_MeetProperly X.left u v) (hvw : a3i_MeetProperly X.left v w)
    (h : ∀ r ∈ a3y_comps v w, a3i_MeetProperly X.left u r)
    (t : X.left) (ht : t ∈ a3y_comps u v) : a3i_MeetProperly X.left t w := by
  intro z hz
  let q := (ccm3_primeIdeal X.left t ⊔ ccm3_primeIdeal X.left w).subschemeι z
  have hq : q ∈ a3y_comps t w := ⟨z, hz, rfl⟩
  obtain ⟨htq, hwq, _⟩ := a3y_comps_spec t w hq
  obtain ⟨hut, hvt, _⟩ := a3y_comps_spec u v ht
  obtain ⟨r, hr, hrq⟩ := a3y_exists_comp v w (hvt.trans htq) hwq
  obtain ⟨s, hs, hsq⟩ := a3y_exists_comp u r (hut.trans htq) hrq
  apply le_antisymm (a3m_coheight_component_le_of_smooth X t w z hz)
  have hle : Order.coheight s ≤ Order.coheight q :=
    Order.coheight_anti (Scheme.le_iff_specializes.mpr hsq)
  rw [a3y_coheight_comps u r (h r hr) hs,
    a3y_coheight_comps v w hvw hr] at hle
  rw [a3y_coheight_comps u v huv ht, add_assoc]
  exact hle

/-- A nonzero intersection coefficient comes from a supported prime pair and a
geometric intersection component. IntersectionProductSE. -/
theorem a3i_intersect_support_component (X : Scheme.{u}) [IsNoetherian X]
    (a b : AlgebraicCycle X ℚ) (z : X) (hz : a3i_intersect X a b z ≠ 0) :
    ∃ u v, a u ≠ 0 ∧ b v ≠ 0 ∧ z ∈ a3y_comps u v := by
  classical
  obtain ⟨u, hu⟩ := a3c_exists_of_finsum_apply_ne_zero _ z hz
  obtain ⟨v, hv⟩ := a3c_exists_of_finsum_apply_ne_zero _ z hu
  change a u * b v * a3i_intersectPrime X u v z ≠ 0 at hv
  have hp := (mul_ne_zero_iff.mp hv)
  refine ⟨u, v, (mul_ne_zero_iff.mp hp.1).1, (mul_ne_zero_iff.mp hp.1).2, ?_⟩
  have hi := hp.2
  rw [a3y_intersectPrime_apply] at hi
  split_ifs at hi with h
  · exact h
  · exact (hi rfl).elim

/-- Simultaneous moving against a finite set of points. IntersectionProductSE. -/
theorem a3i_move_against_finset (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (a : AlgebraicCycle X.left ℚ)
    (s : Finset X.left) :
    ∃ a', a' - a ∈ a3i_ratAll X.left ∧
      ∀ u v, a' u ≠ 0 → v ∈ s → a3i_MeetProperly X.left u v := by
  classical
  let d : AlgebraicCycle X.left ℚ :=
    ∑ v ∈ s, Function.locallyFinsuppWithin.single v 1
  obtain ⟨a', hr, hp⟩ := IntersectionProductRing.moving_total X a d
  refine ⟨a', hr, fun u v hu hv => hp u v hu ?_⟩
  simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single v (fun w _ hw => by
    simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hw])
    (fun h => (h hv).elim)]
  simp

/-- IntersectionProductLoc2 S6b: simultaneous moving in position for both iterated
products, with properness against each geometric component before taking coefficients. -/
theorem a3i_moving_assoc (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b c : AlgebraicCycle X.left ℚ) :
    ∃ a' b' c' : AlgebraicCycle X.left ℚ,
      a' - a ∈ a3i_ratAll X.left ∧ b' - b ∈ a3i_ratAll X.left ∧
      c' - c ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left a' b' ∧
      a3i_CyclesMeetProperly X.left b' c' ∧
      a3i_CyclesMeetProperly X.left a' c' ∧
      a3i_CyclesMeetProperly X.left (a3i_intersect X.left a' b') c' ∧
      a3i_CyclesMeetProperly X.left a' (a3i_intersect X.left b' c') ∧
      ∀ u v w, a' u ≠ 0 → b' v ≠ 0 → c' w ≠ 0 →
        ∀ t : (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme,
          closure ({t} : Set (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme) ∈
            irreducibleComponents (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme →
          a3i_MeetProperly X.left u
            ((ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subschemeι t) := by
  classical
  obtain ⟨c', hc, hcb⟩ := IntersectionProductRing.moving_total X c b
  have hbc := IntersectionProductRing.cyclesMeetProperly_symm X.left c' b hcb
  let S : Finset X.left :=
    ((a3c_support_finite b).union (a3c_support_finite c')).toFinset ∪
      ((a3c_support_finite b).toFinset ×ˢ (a3c_support_finite c').toFinset).biUnion
        (fun p => (a3y_comps_finite p.1 p.2).toFinset)
  let d : AlgebraicCycle X.left ℚ := ∑ x ∈ S, Function.locallyFinsuppWithin.single x 1
  obtain ⟨a', ha, had⟩ := IntersectionProductRing.moving_total X a d
  have hd : ∀ x ∈ S, d x ≠ 0 := by
    intro x hx
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzx]) (fun h => (h hx).elim)]
    simp
  have hS : ∀ u x, a' u ≠ 0 → x ∈ S → a3i_MeetProperly X.left u x :=
    fun u x hu hx => had u x hu (hd x hx)
  have hab : a3i_CyclesMeetProperly X.left a' b := fun u v hu hv =>
    hS u v hu (Finset.mem_union_left _ (by simpa using Or.inl hv))
  have hac : a3i_CyclesMeetProperly X.left a' c' := fun u w hu hw =>
    hS u w hu (Finset.mem_union_left _ (by simpa using Or.inr hw))
  have hcomp : ∀ u v w, a' u ≠ 0 → b v ≠ 0 → c' w ≠ 0 →
      ∀ t ∈ a3y_comps v w, a3i_MeetProperly X.left u t := by
    intro u v w hu hv hw t ht
    refine hS u t hu (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(v, w), ?_, ?_⟩))
    · simpa using ⟨hv, hw⟩
    · simpa using ht
  refine ⟨a', b, c', ha, by rw [sub_self]; exact zero_mem _, hc, hab, hbc, hac, ?_, ?_, ?_⟩
  · intro s w hs hw
    obtain ⟨u, v, hu, hv, hsc⟩ := a3i_intersect_support_comps _ a' b s hs
    exact a3sv_meetProperly_components_left X u v w (hab u v hu hv) (hbc v w hv hw)
      (hcomp u v w hu hv hw) s hsc
  · intro u t hu ht
    obtain ⟨v, w, hv, hw, htc⟩ := a3i_intersect_support_comps _ b c' t ht
    exact hcomp u v w hu hv hw t htc
  · intro u v w hu hv hw t ht
    exact hcomp u v w hu hv hw _ ⟨t, ht, rfl⟩

/-- IntersectionProductLoc2 P3: under a flat map, a component of the inverse image of
`closure {v}` lies over `v`, since flat maps are generalizing. -/
theorem a3i_flatPullbackPrime_image {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (f : X ⟶ Y) [Flat f.left] (v : Y.left) (w : X.left)
    (hw : ccm3_flatPullbackPrime f.left v w ≠ 0) : f.left w = v := by
  obtain ⟨y, rfl, hc⟩ := (ccm3_flatPullbackPrime_support_aux f v w).mp hw
  let I := ccm3_inverseIdeal f.left v
  have hy : I.subschemeι y ∈ I.support := by
    change I.subschemeι y ∈ (I.support : Set X.left)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  have hs := Scheme.IdealSheafData.support_comap (ccm3_primeIdeal Y.left v) f.left
  change I.support = _ at hs
  have hvy : v ⤳ f.left (I.subschemeι y) := specializes_iff_mem_closure.mpr (hs.le hy)
  obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap f.left hvy
  have hxI : x ∈ I.support := by
    rw [hs]
    change f.left x ∈ closure ({v} : Set Y.left)
    rw [hfx]
    exact subset_closure (Set.mem_singleton v)
  obtain ⟨x', hx'⟩ := Set.mem_range.mp (I.range_subschemeι.symm.subset hxI)
  have hxy : x' ⤳ y := by
    apply I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    simpa only [hx'] using hx
  have hsub : closure ({y} : Set I.subscheme) ⊆ closure ({x'} : Set I.subscheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr
      (specializes_iff_mem_closure.mp hxy)) isClosed_closure
  have hrev := hc.2 isIrreducible_singleton.closure hsub
  have hyx : y ⤳ x' := specializes_iff_mem_closure.mpr
    (hrev (subset_closure (Set.mem_singleton x')))
  have heq : x' = y := (hxy.antisymm hyx).eq
  rw [← heq, hx', hfx]
/-- IntersectionProductLoc2 P3: pushforward of a finite sum of cycles. -/
theorem a3i_pushforward_sum {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] {ι : Type*}
    (t : Finset ι) (F : ι → AlgebraicCycle X ℚ) :
    a1p_pushforward f (∑ i ∈ t, F i) = ∑ i ∈ t, a1p_pushforward f (F i) :=
  map_sum (AddMonoidHom.mk' (a1p_pushforward f) (a1p_pushforward_add f)) F t
/-- IntersectionProductLoc2 P3: pushforward of a rational multiple of a cycle. -/
theorem a3i_pushforward_smul {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] (q : ℚ)
    (c : AlgebraicCycle X ℚ) :
    a1p_pushforward f (a3m_smul q c) = a3m_smul q (a1p_pushforward f c) :=
  a1p_pushforward_mul f q c
/-- IntersectionProductLoc2 P3: a prime cycle with coefficient `r` is `r` times the basis cycle. -/
theorem a3i_single_eq_smul {X : Scheme} [DecidableEq X] (x : X) (r : ℚ) :
    Function.locallyFinsuppWithin.single x r =
      a3m_smul r (Function.locallyFinsuppWithin.single x (1 : ℚ)) := by
  ext y
  simp only [a3m_smul_apply, Function.locallyFinsuppWithin.single_apply]
  split_ifs <;> simp

theorem a3i_flatPullback_single {X Y : Scheme} [DecidableEq Y] (f : X ⟶ Y) (v : Y) :
    ccm3_flatPullback f (Function.locallyFinsuppWithin.single v (1 : ℚ)) =
      ccm3_flatPullbackPrime f v := by
  classical
  unfold ccm3_flatPullback
  rw [finsum_eq_single _ v]
  · ext w
    simp [Function.locallyFinsuppWithin.single_apply]
  · intro v' hv'
    ext w
    simp [Function.locallyFinsuppWithin.single_apply, hv']

theorem a3i_projection_single {X Y : Over (Spec ↧ℂ)} [DecidableEq X.left]
    [DecidableEq Y.left] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (hprime : ∀ (u : X.left) (v z : Y.left),
      (∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w) →
      (∑ᶠ t : f.left ⁻¹' {z},
        (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t) *
          (a1p_degree f.left t : ℚ)) =
        (a1p_degree f.left u : ℚ) * a3i_intersectPrime Y.left (f.left u) v z)
    (u : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w) :
    a1p_pushforward f.left (a3i_intersect X.left
      (Function.locallyFinsuppWithin.single u (1 : ℚ)) (ccm3_flatPullbackPrime f.left v)) =
      a3i_intersect Y.left
        (a1p_pushforward f.left (Function.locallyFinsuppWithin.single u (1 : ℚ)))
        (Function.locallyFinsuppWithin.single v (1 : ℚ)) := by
  classical
  ext z
  rw [a1p_pushforward_apply,
    a3i_intersect_symm_aux X.left (Function.locallyFinsuppWithin.single u 1),
    a1p_pushforward_single]
  simp_rw [a3i_intersect_single_right_apply]
  have hsum : (∑ᶠ t : X.left, ∑ᶠ _ : t ∈ f.left ⁻¹' {z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w *
        a3i_intersectPrime X.left w u t) * (a1p_degree f.left t : ℚ)) =
      ∑ᶠ t : X.left, ∑ᶠ _ : t ∈ f.left ⁻¹' {z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w *
        a3i_intersectPrime X.left u w t) * (a1p_degree f.left t : ℚ) := by
    apply finsum_congr
    intro t
    apply finsum_congr
    intro _
    congr 1
    apply finsum_congr
    intro w
    rw [a3i_intersectPrime_symm_aux X.left w u]
  rw [hsum, ← finsum_set_coe_eq_finsum_mem, hprime u v z hp]
  rw [finsum_eq_single _ (f.left u)]
  · simp [Function.locallyFinsuppWithin.single_apply]
  · intro t ht
    simp [Function.locallyFinsuppWithin.single_apply, ht]

attribute [local instance] specializationOrder in
/-- The generic point of an inverse-image component maps to the original point.
IntersectionProductSE. -/
lemma a3i_flat_component_maps_to_point {X Y : Scheme} (f : X ⟶ Y) [Flat f]
    (v : Y) (y : (ccm3_inverseIdeal f v).subscheme)
    (hy : closure ({y} : Set (ccm3_inverseIdeal f v).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f v).subscheme) :
    f ((ccm3_inverseIdeal f v).subschemeι y) = v := by
  let I := ccm3_inverseIdeal f v
  have hyzero : Order.coheight y = 0 := by
    rw [Order.coheight_eq_zero]
    intro y' hyy'
    have hsub : closure ({y} : Set I.subscheme) ⊆ closure ({y'} : Set I.subscheme) := by
      change Specializes y' y at hyy'
      exact closure_minimal (Set.singleton_subset_iff.mpr
        (specializes_iff_mem_closure.mp hyy')) isClosed_closure
    have hrev : closure ({y'} : Set I.subscheme) ⊆ closure ({y} : Set I.subscheme) :=
      hy.2 isIrreducible_singleton.closure hsub
    change Specializes y y'
    exact specializes_iff_mem_closure.mpr
      (hrev (subset_closure (Set.mem_singleton y')))
  have hymax : IsMax y := Order.coheight_eq_zero.mp hyzero
  have hwmem : I.subschemeι y ∈ I.support := by
    change I.subschemeι y ∈ (I.support : Set X)
    rw [← I.range_subschemeι]
    exact ⟨y, rfl⟩
  have hfv : f (I.subschemeι y) ∈ closure ({v} : Set Y) := by
    change I.subschemeι y ∈ ((ccm3_primeIdeal Y v).comap f).support at hwmem
    rw [Scheme.IdealSheafData.support_comap] at hwmem
    change f (I.subschemeι y) ∈
      ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({v} : Set Y), isClosed_closure⟩).support : Set Y) at hwmem
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hwmem
  obtain ⟨w', hw', hfw'⟩ := (Flat.generalizingMap f)
    (specializes_iff_mem_closure.mpr hfv)
  have hw'mem : w' ∈ I.support := by
    change w' ∈ ((ccm3_primeIdeal Y v).comap f).support
    rw [Scheme.IdealSheafData.support_comap]
    change f w' ∈
      ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({v} : Set Y), isClosed_closure⟩).support : Set Y)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hfw']
    exact subset_closure (Set.mem_singleton v)
  obtain ⟨y', hy'⟩ := Set.mem_range.mp (I.range_subschemeι.symm.subset hw'mem)
  have hyy' : y ≤ y' := by
    change Specializes y' y
    apply I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    simpa only [hy'] using hw'
  have hle := hymax hyy'
  have heq : y' = y := le_antisymm hle hyy'
  simpa only [I, ← hy', heq] using hfw'

/-- The coefficient of a flat pullback at a source point receives a contribution only
from the image of that point. IntersectionProductSE. -/
theorem a3i_flatPullback_apply {X Y : Over (Spec ↧ℂ)} [IsProjective X.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left]
    (b : AlgebraicCycle Y.left ℚ) (w : X.left) :
    ccm3_flatPullback f.left b w =
      b (f.left w) * ccm3_flatPullbackPrime f.left (f.left w) w := by
  classical
  unfold ccm3_flatPullback
  let F := fun v : Y.left =>
    (ccm3_flatPullbackPrime f.left v).mapRange (b v * ·) (mul_zero _)
  have hF : (Function.support F).Finite := (a3c_support_finite b).subset fun v hv => by
    intro hb
    apply hv
    ext x
    simp [F, hb]
  rw [a3c_finsum_apply F hF, finsum_eq_single _ (f.left w)]
  · simp [F, Function.locallyFinsuppWithin.mapRange_apply]
  · intro v hv
    simp only [F, Function.locallyFinsuppWithin.mapRange_apply]
    by_cases hzero : ccm3_flatPullbackPrime f.left v w = 0
    · simp [hzero]
    · obtain ⟨y, hy, hycomp⟩ := (ccm3_flatPullbackPrime_support f v w).mp hzero
      have hmap := a3i_flat_component_maps_to_point f.left v y hycomp
      exact (hv (hy ▸ hmap.symm)).elim

/-- Finite basis expansion of flat pullback. IntersectionProductSE. -/
theorem a3i_flatPullback_eq_sum {X Y : Over (Spec ↧ℂ)} [IsProjective X.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left]
    (b : AlgebraicCycle Y.left ℚ) (s : Finset Y.left) (hs : ∀ v ∉ s, b v = 0) :
    ccm3_flatPullback f.left b =
      ∑ v ∈ s, a3m_smul (b v) (ccm3_flatPullbackPrime f.left v) := by
  classical
  ext w
  rw [a3i_flatPullback_apply]
  simp only [a3m_sum_apply, a3m_smul_apply]
  by_cases hw : f.left w ∈ s
  · rw [Finset.sum_eq_single (f.left w)]
    · intro v hv hvne
      have hz : ccm3_flatPullbackPrime f.left v w = 0 := by
        by_contra hn
        obtain ⟨y, hy, hycomp⟩ := (ccm3_flatPullbackPrime_support f v w).mp hn
        have hmap := a3i_flat_component_maps_to_point f.left v y hycomp
        exact hvne (hy ▸ hmap.symm)
      simp [hz]
    · exact fun h => (h hw).elim
  · have hsum : (∑ v ∈ s, b v * ccm3_flatPullbackPrime f.left v w) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      by_cases hvw : v = f.left w
      · subst v
        exact (hw hv).elim
      · have hz : ccm3_flatPullbackPrime f.left v w = 0 := by
          by_contra hn
          obtain ⟨y, hy, hycomp⟩ := (ccm3_flatPullbackPrime_support f v w).mp hn
          have hmap := a3i_flat_component_maps_to_point f.left v y hycomp
          exact hvw (hy ▸ hmap.symm)
        simp [hz]
    rw [hs _ hw, hsum, zero_mul]

/-- IntersectionProductLoc2 P3: bilinear extension of the residue-degree formula.
This separates finite-sum bookkeeping from the local length identity. -/
theorem a3i_projection_of_prime_coeff {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (hprime : ∀ (u : X.left) (v z : Y.left),
      (∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w) →
      (∑ᶠ t : f.left ⁻¹' {z},
        (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t) *
          (a1p_degree f.left t : ℚ)) =
        (a1p_degree f.left u : ℚ) * a3i_intersectPrime Y.left (f.left u) v z)
    (a : AlgebraicCycle X.left ℚ) (b : AlgebraicCycle Y.left ℚ)
    (hp : a3i_CyclesMeetProperly X.left a (ccm3_flatPullback f.left b)) :
    a1p_pushforward f.left (a3i_intersect X.left a (ccm3_flatPullback f.left b)) =
      a3i_intersect Y.left (a1p_pushforward f.left a) b := by
  classical
  let s := (a3c_support_finite a).toFinset
  let r := (a3c_support_finite b).toFinset
  have hs : ∀ x ∉ s, a x = 0 := fun x hx => by simpa [s] using hx
  have hr : ∀ x ∉ r, b x = 0 := fun x hx => by simpa [r] using hx
  have hpb : ccm3_flatPullback f.left b =
      ∑ v ∈ r, a3m_smul (b v) (ccm3_flatPullbackPrime f.left v) := by
    unfold ccm3_flatPullback
    rw [finsum_eq_sum_of_support_subset (s := r)]
    · rfl
    · intro v hv
      by_contra hvr
      apply hv
      ext x
      simp [hr v hvr]
  have hpbw : ∀ v w, b v ≠ 0 → ccm3_flatPullbackPrime f.left v w ≠ 0 →
      ccm3_flatPullback f.left b w ≠ 0 := by
    intro v w hv hw
    rw [hpb, a3m_sum_apply, Finset.sum_eq_single v]
    · simpa using ⟨hv, hw⟩
    · intro v' _ hv'
      have h0 : ccm3_flatPullbackPrime f.left v' w = 0 := by
        by_contra h
        exact hv' ((a3i_flatPullbackPrime_image f v' w h).symm.trans
          (a3i_flatPullbackPrime_image f v w hw))
      rw [a3m_smul_apply, h0, mul_zero]
    · intro hvr
      exact absurd (hr v hvr) hv
  have hpair : ∀ u ∈ s, ∀ v ∈ r,
      a1p_pushforward f.left (a3i_intersect X.left
        (Function.locallyFinsuppWithin.single u 1) (ccm3_flatPullbackPrime f.left v)) =
      a3m_smul (a1p_degree f.left u) (a3i_intersectPrime Y.left (f.left u) v) := by
    intro u hu v hv
    have hu' : a u ≠ 0 := by simpa [s] using hu
    have hv' : b v ≠ 0 := by simpa [r] using hv
    ext z
    rw [a1p_pushforward_apply, a3m_smul_apply,
      ← hprime u v z (fun w hw => hp u w hu' (hpbw v w hv' hw)),
      ← finsum_set_coe_eq_finsum_mem]
    apply finsum_congr
    intro t
    congr 1
    rw [a3i_intersect_symm_aux, a3i_intersect_single_right_apply]
    apply finsum_congr
    intro w
    rw [a3i_intersectPrime_symm_aux X.left w u]
  have ha := a3m_eq_sum_single a s hs
  have hb := a3m_eq_sum_single b r hr
  rw [hpb]
  conv_lhs => rw [ha]
  conv_rhs => rw [ha, hb]
  simp only [a3i_intersect_sum_left, a3i_intersect_sum_right, a3i_intersect_smul_left,
    a3i_intersect_smul_right, a3i_pushforward_sum]
  simp only [a3i_pushforward_sum, a3m_smul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  rw [a3i_pushforward_smul, a3i_pushforward_smul, hpair u hu v hv, a3i_pushforward_smul,
    a1p_pushforward_single, one_mul, a3i_single_eq_smul (f.left u) (a1p_degree f.left u : ℚ),
    a3i_intersect_smul_left, a3i_intersect_smul_left, a3i_intersect_single_single]

/-- Global assembly of local associativity, after simultaneous moving of three cycles. -/
theorem a3i_assoc_global_assembly (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (hmk : ∀ (α β : AlgebraicCycle X.left ℚ), a3i_CyclesMeetProperly X.left α β →
      a3i_chowMul X.left (QuotientAddGroup.mk α) (QuotientAddGroup.mk β) =
        QuotientAddGroup.mk (a3i_intersect X.left α β))
    (a b c : a3i_ChowTotal X.left) :
    a3i_chowMul X.left (a3i_chowMul X.left a b) c =
      a3i_chowMul X.left a (a3i_chowMul X.left b c) := by
  induction a using QuotientAddGroup.induction_on with
  | _ α =>
    induction b using QuotientAddGroup.induction_on with
    | _ β =>
      induction c using QuotientAddGroup.induction_on with
      | _ γ =>
        obtain ⟨α', β', γ', hα, hβ, hγ, hab, hbc, hac, habc, habc', ht⟩ :=
          a3i_moving_assoc X α β γ
        have ea : (QuotientAddGroup.mk α' : a3i_ChowTotal X.left) = QuotientAddGroup.mk α :=
          QuotientAddGroup.eq_iff_sub_mem.mpr hα
        have eb : (QuotientAddGroup.mk β' : a3i_ChowTotal X.left) = QuotientAddGroup.mk β :=
          QuotientAddGroup.eq_iff_sub_mem.mpr hβ
        have ec : (QuotientAddGroup.mk γ' : a3i_ChowTotal X.left) = QuotientAddGroup.mk γ :=
          QuotientAddGroup.eq_iff_sub_mem.mpr hγ
        rw [← ea, ← eb, ← ec, hmk α' β' hab, hmk β' γ' hbc,
          hmk _ γ' habc, hmk α' _ habc']
        congr 1
        apply a3i_assoc_cycle_of_coeff
        intro u v w hu hv hw z
        exact a3i_assoc_local X u v w z (hab u v hu hv) (hbc v w hv hw)
          (hac u w hu hw) (ht u v w hu hv hw)

/-- Global assembly of the local proper-pushforward multiplicity formula.  The cycle-level
identity is stronger than the required equality modulo rational equivalence. -/
theorem a3i_projection_global_assembly {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (alpha : AlgebraicCycle X.left ℚ) (beta : AlgebraicCycle Y.left ℚ)
    (h1 : a3i_CyclesMeetProperly X.left alpha (ccm3_flatPullback f.left beta))
    (h2 : a3i_CyclesMeetProperly Y.left (a1p_pushforward f.left alpha) beta) :
    a1p_pushforward f.left (a3i_intersect X.left alpha (ccm3_flatPullback f.left beta)) =
      a3i_intersect Y.left (a1p_pushforward f.left alpha) beta := by
  exact a3i_projection_of_prime_coeff f (a3i_proper_pushforward_mult f) alpha beta h1


end HodgeLean.Adapters
