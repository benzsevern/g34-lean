module

public import HodgeLean.Adapters.IntersectionProductScafPart06

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart07.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A component supported at translation parameter zero cannot dominate that parameter. -/
theorem IntersectionProductScaf_not_square_of_s_vertical
    (w : (a3n_T (a3n_T X)).left)
    (hw : w ∈ Set.range (a3n_σ (a3n_T X) 0)) : ¬ a3k_SquarePos X w := by
  intro h
  exact a3k_not_mem_range_σ (a3n_T X) h.dom_s 0 (Or.inl rfl) hw

#print axioms IntersectionProductScaf_not_square_of_s_vertical

/-- The two cycle-valued operators underlying the translation construction. -/
structure IntersectionProductScafData (n : ℕ) where
  /-- The family on `X × ℙ¹_t × ℙ¹_s`, retaining both parameters. -/
  Θ₁ : AlgebraicCycle (a3n_T (a3h_PnO n)).left ℚ →
    AlgebraicCycle (a3n_T (a3n_T X)).left ℚ
  /-- The whole one-parameter family on `X × ℙ¹_s`. -/
  Θ₀ : AlgebraicCycle (a3h_PnO n).left ℚ → AlgebraicCycle (a3n_T X).left ℚ

variable {X} {n : ℕ}

/-- T1: cycle operators obtained from the line of projective translations. -/
def IntersectionProductScaf_transCycle
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) :
    IntersectionProductScafData X n where
  Θ₁ := IntersectionProductScaf_theta₁ X hfin M
  Θ₀ := IntersectionProductScaf_theta₀ X hfin M

/-- The explicit cycle operators of the inverse-translation family. -/
def IntersectionProductScaf_data
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) : IntersectionProductScafData X n :=
  IntersectionProductScaf_transCycle M a hfin

#print axioms IntersectionProductScaf_transCycle
#print axioms IntersectionProductScaf_data

/-- T2: the point-cycle operator is rational-linear. -/
theorem IntersectionProductScaf_transCycle_add :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          (∀ c c', (IntersectionProductScaf_data M a hfin).Θ₀ (c + c') =
            (IntersectionProductScaf_data M a hfin).Θ₀ c +
              (IntersectionProductScaf_data M a hfin).Θ₀ c') ∧
          (∀ (r : ℚ) c, (IntersectionProductScaf_data M a hfin).Θ₀ (a3m_smul r c) =
            a3m_smul r ((IntersectionProductScaf_data M a hfin).Θ₀ c))}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine a3r_generic_univ.mono fun M _ => ?_
  constructor
  · intro c c'
    exact IntersectionProductScaf_openFamilyCycle_add
      (IntersectionProductScaf_familyInclusion X M)
      (IntersectionProductScaf_familyMap₀ X hfin M) c c'
  · intro r c
    exact IntersectionProductScaf_openFamilyCycle_smul
      (IntersectionProductScaf_familyInclusion X M)
      (IntersectionProductScaf_familyMap₀ X hfin M) r c

#print axioms IntersectionProductScaf_transCycle_add

/-- The square-family operator on a pushed prime is the prime family multiplied by the
residue-field degree of the product projection. -/
theorem IntersectionProductScaf_theta₁_push_single
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    (IntersectionProductScaf_data M a hfin).Θ₁
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1)) =
      a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
        (IntersectionProductScaf_theta₁ X hfin M
          (Function.locallyFinsuppWithin.single
            ((a3h_G (a3h_πO X hfin)).left y) 1)) := by
  exact IntersectionProductScaf_openFamilyCycle_push_single
    (IntersectionProductScaf_familyInclusion (a3n_T X) M)
    (IntersectionProductScaf_familyMap₁ X hfin M)
    (a3h_G (a3h_πO X hfin)) y

#print axioms IntersectionProductScaf_theta₁_push_single

/-- Every nonzero member of a pushed-prime square family lies in the standard affine
translation-parameter chart. -/
theorem IntersectionProductScaf_theta₁_push_single_mem_U
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (w : (a3n_T (a3n_T X)).left)
    (hw : (IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) w ≠ 0) :
    w ∈ a3h_U (a3n_T X) := by
  rw [IntersectionProductScaf_theta₁_push_single, a3m_smul_apply] at hw
  exact IntersectionProductScaf_theta₁_single_mem_U X hfin M _ w
    (mul_ne_zero_iff.mp hw).2

#print axioms IntersectionProductScaf_theta₁_push_single_mem_U

/-- The product projection sends a point dominating the original parameter into the
standard affine chart of the projected product. -/
theorem IntersectionProductScaf_projectionProduct_image_mem_U
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1)) :
    (a3h_G (a3h_πO X hfin)).left y ∈ a3h_U (a3h_PnO n) := by
  apply IntersectionProductScaf_parameter_generic_mem_U
  rw [a3h_G_h_apply, hy]

#print axioms IntersectionProductScaf_projectionProduct_image_mem_U

/-- The line-family operator on a pushed prime is the prime family multiplied by the
residue-field degree of the finite projection. -/
theorem IntersectionProductScaf_theta₀_push_single
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (D : X.left) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a1p_pushforward (a3h_πO X hfin).left
          (Function.locallyFinsuppWithin.single D 1)) =
      a3m_smul (a1p_degree (a3h_πO X hfin).left D : ℚ)
        (IntersectionProductScaf_theta₀ X hfin M
          (Function.locallyFinsuppWithin.single ((a3h_πO X hfin).left D) 1)) := by
  exact IntersectionProductScaf_openFamilyCycle_push_single
    (IntersectionProductScaf_familyInclusion X M)
    (IntersectionProductScaf_familyMap₀ X hfin M)
    (a3h_πO X hfin) D

#print axioms IntersectionProductScaf_theta₀_push_single

/-- The right side of the original-face identity can be read by taking the boundary on `X`
before the finite projection. -/
theorem IntersectionProductScaf_theta₀_boundary_push
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a3k_bd (a3h_PnO n)
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
      IntersectionProductScaf_theta₀ X hfin M
        (a1p_pushforward (a3h_πO X hfin).left
          (a3k_bd X (Function.locallyFinsuppWithin.single y 1))) := by
  rw [← a3h_push_bd (a3h_πO X hfin)]
  rfl

#print axioms IntersectionProductScaf_theta₀_boundary_push

/-- For one input prime, the projected boundary in the line-family reduction is the
pushforward of its prime boundary piece. -/
theorem IntersectionProductScaf_theta₀_boundary_piece
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a3k_bd (a3h_PnO n)
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
      IntersectionProductScaf_theta₀ X hfin M
        (a1p_pushforward (a3h_πO X hfin).left (a3k_piece X y)) := by
  rw [IntersectionProductScaf_theta₀_boundary_push, a3k_bd_single]

#print axioms IntersectionProductScaf_theta₀_boundary_piece

/-- A vertical input prime contributes zero to the projected-boundary side of the
original-face identity. -/
theorem IntersectionProductScaf_theta₀_boundary_vertical
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y ≠ genericPoint (g3c_P 1)) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a3k_bd (a3h_PnO n)
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) = 0 := by
  rw [IntersectionProductScaf_theta₀_boundary_piece]
  have hp : a3k_piece X y = 0 := by
    rw [a3k_piece, dite_eq_right hy]
  rw [hp, a3k_pushforward_zero]
  rw [IntersectionProductScaf_theta₀, IntersectionProductScaf_openFamilyCycle,
    IntersectionProductTrans_flatPullback_zero, a3k_pushforward_zero]

#print axioms IntersectionProductScaf_theta₀_boundary_vertical

/-- For a dominating input prime, the projected-boundary side is the line family of the
projected principal divisor cycle. -/
theorem IntersectionProductScaf_theta₀_boundary_dom
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1)) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a3k_bd (a3h_PnO n)
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
      IntersectionProductScaf_theta₀ X hfin M
        (a1p_pushforward (a3h_πO X hfin).left
          (a1p_pushforward (a3n_q X).left (a3o_cyc X y hy))) := by
  rw [IntersectionProductScaf_theta₀_boundary_piece, a3k_piece_of_dom X y hy]

#print axioms IntersectionProductScaf_theta₀_boundary_dom

set_option backward.isDefEq.respectTransparency false in
/-- A component below the expected codimension has zero Serre multiplicity. -/
theorem IntersectionProductScaf_serreMult_eq_zero_of_coheight_lt
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom]
    (u v z : Y.left) (hz : z ∈ a3y_comps u v)
    (hlt : coheight z < coheight u + coheight v) :
    a3i_serreMult Y.left z u v = 0 := by
  obtain ⟨huz, hvz, hmin⟩ := a3y_comps_spec u v hz
  obtain ⟨cu, cz, du, hcu, hcz, hdu, heu⟩ := a3y_dims Y huz
  obtain ⟨cv, cz', dv, hcv, hcz', hdv, hev⟩ := a3y_dims Y hvz
  have hzz : cz' = cz := by exact_mod_cast hcz'.symm.trans hcz
  subst cz'
  have hlt' : cz < cu + cv := by
    rw [hcz, hcu, hcv] at hlt
    exact_mod_cast hlt
  have hdim : ringKrullDim (Y.left.presheaf.stalk z) = cz := by
    rw [ringKrullDim_stalk_eq_coheight, hcz]
    rfl
  have hspec (P : PrimeSpectrum (Y.left.presheaf.stalk z))
      (w : Y.left) (hw : w ⤳ z) (hle : a3i_stalkIdeal Y.left z w ≤ P.asIdeal) :
      w ⤳ Y.left.fromSpecStalk z P := by
    have hsp : a3y_pt z w hw ⤳ P := by
      rw [← PrimeSpectrum.le_iff_specializes]
      exact hle
    have h := hsp.map (Y.left.fromSpecStalk z).continuous
    rwa [a3y_fromSpecStalk_pt] at h
  have hzero := a3w_vanishing_stalk Y z
    (Y.left.presheaf.stalk z ⧸ a3i_stalkIdeal Y.left z u)
    (Y.left.presheaf.stalk z ⧸ a3i_stalkIdeal Y.left z v)
    (by
      intro P hP Q hQ R hPR hQR
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at hP hQ
      have he := hmin (Y.left.fromSpecStalk z R)
        (hspec R u huz (hP.trans hPR)) (hspec R v hvz (hQ.trans hQR))
        (a3y_specializes_fromSpecStalk z R)
      apply (Y.left.fromSpecStalk z).isEmbedding.injective
      simpa only [Scheme.fromSpecStalk_closedPoint] using he)
    (by
      intro P hP Q hQ
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at hP hQ
      have hp := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP)
        (Ideal.Quotient.factor_surjective hP)
      have hq := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ)
        (Ideal.Quotient.factor_surjective hQ)
      rw [hdu] at hp
      rw [hdv] at hq
      rw [hdim]
      exact lt_of_le_of_lt (add_le_add hp hq) (by exact_mod_cast (by omega : du + dv < cz)))
    cz (by rw [hdim])
  simpa only [a3i_serreMult, a3i_torModule, a3s_chi, hcz, ENat.toNat_natCast] using hzero

#print axioms IntersectionProductScaf_serreMult_eq_zero_of_coheight_lt

/-- A component of a vertical prime's intersection with an original endpoint face is
that prime itself. -/
theorem IntersectionProductScaf_comps_E_vertical
    (w : (a3n_T (a3n_T X)).left)
    (hw : a3n_h X ((a3n_q (a3n_T X)).left w) ≠ genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1)
    (z : (a3n_T (a3n_T X)).left) (hz : z ∈ a3y_comps w (a3k_E X c)) : z = w := by
  obtain ⟨hwz, hEz, hmin⟩ := a3y_comps_spec _ _ hz
  have hp := (hwz.map (a3n_q (a3n_T X)).left.continuous).map (a3n_p X).continuous
  have he : a3n_p X ((a3n_q (a3n_T X)).left w) =
      a3n_p X ((a3n_q (a3n_T X)).left z) := by
    by_contra hne
    apply hw
    change a3n_π (a3n_p X ((a3n_q (a3n_T X)).left w)) = _
    rw [a3k_P1_eq_generic hp hne, a3k_π_generic]
  have heh := congrArg a3n_π he
  change a3n_h X ((a3n_q (a3n_T X)).left w) =
    a3n_h X ((a3n_q (a3n_T X)).left z) at heh
  rw [a3n_b_specializes_iff] at hEz
  obtain ⟨x, hx⟩ := a3n_mem_range_σ_of_specializes X c hEz
  have hwr : (a3n_q (a3n_T X)).left w ∈ Set.range (a3n_σ X c) := by
    rcases hc with rfl | rfl
    · refine ⟨_, (a3n_eq_σ0 X _ ?_).symm⟩
      rw [heh, ← hx]
      exact a3n_h_σ0 X x
    · refine ⟨_, (a3n_eq_σ1 X _ ?_).symm⟩
      rw [heh, ← hx]
      exact a3n_h_σ1 X x
  obtain ⟨x', hx'⟩ := hwr
  have hEw : a3k_E X c ⤳ w := by
    rw [a3n_b_specializes_iff, ← hx']
    exact (genericPoint_specializes x').map (a3n_σ X c).continuous
  exact (hmin w (specializes_refl w) hEw hwz).symm

#print axioms IntersectionProductScaf_comps_E_vertical


/-- Intersection with either original endpoint face vanishes for a vertical prime. -/
theorem IntersectionProductScaf_intersectPrime_E_vertical
    (w : (a3n_T (a3n_T X)).left)
    (hw : a3n_h X ((a3n_q (a3n_T X)).left w) ≠ genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    a3i_intersectPrime (a3n_T (a3n_T X)).left w (a3k_E X c) = 0 := by
  ext z
  rw [a3y_intersectPrime_apply]
  split_ifs with hz
  · have he := IntersectionProductScaf_comps_E_vertical w hw c hc z hz
    have hlt : coheight z < coheight w + coheight (a3k_E X c) := by
      rw [he, a3k_coheight_E]
      simpa only [add_comm] using
        ENat.lt_add_left (a3c_coheight_ne_top _ w) (by decide : (0 : ℕ∞) < 1)
    rw [IntersectionProductScaf_serreMult_eq_zero_of_coheight_lt
      (a3n_T (a3n_T X)) w (a3k_E X c) z hz hlt, Int.cast_zero]
    rfl
  · rfl

#print axioms IntersectionProductScaf_intersectPrime_E_vertical

/-- A square cycle with no member dominating the original parameter has zero original face. -/
theorem IntersectionProductScaf_dt_vertical
    (W : AlgebraicCycle (a3n_T (a3n_T X)).left ℚ)
    (hW : ∀ w, W w ≠ 0 →
      a3n_h X ((a3n_q (a3n_T X)).left w) ≠ genericPoint (g3c_P 1)) :
    a3k_dt X W = 0 := by
  have hi (c : ℂ) (hc : c = 0 ∨ c = 1) :
      a3i_intersect (a3n_T (a3n_T X)).left W
        (Function.locallyFinsuppWithin.single (a3k_E X c) 1) = 0 := by
    let s := (a3m_support_finite W).toFinset
    rw [a3k_intersect_single_eq_sum _ W _ s (fun w hw => by simpa [s] using hw)]
    apply Finset.sum_eq_zero
    intro w hw
    have hw' : W w ≠ 0 := by simpa [s] using hw
    rw [IntersectionProductScaf_intersectPrime_E_vertical w (hW w hw') c hc]
    ext z
    exact mul_zero _
  rw [a3k_dt, hi 0 (Or.inl rfl), hi 1 (Or.inr rfl)]
  have hz : a3m_smul (a3k_cycT X (a3n_σ X 0 (genericPoint X.left)))
      (0 : AlgebraicCycle (a3n_T (a3n_T X)).left ℚ) +
      a3m_smul (a3k_cycT X (a3n_σ X 1 (genericPoint X.left))) 0 = 0 := by
    ext z
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, a3m_smul_apply,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, mul_zero, add_zero]
  rw [hz, a3k_pushforward_zero]

#print axioms IntersectionProductScaf_dt_vertical

/-- The original face of the square translation family of a vertical input is zero. -/
theorem IntersectionProductScaf_dt_theta₁_vertical
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y ≠ genericPoint (g3c_P 1)) :
    a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) = 0 := by
  apply IntersectionProductScaf_dt_vertical
  intro w hw
  exact IntersectionProductScaf_theta₁_not_dom_t X hfin M y hy w hw

#print axioms IntersectionProductScaf_dt_theta₁_vertical

/-- Translation commutes with the original face for every vertical input prime. -/
theorem IntersectionProductScaf_t_face_vertical
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y ≠ genericPoint (g3c_P 1)) :
    a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) =
    (IntersectionProductScaf_data M a hfin).Θ₀
      (a3k_bd (a3h_PnO n)
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1))) := by
  rw [IntersectionProductScaf_dt_theta₁_vertical M a hfin y hy,
    IntersectionProductScaf_theta₀_boundary_vertical M a hfin y hy]

#print axioms IntersectionProductScaf_t_face_vertical

/-- The original-parameter face operator sends the zero square cycle to zero. -/
theorem IntersectionProductScaf_dt_zero :
    a3k_dt X (0 : AlgebraicCycle (a3n_T (a3n_T X)).left ℚ) = 0 := by
  have h := a3k_dt_add X 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

#print axioms IntersectionProductScaf_dt_zero

/-- The original face of a pushed prime square family is the prime-family face multiplied
by the residue-field degree of the product projection. -/
theorem IntersectionProductScaf_dt_theta₁_push_single
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1))) =
      a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
        (a3k_dt X (IntersectionProductScaf_theta₁ X hfin M
          (Function.locallyFinsuppWithin.single
            ((a3h_G (a3h_πO X hfin)).left y) 1))) := by
  rw [IntersectionProductScaf_theta₁_push_single, a3k_dt_smul]

#print axioms IntersectionProductScaf_dt_theta₁_push_single

/-- A vertical prime and the boundary of its pushed square family vanish at every dominating
point. -/
theorem IntersectionProductScaf_theta₁_pushed_vertical_difference
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y y' : (a3n_T X).left)
    (hy : a3n_h X y ≠ genericPoint (g3c_P 1))
    (hy' : a3n_h X y' = genericPoint (g3c_P 1)) :
    ((Function.locallyFinsuppWithin.single y 1 : AlgebraicCycle (a3n_T X).left ℚ) -
      a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1)))) y' = 0 := by
  exact IntersectionProductScaf_theta₁_vertical_difference X hfin M y y' hy hy'

#print axioms IntersectionProductScaf_theta₁_pushed_vertical_difference

/-- The excess assertion for the pushed translation difference is vacuous on a vertical input. -/
theorem IntersectionProductScaf_components_vertical
    (beta : AlgebraicCycle X.left ℚ) (k : ℕ)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y y' : (a3n_T X).left)
    (hy : a3n_h X y ≠ genericPoint (g3c_P 1))
    (hdiff : ((Function.locallyFinsuppWithin.single y 1 :
        AlgebraicCycle (a3n_T X).left ℚ) -
      a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0)
    (hy' : a3n_h X y' = genericPoint (g3c_P 1)) :
    a3k_ExcessLE X beta y' k := by
  exact (hdiff (IntersectionProductScaf_theta₁_pushed_vertical_difference
    M a hfin y y' hy hy')).elim

#print axioms IntersectionProductScaf_components_vertical

/-- The excess calculation reduces to inputs dominating the original parameter. -/
theorem IntersectionProductScaf_components_of_dom
    (beta : AlgebraicCycle X.left ℚ) (k : ℕ)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y y' : (a3n_T X).left)
    (hdiff : ((Function.locallyFinsuppWithin.single y 1 :
        AlgebraicCycle (a3n_T X).left ℚ) -
      a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0)
    (hy' : a3n_h X y' = genericPoint (g3c_P 1))
    (hdom : a3n_h X y = genericPoint (g3c_P 1) → a3k_ExcessLE X beta y' k) :
    a3k_ExcessLE X beta y' k := by
  by_cases hy : a3n_h X y = genericPoint (g3c_P 1)
  · exact hdom hy
  · exact IntersectionProductScaf_components_vertical beta k M a hfin y y' hy hdiff hy'

#print axioms IntersectionProductScaf_components_of_dom

/-- The finite set of all boundary components contributed by members of `S`. -/
def IntersectionProductScaf_pieceSupport (S : Finset (a3n_T X).left) : Finset X.left :=
  S.biUnion fun y => (a3m_support_finite (a3k_piece X y)).toFinset

/-- Every nonzero boundary component contributed by `S` lies in `pieceSupport`. -/
theorem IntersectionProductScaf_mem_pieceSupport
    (S : Finset (a3n_T X).left) (D : X.left)
    (hD : ∃ y ∈ S, a3k_piece X y D ≠ 0) :
    D ∈ IntersectionProductScaf_pieceSupport S := by
  obtain ⟨y, hy, hpiece⟩ := hD
  rw [IntersectionProductScaf_pieceSupport, Finset.mem_biUnion]
  exact ⟨y, hy, (a3m_support_finite (a3k_piece X y)).mem_toFinset.mpr hpiece⟩

#print axioms IntersectionProductScaf_pieceSupport
#print axioms IntersectionProductScaf_mem_pieceSupport

/-- The finite set of boundary-component and comparison-cycle pairs relevant to good position. -/
def IntersectionProductScaf_pieceBetaSupport (beta : AlgebraicCycle X.left ℚ)
    (S : Finset (a3n_T X).left) : Finset (X.left × X.left) :=
  (IntersectionProductScaf_pieceSupport S).product (a3m_support_finite beta).toFinset

/-- Every pair occurring in the good-position assertion lies in `pieceBetaSupport`. -/
theorem IntersectionProductScaf_mem_pieceBetaSupport
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (D v : X.left) (hD : ∃ y ∈ S, a3k_piece X y D ≠ 0) (hv : beta v ≠ 0) :
    (D, v) ∈ IntersectionProductScaf_pieceBetaSupport beta S := by
  exact Finset.mk_mem_product (IntersectionProductScaf_mem_pieceSupport S D hD)
    ((a3m_support_finite beta).mem_toFinset.mpr hv)

#print axioms IntersectionProductScaf_pieceBetaSupport
#print axioms IntersectionProductScaf_mem_pieceBetaSupport

/-- Excess zero for translated boundary components supplies their good-position assertion. -/
theorem IntersectionProductScaf_transCycle_good_of_excess
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hExcess :
      a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
        ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
            (a3r_lin (a3r_mat a)).toRingHom).Finite,
          a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
            ∀ D : X.left, (∃ y ∈ S, a3k_piece X y D ≠ 0) →
              (∀ v, beta v ≠ 0 → a3i_MeetProperly X.left D v) →
              ∀ y', (IntersectionProductScaf_data M a hfin).Θ₀
                  (a1p_pushforward (a3h_πO X hfin).left
                    (Function.locallyFinsuppWithin.single D 1)) y' ≠ 0 →
                a3n_h X y' = genericPoint (g3c_P 1) →
                  a3k_ExcessLE X beta y' 0}}) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ D : X.left, (∃ y ∈ S, a3k_piece X y D ≠ 0) →
            (∀ v, beta v ≠ 0 → a3i_MeetProperly X.left D v) →
            ∀ y', (IntersectionProductScaf_data M a hfin).Θ₀
                (a1p_pushforward (a3h_πO X hfin).left
                  (Function.locallyFinsuppWithin.single D 1)) y' ≠ 0 →
              ∀ hy' : a3n_h X y' = genericPoint (g3c_P 1), a3o_Good X beta y' hy'}} := by
  refine hExcess.mono fun a ha hfin => (ha hfin).mono ?_
  intro M hM D hD hproper y' hy' hdom
  exact a3k_good_of_excessLE_zero X beta y' hdom (hM D hD hproper y' hy' hdom)

#print axioms IntersectionProductScaf_transCycle_good_of_excess

/-- Primewise generic original-face identities on dominating inputs suffice for a finite collection. -/
theorem IntersectionProductScaf_t_face_finset
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (S : Finset (a3n_T X).left)
    (h : ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
        (IntersectionProductScaf_data M a hfin).Θ₀
          (a3k_bd (a3h_PnO n) (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)))}) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ y ∈ S, a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
        (IntersectionProductScaf_data M a hfin).Θ₀
          (a3k_bd (a3h_PnO n) (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)))} := by
  have hall : ∀ y ∈ S, a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
        (IntersectionProductScaf_data M a hfin).Θ₀
          (a3k_bd (a3h_PnO n) (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)))} := by
    intro y hy
    by_cases hdom : a3n_h X y = genericPoint (g3c_P 1)
    · exact h y hy hdom
    · exact a3r_generic_univ.mono fun M _ =>
        IntersectionProductScaf_t_face_vertical M a hfin y hdom
  exact (a3r_generic_iInter S _ hall).mono fun M hM y hy => hM y hy

#print axioms IntersectionProductScaf_t_face_finset

/-- A generic excess estimate on dominating inputs extends to every input in the finite set. -/
theorem IntersectionProductScaf_transCycle_components_of_dom
    (beta : AlgebraicCycle X.left ℚ) (k : ℕ) (S : Finset (a3n_T X).left)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hdom : a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ y',
        ((Function.locallyFinsuppWithin.single y 1 :
            AlgebraicCycle (a3n_T X).left ℚ) -
          a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
            (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
              (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0 →
          a3n_h X y' = genericPoint (g3c_P 1) → ¬ a3h_Residual X a y y' →
            a3k_ExcessLE X beta y' k}) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ y ∈ S, ∀ y', ((Function.locallyFinsuppWithin.single y 1 :
          AlgebraicCycle (a3n_T X).left ℚ) -
        a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0 →
        a3n_h X y' = genericPoint (g3c_P 1) → ¬ a3h_Residual X a y y' →
          a3k_ExcessLE X beta y' k} := by
  refine hdom.mono fun M hM y hy y' hdiff hy' hres =>
    IntersectionProductScaf_components_of_dom beta k M a hfin y y' hdiff hy' ?_
  exact fun hdomy => hM y hy hdomy y' hdiff hy' hres

#print axioms IntersectionProductScaf_transCycle_components_of_dom

/-- Generalization lifting, translation domination, and the two face conditions give square
position for every member of the finite input family. -/
theorem IntersectionProductScaf_transCycle_face_of_conditions
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (S : Finset (a3n_T X).left)
    (hS : ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1))
    (hcond : a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left ∧
      ∀ y ∈ S, ∀ w,
        (IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)) w ≠ 0 →
        ∃ hdoms : a3n_h (a3n_T X) w = genericPoint (g3c_P 1),
          (∀ d, a3o_cyc (a3n_T X) w hdoms d ≠ 0 →
            a3n_h X ((a3n_q (a3n_T X)).left d) = genericPoint (g3c_P 1)) ∧
          (∀ c : ℂ, (c = 0 ∨ c = 1) → ∀ z ∈ a3y_comps w (a3k_E X c),
            a3n_h (a3n_T X) z ∉ a3m_Z0 ∧ a3n_h (a3n_T X) z ∉ a3m_Zinf)}) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ y ∈ S, ∀ w, (IntersectionProductScaf_data M a hfin).Θ₁
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1)) w ≠ 0 →
        a3k_SquarePos X w} := by
  refine hcond.mono fun M hM y hy w hw => ?_
  obtain ⟨hgeneral, hM⟩ := hM
  obtain ⟨hdoms, hfaces, hfacet⟩ := hM y hy w hw
  exact IntersectionProductScaf_squarePos_of_generalizing X hfin M hgeneral y
    (hS y hy) w hw hdoms hfaces hfacet

#print axioms IntersectionProductScaf_transCycle_face_of_conditions

/-- The extended ideal of the prime square inverse image.
Source: Fulton, *Intersection Theory*, second edition, §1.5 (inverse images of subschemes). -/
def IntersectionProductScaf_squarePrimeIdeal
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) (y : (a3n_T X).left) :
    (a3n_T (a3n_T X)).left.IdealSheafData :=
  (ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left
    ((a3h_G (a3h_πO X hfin)).left y)).map
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left

/-- The extended square support retains specialization of the complex original parameter. -/
theorem IntersectionProductScaf_squarePrimeIdeal_parameter_specializes
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (w : (a3n_T (a3n_T X)).left)
    (hw : w ∈ (IntersectionProductScaf_squarePrimeIdeal M a hfin y).support) :
    a3n_p X y ⤳ a3n_p X ((a3n_q (a3n_T X)).left w) := by
  have hcomm : (IntersectionProductScaf_familyInclusion (a3n_T X) M).left ≫
      ((a3n_q (a3n_T X)).left ≫ a3n_p X) =
      (IntersectionProductScaf_familyMap₁ X hfin M).left ≫ a3n_p (a3h_PnO n) := by
    rw [← Category.assoc, IntersectionProductScaf_familyInclusion_base,
      IntersectionProductScaf_familyMap₁_parameter]
    rfl
  have hs := IntersectionProductScaf_extended_inverseIdeal_parameter_specializes
    (IntersectionProductScaf_familyInclusion (a3n_T X) M).left
    (IntersectionProductScaf_familyMap₁ X hfin M).left
    ((a3n_q (a3n_T X)).left ≫ a3n_p X) (a3n_p (a3h_PnO n)) hcomm
    ((a3h_G (a3h_πO X hfin)).left y) w hw
  have he := congrArg (fun f : (a3n_T X).left ⟶ a3n_P1.left => f y)
    (a3h_G_p (a3h_πO X hfin))
  change a3n_p (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y) = a3n_p X y at he
  rw [he] at hs
  exact hs
#print axioms IntersectionProductScaf_squarePrimeIdeal_parameter_specializes

/-- The original-parameter fibre cycle, weighted by the input projection degree.
Source: Fulton, *Intersection Theory*, second edition, §§1.5–1.6 (fundamental cycles and degree). -/
def IntersectionProductScaf_originalFibreCycle
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) (y : (a3n_T X).left) (c : ℂ) :
    AlgebraicCycle (a3n_T X).left ℚ :=
  a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
    (a2g_fundCycle (((IntersectionProductScaf_squarePrimeIdeal M a hfin y).comap
      (a3k_ι X c)).subschemeι))

/-- The translation-parameter fibre cycle, weighted by the input projection degree.
Source: Fulton, *Intersection Theory*, second edition, §§1.5–1.6 (fundamental cycles and degree). -/
def IntersectionProductScaf_translationFibreCycle
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) (y : (a3n_T X).left) (c : ℂ) :
    AlgebraicCycle (a3n_T X).left ℚ :=
  a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
    (a2g_fundCycle (((IntersectionProductScaf_squarePrimeIdeal M a hfin y).comap
      (a3n_σ (a3n_T X) c)).subschemeι))

#print axioms IntersectionProductScaf_squarePrimeIdeal
#print axioms IntersectionProductScaf_originalFibreCycle
#print axioms IntersectionProductScaf_translationFibreCycle

/-- The zero translation fibre is the inverse-image cycle of the projected input, with its degree. -/
theorem IntersectionProductScaf_translationFibreCycle_zero
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) (y : (a3n_T X).left) :
    IntersectionProductScaf_translationFibreCycle M a hfin y 0 =
      a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
        (ccm3_flatPullbackPrime (a3h_G (a3h_πO X hfin)).left
          ((a3h_G (a3h_πO X hfin)).left y)) := by
  unfold IntersectionProductScaf_translationFibreCycle IntersectionProductScaf_squarePrimeIdeal
  rw [IntersectionProductScaf_square_zero_fundCycle]
#print axioms IntersectionProductScaf_translationFibreCycle_zero

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finite dominant morphism between integral schemes with normal target lifts generalizations. -/
theorem IntersectionProductScaf_finite_normal_generalizing
    {Z Y : Scheme.{0}} [IsIntegral Z] [IsIntegral Y]
    (f : Z ⟶ Y) [IsFinite f] [IsDominant f] (hY : zmtiso_IsNormal Y) :
    GeneralizingMap f := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  intro x y hy
  obtain ⟨U, hU, hfx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  have hyU : y ∈ U := hy.mem_open U.isOpen hfx
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have : Nonempty U := ⟨⟨f x, hfx⟩⟩
  have : Nonempty V := ⟨⟨x, hfx⟩⟩
  have : IsIntegrallyClosed Γ(Y, U) := by
    refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf
      ⟨hU.fromSpec ⟨P, hP.isPrime⟩, (hU.isoSpec.inv _).2⟩
    have : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec ⟨P, hP.isPrime⟩)) P :=
      hU.isLocalization_stalk' ⟨P, hP.isPrime⟩ (hU.isoSpec.inv _).2
    exact (hY _).2.of_equiv
      (IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk (hU.fromSpec ⟨P, hP.isPrime⟩))
        (Localization.AtPrime P)).toRingEquiv
  obtain ⟨p, hp⟩ : ∃ p, hV.fromSpec p = x := by
    have hx : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hfx
    exact hx
  obtain ⟨q, hq⟩ : ∃ q, hU.fromSpec q = y := by
    have hx : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
    exact hx
  have hcomm : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
    simpa only [Scheme.Hom.app_eq_appLE] using
      hU.SpecMap_appLE_fromSpec f hV (le_refl V)
  have hgen := IntersectionProductScaf_finite_generalizing (f.app U).hom
    (f.finite_app U hU) (f.app_injective U)
  have hqp : q ⤳ Spec.map (f.app U) p := by
    apply hU.fromSpec.isOpenEmbedding.isEmbedding.specializes_iff.mp
    rw [hq, ← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hp]
    exact hy
  obtain ⟨p', hpp, hpq⟩ := hgen hqp
  refine ⟨hV.fromSpec p', ?_, ?_⟩
  · simpa only [hp] using hpp.map hV.fromSpec.continuous
  · rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
    change hU.fromSpec (PrimeSpectrum.comap (f.app U).hom p') = y
    rw [hpq, hq]

#print axioms IntersectionProductScaf_finite_normal_generalizing

/-- Taking the product with the projective parameter preserves finiteness of the projection. -/
theorem IntersectionProductScaf_projectionProduct_finite
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite) :
    IsFinite (a3h_G (a3h_πO X hfin)).left := by
  rw [Over.whiskerRight_left]
  exact MorphismProperty.pullbackMap (P := @IsFinite)
    (inferInstance : IsFinite (a3h_πO X hfin).left)
    (inferInstance : IsFinite (𝟙 a3n_P1.left))
    (Over.w (a3h_πO X hfin)).symm (Category.id_comp _).symm
#print axioms IntersectionProductScaf_projectionProduct_finite


/-- The finite projection still lifts generalizations after adjoining the original projective parameter. -/
theorem IntersectionProductScaf_projectionProduct_generalizing
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n) :
    GeneralizingMap (a3h_G (a3h_πO X hfin)).left := by
  have : Smooth (a3h_PnO n).hom := IntersectionProductScaf_projective_smooth n
  have : IsIntegral (a3h_PnO n).left :=
    IntersectionProductScaf_projectionTarget_integral X hfin hn
  have : MorphismProperty.IsStableUnderComposition (@Surjective.{0}) :=
    ⟨fun f g hf hg => ⟨hg.1.comp hf.1⟩⟩
  have : Surjective (a3h_πO X hfin).left :=
    ⟨a3h_π_surjective X hfin (a3h_dim_cone X n hn)⟩
  have : IsFinite (a3h_G (a3h_πO X hfin)).left := by
    rw [Over.whiskerRight_left]
    exact MorphismProperty.pullbackMap (P := @IsFinite)
      (inferInstance : IsFinite (a3h_πO X hfin).left)
      (inferInstance : IsFinite (𝟙 a3n_P1.left))
      (Over.w (a3h_πO X hfin)).symm (Category.id_comp _).symm
  have : Surjective (a3h_G (a3h_πO X hfin)).left := by
    rw [Over.whiskerRight_left]
    exact MorphismProperty.pullbackMap (P := @Surjective)
      (inferInstance : Surjective (a3h_πO X hfin).left)
      (inferInstance : Surjective (𝟙 a3n_P1.left))
      (Over.w (a3h_πO X hfin)).symm (Category.id_comp _).symm
  exact IntersectionProductScaf_finite_normal_generalizing _
    (zmtiso_normal_of_smooth (a3n_T (a3h_PnO n)).left (a3n_T (a3h_PnO n)).hom)
#print axioms IntersectionProductScaf_projectionProduct_generalizing

/-- The prime pullback under the product projection has its support on the corresponding fibre. -/
theorem IntersectionProductScaf_projectionProduct_pullback_support
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n)
    (z : (a3n_T (a3h_PnO n)).left) (y : (a3n_T X).left) :
    ccm3_flatPullbackPrime (a3h_G (a3h_πO X hfin)).left z y ≠ 0 ↔
      (a3h_G (a3h_πO X hfin)).left y = z := by
  have := IntersectionProductScaf_projectionProduct_finite X hfin
  exact IntersectionProductScaf_pullbackPrime_support_iff (a3h_G (a3h_πO X hfin))
    (IntersectionProductScaf_projectionProduct_generalizing (X := X) a hfin hn) z y
#print axioms IntersectionProductScaf_projectionProduct_pullback_support


/-- A nonzero zero-fibre coefficient maps to the projected input point. -/
theorem IntersectionProductScaf_translationFibreCycle_zero_image
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (hn : Order.height (genericPoint X.left) = n)
    (y y' : (a3n_T X).left)
    (hy' : IntersectionProductScaf_translationFibreCycle M a hfin y 0 y' ≠ 0) :
    (a3h_G (a3h_πO X hfin)).left y' = (a3h_G (a3h_πO X hfin)).left y := by
  rw [IntersectionProductScaf_translationFibreCycle_zero, a3m_smul_apply] at hy'
  apply (IntersectionProductScaf_projectionProduct_pullback_support X hfin hn _ y').mp
  exact (mul_ne_zero_iff.mp hy').2
#print axioms IntersectionProductScaf_translationFibreCycle_zero_image

end HodgeLean.Adapters
