module

public import HodgeLean.Adapters.IntersectionProductScafPart12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart13.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {X} {n : ℕ}


section BoundarySpecialization
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Ring.toIntAlgebra AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
  (j : Fin (a3s_N X + 1))

/-- Extending the scalar coefficients commutes with a matrix operation on sections. -/
theorem IntersectionProductScaf_matrixSections_complexify
    {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    (β : ℂ →+* B) (A : Matrix σ σ B) (f : MvPolynomial σ R →+* B) :
    eval₂Hom β (fun k => IntersectionProductScaf_matrixSections A f (MvPolynomial.X k)) =
      IntersectionProductScaf_matrixSections A (eval₂Hom β (fun k => f (MvPolynomial.X k))) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [IntersectionProductScaf_matrixSections]
  · intro k
    simp [IntersectionProductScaf_matrixSections]
#print axioms IntersectionProductScaf_matrixSections_complexify

/-- The original endpoint equation holds on every double chart above that endpoint. -/
theorem IntersectionProductScaf_boundary_original_scalar
    (r : Fin 2) (c : ℂ) (x : (a3n_T X).left)
    (w : (IntersectionProductScaf_boundaryProductOver X j r).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j r w = a3k_ι X c x) :
    IntersectionProductScaf_boundaryOriginalSections X j r a3m_t₁ -
      IntersectionProductScaf_complexScalars (IntersectionProductScaf_boundaryProductOver X j r) c ∈
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal := by
  let p : IntersectionProductScaf_boundaryProductOver X j r ⟶ a3n_P1 :=
    Over.homMk (IntersectionProductScaf_boundaryProductChart X j r) rfl ≫
      a3n_q (a3n_T X) ≫ Over.homMk (a3n_p X) pullback.condition.symm
  apply IntersectionProductScaf_parameter_section_scalar _ _ p
  · exact IntersectionProductScaf_boundaryOriginalSections_map X j r
  · change a3n_p X ((a3n_q (a3n_T X)).left
        (IntersectionProductScaf_boundaryProductChart X j r w)) = _
    rw [hw]
    have he := congrArg (fun f : (a3n_T X).left ⟶ a3n_P1.left => f x)
      (show a3k_ι X c ≫ (a3n_q (a3n_T X)).left ≫ a3n_p X =
        (a3n_q X).left ≫ X.hom ≫ a3n_pt c by
        rw [← Category.assoc, a3k_ι_q, Category.assoc, a3n_σ_p])
    exact he.trans (congrArg (a3n_pt c) (Subsingleton.elim _ _))
#print axioms IntersectionProductScaf_boundary_original_scalar

/-- A finite translation parameter gives its scalar equation on the double chart. -/
theorem IntersectionProductScaf_boundary_translation_scalar
    (c t : ℂ) (x : (a3n_T X).left)
    (w : (IntersectionProductScaf_boundaryProductOver X j 0).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j 0 w = a3k_ι X c x)
    (ht : a3n_p X x = a3n_pt t a3n_o) :
    IntersectionProductScaf_boundaryTranslationSections X j 0 a3m_t₁ -
      IntersectionProductScaf_complexScalars (IntersectionProductScaf_boundaryProductOver X j 0) t ∈
        ((IntersectionProductScaf_boundaryProductOver X j 0).left.toSpecΓ w).asIdeal := by
  let p : IntersectionProductScaf_boundaryProductOver X j 0 ⟶ a3n_P1 :=
    Over.homMk (IntersectionProductScaf_boundaryProductChart X j 0) rfl ≫
      Over.homMk (a3n_p (a3n_T X)) pullback.condition.symm
  apply IntersectionProductScaf_parameter_section_scalar _ _ p
  · exact IntersectionProductScaf_boundaryTranslationSections_map X j 0
  · change a3n_p (a3n_T X) (IntersectionProductScaf_boundaryProductChart X j 0 w) = _
    rw [hw, ← Scheme.Hom.comp_apply, a3k_ι_p]
    exact ht
#print axioms IntersectionProductScaf_boundary_translation_scalar

/-- The infinity translation coordinate vanishes above points outside the finite chart. -/
theorem IntersectionProductScaf_boundary_translation_infinity
    (c : ℂ) (x : (a3n_T X).left)
    (w : (IntersectionProductScaf_boundaryProductOver X j 1).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j 1 w = a3k_ι X c x)
    (hx : a3n_p X x ∉ Set.range (a3m_Pnκ 1 0)) :
    IntersectionProductScaf_boundaryTranslationSections X j 1 (chartCoordinate (1 : Fin 2) 0) ∈
        ((IntersectionProductScaf_boundaryProductOver X j 1).left.toSpecΓ w).asIdeal := by
  let p : IntersectionProductScaf_boundaryProductOver X j 1 ⟶ a3n_P1 :=
    Over.homMk (IntersectionProductScaf_boundaryProductChart X j 1) rfl ≫
      Over.homMk (a3n_p (a3n_T X)) pullback.condition.symm
  apply IntersectionProductScaf_parameter_section_infinity _ _ p
  · exact IntersectionProductScaf_boundaryTranslationSections_map X j 1
  · change a3n_p (a3n_T X) (IntersectionProductScaf_boundaryProductChart X j 1 w) ∉ _
    rw [hw, ← Scheme.Hom.comp_apply, a3k_ι_p]
    exact hx
#print axioms IntersectionProductScaf_boundary_translation_infinity

/-- Original endpoint specialization preserves every relative equation on the extended support. -/
theorem IntersectionProductScaf_boundary_endpoint_equation
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ) (r : Fin 2)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T (a3h_PnO n)).left) (hy : y ∈ a3h_U (a3h_PnO n))
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)) (d : ℕ) (hF : F.IsHomogeneous d)
    (hyF : F ∈ (a3m_lineCharts (a3m_projCharts n) (a3m_Pn_hov n)).prime
      (a3h_pt (a3h_PnO n) y hy))
    (c : ℂ) (x : (a3n_T X).left)
    (w : (IntersectionProductScaf_boundaryProductOver X j r).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j r w = a3k_ι X c x)
    (hs : IntersectionProductScaf_boundaryProductChart X j r w ∈
      ((ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left y).map
        (IntersectionProductScaf_familyInclusion (a3n_T X) M).left).support) :
    eval₂Hom (IntersectionProductScaf_complexScalars (IntersectionProductScaf_boundaryProductOver X j r))
      (fun k => IntersectionProductScaf_boundaryPencilSections X j r a M (MvPolynomial.X k))
      (MvPolynomial.map (Polynomial.evalRingHom c) F) ∈
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal := by
  have he := (IntersectionProductScaf_globalSection_mem_prime _ w _).mpr
    (IntersectionProductScaf_boundaryRelativeSections_extended_support X M j r a hfin y hy F d hF hyF w hs)
  exact (IntersectionProductScaf_relative_equation_specialization _ _ _ _ c
    (IntersectionProductScaf_boundary_original_scalar X j r c x w hw) F).mp he
#print axioms IntersectionProductScaf_boundary_endpoint_equation

/-- Double charts cover every point with the specified translation parameter chart. -/
theorem IntersectionProductScaf_boundaryProductChart_covers_parameter
    (r : Fin 2) (w : (a3n_T (a3n_T X)).left)
    (hw : (a3n_q (a3n_T X)).left w ∈ a3h_U X)
    (hr : a3n_h (a3n_T X) w ∈ Set.range (g3c_chartι 1 r)) :
    ∃ j, w ∈ Set.range (IntersectionProductScaf_boundaryProductChart X j r) := by
  obtain ⟨j, p, hp⟩ := a3m_U_cover (a3s_CX X)
    ((a3h_e X).hom ((a3n_q (a3n_T X)).left w))
    ((a3h_mem_U_iff X _).mp hw)
  obtain ⟨q, hq⟩ := hr
  have hf : (a3h_e (a3n_T X)).hom w ∈ Set.range
      (a3m_prodChart (a3m_Tκ (a3s_CX X) j ≫ (a3h_e X).inv) (g3c_chartι 1 r)) := by
    rw [a3m_range_prodChart]
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rw [a3h_e_fst_apply]
      refine ⟨p, ?_⟩
      rw [Scheme.Hom.comp_apply, hp]
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun f : (a3n_T X).left ⟶ (a3n_T X).left =>
          f ((a3n_q (a3n_T X)).left w)) (a3h_e X).hom_inv_id)
    · rw [a3h_e_snd_apply]
      exact ⟨q, hq⟩
  obtain ⟨z, hz⟩ := hf
  refine ⟨j, z, ?_⟩
  change (a3h_e (a3n_T X)).inv
    (a3m_prodChart (a3m_Tκ (a3s_CX X) j ≫ (a3h_e X).inv) (g3c_chartι 1 r) z) = w
  rw [hz]
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun f : (a3n_T (a3n_T X)).left ⟶ (a3n_T (a3n_T X)).left => f w)
      (a3h_e (a3n_T X)).hom_inv_id)
#print axioms IntersectionProductScaf_boundaryProductChart_covers_parameter

end BoundarySpecialization

section NormalizedBoundaryEquations
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Ring.toIntAlgebra AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
  (Z : Over (Spec ↧ℂ)) (j : Fin (a3s_N X + 1))
  (ξ : Z.left ⟶ Spec ((a3s_CX X).T j))
  (hξ : ξ ≫ (a3s_CX X).κ j ≫ X.hom = Z.hom)


/-- Matrices with equal residue entries impose the same polynomial equations. -/
theorem IntersectionProductScaf_matrixSections_mod_ideal
    {σ R B : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing B]
    (P : Ideal B) (A D : Matrix σ σ B) (f : MvPolynomial σ R →+* B)
    (h : (Ideal.Quotient.mk P).mapMatrix A = (Ideal.Quotient.mk P).mapMatrix D)
    (F : MvPolynomial σ R) :
    IntersectionProductScaf_matrixSections A f F ∈ P ↔
      IntersectionProductScaf_matrixSections D f F ∈ P := by
  have he : (Ideal.Quotient.mk P).comp (IntersectionProductScaf_matrixSections A f) =
      (Ideal.Quotient.mk P).comp (IntersectionProductScaf_matrixSections D f) := by
    rw [IntersectionProductScaf_matrixSections_map, IntersectionProductScaf_matrixSections_map, h]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (fun z => z = 0) (RingHom.congr_fun he F))
#print axioms IntersectionProductScaf_matrixSections_mod_ideal

/-- A scalar parameter equation specializes the entries of the finite matrix pencil. -/
theorem IntersectionProductScaf_pencil_matrix_mod_scalar
    {σ B : Type} [Fintype σ] [DecidableEq σ] [CommRing B]
    (P : Ideal B) (β : ℂ →+* B) (u : B) (t : ℂ)
    (hu : u - β t ∈ P) (A : Matrix σ σ ℂ) :
    (Ideal.Quotient.mk P).mapMatrix ((1 - u) • 1 + u • β.mapMatrix A) =
      (Ideal.Quotient.mk P).mapMatrix (β.mapMatrix ((1 - t) • 1 + t • A)) := by
  have he : Ideal.Quotient.mk P u = Ideal.Quotient.mk P (β t) := Ideal.Quotient.eq.mpr hu
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, map_sub, map_one, he]
  by_cases h : i = k <;> simp [Matrix.one_apply, h, he]
#print axioms IntersectionProductScaf_pencil_matrix_mod_scalar

/-- A vanishing reciprocal parameter specializes the regular matrix to its leading term. -/
theorem IntersectionProductScaf_pencil_matrix_mod_infinity
    {σ B : Type} [Fintype σ] [DecidableEq σ] [CommRing B]
    (P : Ideal B) (β : ℂ →+* B) (u : B) (hu : u ∈ P) (A : Matrix σ σ ℂ) :
    (Ideal.Quotient.mk P).mapMatrix ((u - 1) • 1 + β.mapMatrix A) =
      (Ideal.Quotient.mk P).mapMatrix (β.mapMatrix (A - 1)) := by
  have he : Ideal.Quotient.mk P u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one, he]
  by_cases h : i = k <;> simp [Matrix.one_apply, h, he] <;> ring
#print axioms IntersectionProductScaf_pencil_matrix_mod_infinity

include hξ in
/-- Normalized chart constants are the scalar sections of their domain. -/
theorem IntersectionProductScaf_normalized_chart_scalar (c : ℂ) :
    ξ.appTop ((Scheme.ΓSpecIso ((a3s_CX X).T j)).inv ((a3s_CX X).θ j (C c))) =
      IntersectionProductScaf_complexScalars Z c := by
  change _ = Z.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  rw [← hξ, a3h_κ_hom, a3m_appTop_comp_SpecMap]
  rfl
#print axioms IntersectionProductScaf_normalized_chart_scalar

include hξ in
/-- Complex projection sections on a normalized chart are linear coordinate substitution. -/
theorem IntersectionProductScaf_normalized_projection_sections {n : ℕ}
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ) :
    eval₂Hom (IntersectionProductScaf_complexScalars Z)
      (fun k => ξ.appTop (a3h_sect X (a3r_mat a) j (MvPolynomial.X k))) =
    ξ.appTop.hom.comp ((Scheme.ΓSpecIso ((a3s_CX X).T j)).inv.hom.comp
      (((a3s_CX X).θ j).comp (a3r_lin (a3r_mat a)).toRingHom)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa using (IntersectionProductScaf_normalized_chart_scalar X Z j ξ hξ c).symm
  · intro k
    simp [a3h_sect, a3h_sub_X, a3r_lin_X]
#print axioms IntersectionProductScaf_normalized_projection_sections

include hξ in
/-- Residue matrix equations in normalized sections give equations in the spatial cone prime. -/
theorem IntersectionProductScaf_normalized_matrix_equation {n : ℕ}
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(Z.left, ⊤))
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (w : Z.left)
    (hA : (Ideal.Quotient.mk (Z.left.toSpecΓ w).asIdeal).mapMatrix A =
      (Ideal.Quotient.mk (Z.left.toSpecΓ w).asIdeal).mapMatrix
        ((IntersectionProductScaf_complexScalars Z).mapMatrix D))
    (F : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ) (hF : F.IsHomogeneous d)
    (he : eval₂Hom (IntersectionProductScaf_complexScalars Z)
      (fun k => IntersectionProductScaf_matrixSections A
        (ξ.appTop.hom.comp (a3h_sect X (a3r_mat a) j)) (MvPolynomial.X k)) F ∈
          (Z.left.toSpecΓ w).asIdeal) :
    a3r_lin (a3r_mat a) (a3r_lin D F) ∈ (a3s_CX X).prime ((a3s_CX X).κ j (ξ w)) := by
  let f : MvPolynomial (Fin (n + 1)) ℂ →+* Γ(Z.left, ⊤) :=
    eval₂Hom (IntersectionProductScaf_complexScalars Z)
      (fun k => ξ.appTop (a3h_sect X (a3r_mat a) j (MvPolynomial.X k)))
  have heq := RingHom.congr_fun (IntersectionProductScaf_matrixSections_complexify
    (IntersectionProductScaf_complexScalars Z) A (ξ.appTop.hom.comp (a3h_sect X (a3r_mat a) j))) F
  have he0 : IntersectionProductScaf_matrixSections A f F ∈ (Z.left.toSpecΓ w).asIdeal :=
    (congrArg (fun b => b ∈ (Z.left.toSpecΓ w).asIdeal) heq).mp he
  have he' := (IntersectionProductScaf_matrixSections_mod_ideal _ A _ f hA F).mp he0
  have hf : f.comp C = IntersectionProductScaf_complexScalars Z := by
    ext c
    simp [f]
  rw [← hf] at he'
  erw [IntersectionProductScaf_matrixSections_constant D f] at he'
  have hn := IntersectionProductScaf_normalized_projection_sections X Z j ξ hξ a
  change f = _ at hn
  erw [hn] at he'
  apply (IntersectionProductScaf_chart_equation_germ (a3s_CX X) j ξ w _ d
    (a3h_lin_isHomogeneous (a3r_mat a) (a3h_lin_isHomogeneous D hF))).mpr
  exact (IntersectionProductScaf_globalSection_mem_prime _ w _).mp he'
#print axioms IntersectionProductScaf_normalized_matrix_equation

/-- Specialized support equations lie in the spatial cone prime after the residue matrix substitution. -/
theorem IntersectionProductScaf_boundary_spatial_equation
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ) (r : Fin 2)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T (a3h_PnO n)).left) (hy : y ∈ a3h_U (a3h_PnO n))
    (F : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)) (d : ℕ) (hF : F.IsHomogeneous d)
    (hyF : F ∈ (a3m_lineCharts (a3m_projCharts n) (a3m_Pn_hov n)).prime
      (a3h_pt (a3h_PnO n) y hy))
    (c : ℂ) (x : (a3n_T X).left)
    (w : (IntersectionProductScaf_boundaryProductOver X j r).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j r w = a3k_ι X c x)
    (hs : IntersectionProductScaf_boundaryProductChart X j r w ∈
      ((ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left y).map
        (IntersectionProductScaf_familyInclusion (a3n_T X) M).left).support)
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hD : (Ideal.Quotient.mk
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal).mapMatrix
        (IntersectionProductScaf_boundaryPencilMatrix X j r M) =
      (Ideal.Quotient.mk
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal).mapMatrix
        ((IntersectionProductScaf_complexScalars
          (IntersectionProductScaf_boundaryProductOver X j r)).mapMatrix D)) :
    a3r_lin (a3r_mat a) (a3r_lin D (MvPolynomial.map (Polynomial.evalRingHom c) F)) ∈
      (a3s_CX X).prime ((a3n_q X).left x) := by
  have hξ : IntersectionProductScaf_boundarySpatialChart X j r ≫ (a3s_CX X).κ j ≫ X.hom =
      (IntersectionProductScaf_boundaryProductOver X j r).hom := by
    rw [← Category.assoc, IntersectionProductScaf_boundarySpatialChart_projection]
    rfl
  have he := IntersectionProductScaf_normalized_matrix_equation X
    (IntersectionProductScaf_boundaryProductOver X j r) j
    (IntersectionProductScaf_boundarySpatialChart X j r) hξ a _ D w hD
    _ d (hF.map (Polynomial.evalRingHom c))
    (IntersectionProductScaf_boundary_endpoint_equation X j M r a hfin y hy F d hF hyF c x w hw hs)
  have hp : (a3s_CX X).κ j (IntersectionProductScaf_boundarySpatialChart X j r w) =
      (a3n_q X).left x := by
    have hp := congrArg (fun f => f w) (IntersectionProductScaf_boundarySpatialChart_projection X j r)
    simp only [Scheme.Hom.comp_apply] at hp
    erw [hw] at hp
    rw [← Scheme.Hom.comp_apply (a3k_ι X c), a3k_ι_q, Scheme.Hom.comp_apply,
      a3n_q_σ_apply] at hp
    exact hp
  rwa [hp] at he
#print axioms IntersectionProductScaf_boundary_spatial_equation

end NormalizedBoundaryEquations

section EndpointConeTransport
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Ring.toIntAlgebra AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A nonzero original-fibre coefficient lies on the extended square support. -/
theorem IntersectionProductScaf_originalFibre_support
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (c : ℂ) (x : (a3n_T X).left)
    (hx : IntersectionProductScaf_originalFibreCycle M a hfin y c x ≠ 0) :
    a3k_ι X c x ∈ (IntersectionProductScaf_squarePrimeIdeal M a hfin y).support := by
  let I := (IntersectionProductScaf_squarePrimeIdeal M a hfin y).comap (a3k_ι X c)
  have : IsLocallyNoetherian (a3n_T X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  have hx' : a2g_fundCycle I.subschemeι x ≠ 0 := by
    change (_ : ℚ) * a2g_fundCycle I.subschemeι x ≠ 0 at hx
    exact (mul_ne_zero_iff.mp hx).2
  have hr : x ∈ Set.range I.subschemeι := by
    by_contra h
    exact hx' (IntersectionProductScaf_fundCycle_apply_of_not_mem_range _
      (genericPoints.finite NoetherianSpace.finite_irreducibleComponents) x h)
  have hs := I.range_subschemeι.subset hr
  change x ∈ (I.support : Set (a3n_T X).left) at hs
  dsimp only [I] at hs
  rwa [Scheme.IdealSheafData.support_comap] at hs
#print axioms IntersectionProductScaf_originalFibre_support

/-- Exchanging polynomial coordinates commutes with scalar parameter evaluation. -/
theorem IntersectionProductScaf_relative_coordinate_eval {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : Polynomial (MvPolynomial σ ℂ)) (c : ℂ) :
    MvPolynomial.map (Polynomial.evalRingHom c) (a3m_eq σ F) =
      Polynomial.eval (MvPolynomial.C c) F := by
  have he : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by
    ext z
    simp
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [a3m_eq_C, a3m_eq_X, MvPolynomial.map_map, he, MvPolynomial.map_id]
#print axioms IntersectionProductScaf_relative_coordinate_eval

/-- Homogeneous relative equations suffice for inclusion of the specialized polynomial cone. -/
theorem IntersectionProductScaf_specialized_cone_le {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (I : Ideal (MvPolynomial σ (Polynomial ℂ)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ (Polynomial ℂ)))
    (Q : Ideal (MvPolynomial τ ℂ)) (f : MvPolynomial σ ℂ →+* MvPolynomial τ ℂ)
    (c : ℂ)
    (h : ∀ F d, F.IsHomogeneous d → F ∈ I →
      f (MvPolynomial.map (Polynomial.evalRingHom c) F) ∈ Q) :
    (I.comap (a3m_eq σ).toRingHom).map (Polynomial.evalRingHom (MvPolynomial.C c)) ≤
      Q.comap f := by
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  change f (Polynomial.eval (MvPolynomial.C c) F) ∈ Q
  rw [← IntersectionProductScaf_relative_coordinate_eval]
  change a3m_eq σ F ∈ I at hF
  rw [← MvPolynomial.sum_homogeneousComponent (a3m_eq σ F), map_sum, map_sum]
  apply Ideal.sum_mem
  intro d hd
  exact h _ d (MvPolynomial.homogeneousComponent_isHomogeneous d _)
    (MvPolynomial.homogeneousComponent_mem_of_mem hI hF d)
#print axioms IntersectionProductScaf_specialized_cone_le

/-- The projected polynomial cone is the relative homogeneous prime in exchanged coordinates. -/
theorem IntersectionProductScaf_projected_polynomial_cone
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X) :
    (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
      (a3h_eqT (Fin (n + 1))).symm.toRingHom) =
    ((a3m_lineCharts (a3m_projCharts n) (a3m_Pn_hov n)).prime
      (a3h_pt (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y)
        (IntersectionProductScaf_product_projection_mem_U _ y hy))).comap
          (a3m_eq (Fin (n + 1))).toRingHom := by
  erw [← IntersectionProductScaf_product_projection_cone_prime X a hfin y hy]
  ext F
  change a3m_eq _ (a3h_eqT _ ((a3h_eqT _).symm F)) ∈
    ((a3m_lineCharts (a3m_projCharts n) (a3m_Pn_hov n)).prime
      (a3h_pt (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y)
        (IntersectionProductScaf_product_projection_mem_U _ y hy))) ↔ _
  simp only [AlgEquiv.apply_symm_apply]
  rfl
#print axioms IntersectionProductScaf_projected_polynomial_cone

/-- The extended square support imposes the specialized projected cone on each residue matrix chart. -/
theorem IntersectionProductScaf_boundary_cone_inclusion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X) (c : ℂ) (x : (a3n_T X).left)
    (j : Fin (a3s_N X + 1)) (r : Fin 2)
    (w : (IntersectionProductScaf_boundaryProductOver X j r).left)
    (hw : IntersectionProductScaf_boundaryProductChart X j r w = a3k_ι X c x)
    (hs : a3k_ι X c x ∈ (IntersectionProductScaf_squarePrimeIdeal M a hfin y).support)
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hD : (Ideal.Quotient.mk
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal).mapMatrix
        (IntersectionProductScaf_boundaryPencilMatrix X j r M) =
      (Ideal.Quotient.mk
        ((IntersectionProductScaf_boundaryProductOver X j r).left.toSpecΓ w).asIdeal).mapMatrix
        ((IntersectionProductScaf_complexScalars
          (IntersectionProductScaf_boundaryProductOver X j r)).mapMatrix D)) :
    ((((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
      (a3h_eqT (Fin (n + 1))).symm.toRingHom).map
        (Polynomial.evalRingHom (MvPolynomial.C c))) ≤
      (((a3s_CX X).prime ((a3n_q X).left x)).comap (a3r_lin (a3r_mat a))).comap
        (a3r_lin D).toRingHom := by
  rw [IntersectionProductScaf_projected_polynomial_cone X a hfin y hy]
  erw [Ideal.comap_comap]
  apply IntersectionProductScaf_specialized_cone_le _
    ((a3m_lineCharts (a3m_projCharts n) (a3m_Pn_hov n)).isHomogeneous_prime _) _ _ c
  intro F d hF hyF
  exact IntersectionProductScaf_boundary_spatial_equation X j M r a hfin _
    (IntersectionProductScaf_product_projection_mem_U _ y hy) F d hF hyF c x w hw
    (by simpa only [hw, IntersectionProductScaf_squarePrimeIdeal] using hs) D hD
#print axioms IntersectionProductScaf_boundary_cone_inclusion

end EndpointConeTransport

/-- An invertible endpoint substitution retains the strict specialization dimension bound. -/
theorem IntersectionProductScaf_endpoint_invertible_dimension {n : ℕ}
    (J : Ideal (Polynomial (MvPolynomial (Fin (n + 1)) ℂ))) [J.IsPrime]
    (c : ℂ) (hc : Polynomial.X - Polynomial.C (MvPolynomial.C c) ∉ J)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : IsUnit A.det)
    (Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.map (Polynomial.evalRingHom (MvPolynomial.C c)) ≤ Q.comap (a3r_lin A).toRingHom) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) + 1 ≤
      ringKrullDim (Polynomial (MvPolynomial (Fin (n + 1)) ℂ) ⧸ J) := by
  have hd := IntersectionProductScaf_parameter_specialization_dimension J (MvPolynomial.C c) hc
    (Q.comap (a3r_lin A).toRingHom) (Ideal.map_le_iff_le_comap.mp hJ)
  exact (add_le_add
    (IntersectionProductScaf_invertible_substitution_quotient_dimension A hA
      (Q.comap (a3r_lin A).toRingHom) Q le_rfl) le_rfl).trans hd
#print axioms IntersectionProductScaf_endpoint_invertible_dimension
/-- At infinity, general translation pencils retain the strict endpoint dimension bound. -/
theorem IntersectionProductScaf_generic_endpoint_leading_dimension {n : ℕ}
    (J : Ideal (Polynomial (MvPolynomial (Fin (n + 1)) ℂ))) [J.IsPrime]
    (c : ℂ) (hc : Polynomial.X - Polynomial.C (MvPolynomial.C c) ∉ J) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
        J.map (Polynomial.evalRingHom (MvPolynomial.C c)) ≤ Q.comap
          (a3r_lin (Matrix.of (fun i j => M (i, j)) - 1)).toRingHom →
        ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) + 1 ≤
          ringKrullDim (Polynomial (MvPolynomial (Fin (n + 1)) ℂ) ⧸ J)} := by
  refine IntersectionProductScaf_generic_pencil_leading_matrix.mono ?_
  intro M hM Q hQ
  exact IntersectionProductScaf_endpoint_invertible_dimension J c hc _ hM Q hQ
#print axioms IntersectionProductScaf_generic_endpoint_leading_dimension
/-- Leading pencil equations force a strict height bound on actual spatial scheme points. -/
theorem IntersectionProductScaf_generic_endpoint_leading_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X)
    (hdom : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ x : X.left,
        let J := (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
          (a3h_eqT (Fin (n + 1))).symm.toRingHom)
        let A := Matrix.of (fun i j => M (i, j)) -
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        J.map (Polynomial.evalRingHom (MvPolynomial.C c)) ≤
          (((a3s_CX X).prime x).comap (a3r_lin (a3r_mat a))).comap
            (a3r_lin A).toRingHom → height x < height y} := by
  let J := (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
    (a3h_eqT (Fin (n + 1))).symm.toRingHom)
  have : J.IsPrime := Ideal.IsPrime.comap _
  have hdJ := IntersectionProductScaf_projected_affineCone_dimension X a hfin y hy
  obtain ⟨_, my, hmy, _⟩ := a1d_height_eq_trdeg (X := a3n_T X) y
  refine (IntersectionProductScaf_generic_endpoint_leading_dimension J c
    (IntersectionProductScaf_projected_affineCone_endpoint_not_mem X a y hy hdom c hc)).mono ?_
  intro M hM x J' A heq
  let Q := ((a3s_CX X).prime x).comap (a3r_lin (a3r_mat a))
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hb := hM Q heq
  have hx : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) =
      (height x : WithBot ℕ∞) + 1 := by
    rw [← a3r_dim_eq_of_finite (a3s_IX X) (a3r_mat a) hfin
      ((a3s_CX X).prime x) (a3s_IX_le X x)]
    exact (a3s_height_add_one X x).symm
  rw [hx, hdJ] at hb
  obtain ⟨_, mx, hmx, _⟩ := a1d_height_eq_trdeg (X := X) x
  rw [hmx, hmy] at hb ⊢
  have hb' : mx + 1 + 1 ≤ my + 1 := by exact_mod_cast hb
  exact_mod_cast (show mx < my by omega)
#print axioms IntersectionProductScaf_generic_endpoint_leading_height

/-- A point dominating the complex parameter line has positive height. -/
theorem IntersectionProductScaf_one_le_height_of_parameter_generic
    (X : Over (Spec ↧ℂ)) [IsProper X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1)) :
    1 ≤ height y := by
  apply Order.one_le_iff_ne_zero.mpr
  intro hz
  have : IsProper (a3n_p X) := inferInstanceAs (IsProper (CategoryTheory.Limits.pullback.snd X.hom a3n_P1.hom))
  have h := (a3n_p X).isClosedMap {y} (a3n_isClosed_of_height_eq_zero y hz)
  rw [Set.image_singleton, hy] at h
  have hd := a3n_height_eq_zero_of_isClosed _ h
  rw [a3n_height_genericPoint_P1] at hd
  exact one_ne_zero hd
#print axioms IntersectionProductScaf_one_le_height_of_parameter_generic
/-- In matching dimension, the original-fibre identity is equivalent to vanishing outside the family open. -/
theorem IntersectionProductScaf_originalFibre_projected_input_iff
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : height (genericPoint X.left) = n)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    IntersectionProductScaf_originalFibreCycle M a hfin y c =
      IntersectionProductScaf_theta₀ X hfin M
        (a1p_pushforward (a3h_πO X hfin).left
          (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
            (a3n_σ X c)).subschemeι))) ↔
      ∀ x, x ∉ Set.range (IntersectionProductScaf_familyInclusion X M).left →
        IntersectionProductScaf_originalFibreCycle M a hfin y c x = 0 := by
  have := IntersectionProductScaf_projection_flat X hfin hn
  have := IntersectionProductScaf_familyMap₀_flat_of_projection X hfin M
  rw [IntersectionProductScaf_projected_input_line_fibre X M a hfin y hy c hc]
  change _ = a3m_smul _ (a1p_pushforward (IntersectionProductScaf_familyInclusion X M).left
    (ccm3_flatPullback (IntersectionProductScaf_familyMap₀ X hfin M).left _)) ↔ _
  rw [IntersectionProductScaf_flatPullback_fundCycle,
    ← a3k_pushforward_smul]
  exact IntersectionProductScaf_originalFibre_eq_open_extension_iff X M a hfin y c
#print axioms IntersectionProductScaf_originalFibre_projected_input_iff

section EndpointFibreIdentification
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Ring.toIntAlgebra AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For general matrices, endpoint support outside the translation open has smaller height. -/
theorem IntersectionProductScaf_generic_endpoint_boundary_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X)
    (hdom : a3n_h X y = genericPoint (g3c_P 1)) (hdim : 1 ≤ height y)
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ x : (a3n_T X).left,
        x ∉ Set.range (IntersectionProductScaf_familyInclusion X M).left →
        a3k_ι X c x ∈ (IntersectionProductScaf_squarePrimeIdeal M a hfin y).support →
        height x < height y} := by
  classical
  refine ((IntersectionProductScaf_generic_endpoint_pencil_height X a hfin y hy hdom hdim c hc).inter
    (IntersectionProductScaf_generic_endpoint_leading_height X a hfin y hy hdom c hc)).mono ?_
  rintro M ⟨hfinite, hinfty⟩ x hx hs
  rw [IntersectionProductScaf_height_of_family_boundary X M x hx]
  have ho : (a3n_q (a3n_T X)).left (a3k_ι X c x) ∈ a3h_U X := by
    rw [← Scheme.Hom.comp_apply, a3k_ι_q, Scheme.Hom.comp_apply]
    rcases hc with rfl | rfl
    · exact a3h_σ0_mem_U X _
    · exact a3h_σ1_mem_U X _
  by_cases hxU : x ∈ a3h_U X
  · obtain ⟨t, ht, _⟩ := IntersectionProductScaf_affine_boundary_section X M x hxU hx
    obtain ⟨j, w, hw⟩ := IntersectionProductScaf_boundaryProductChart_covers_parameter X 0
      (a3k_ι X c x) ho (by rw [a3k_h_ι]; exact (a3h_mem_U_iff' X x).mp hxU)
    apply hfinite t ((a3n_q X).left x)
    apply IntersectionProductScaf_boundary_cone_inclusion X M a hfin y hy c x j 0 w hw hs
    have ht' : a3n_p X x = a3n_pt t a3n_o := by
      rw [ht, ← Scheme.Hom.comp_apply, a3n_σ_p, Scheme.Hom.comp_apply]
      exact congrArg (a3n_pt t) (Subsingleton.elim _ _)
    simpa only [IntersectionProductScaf_boundaryPencilMatrix, ite_true, show (0 : Fin 2).rev = 1 from rfl, a3m_t₁, a3r_mat] using
      IntersectionProductScaf_pencil_matrix_mod_scalar _ _ _ t
        (IntersectionProductScaf_boundary_translation_scalar X j c t x w hw ht') (a3r_mat M)
  · have hr : a3n_h (a3n_T X) (a3k_ι X c x) ∈ Set.range (g3c_chartι 1 1) := by
      rw [a3k_h_ι]
      obtain ⟨r, q, hq⟩ := g3c_chartι_covers 1 (a3n_h X x)
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl
      · exact False.elim (hxU ((a3h_mem_U_iff' X x).mpr ⟨q, hq⟩))
      · exact ⟨q, hq⟩
    obtain ⟨j, w, hw⟩ := IntersectionProductScaf_boundaryProductChart_covers_parameter X 1
      (a3k_ι X c x) ho hr
    apply hinfty ((a3n_q X).left x)
    apply IntersectionProductScaf_boundary_cone_inclusion X M a hfin y hy c x j 1 w hw hs
    have ht' : a3n_p X x ∉ Set.range (a3m_Pnκ 1 0) := hxU
    simpa only [IntersectionProductScaf_boundaryPencilMatrix, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, show (1 : Fin 2).rev = 0 from rfl, a3r_mat] using IntersectionProductScaf_pencil_matrix_mod_infinity _ _ _
        (IntersectionProductScaf_boundary_translation_infinity X j c x w hw ht') (a3r_mat M)
#print axioms IntersectionProductScaf_generic_endpoint_boundary_height

/-- Endpoint boundary support vanishing identifies the original fibre with the projected input family. -/
theorem IntersectionProductScaf_originalFibre_projected_input_of_dimension
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            ∀ c : ℂ, (c = 0 ∨ c = 1) →
              IntersectionProductScaf_originalFibreCycle M a hfin y c =
                IntersectionProductScaf_theta₀ X hfin M
                  (a1p_pushforward (a3h_πO X hfin).left
                    (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
                      (a3n_σ X c)).subschemeι)))}} := by
  classical
  refine (IntersectionProductScaf_originalFibre_coefficient_height X S hn).mono ?_
  intro a ha hfin
  let T := S.filter fun y => a3n_h X y = genericPoint (g3c_P 1) ∧
    a3n_p X y = genericPoint (a3m_Pn 1)
  have H := a3r_generic_iInter T.attach _ fun y _ =>
    (IntersectionProductScaf_generic_endpoint_boundary_height X a hfin y.1
      (IntersectionProductScaf_parameter_generic_mem_U X y.1 (Finset.mem_filter.mp y.2).2.1)
      (Finset.mem_filter.mp y.2).2.1
      (IntersectionProductScaf_one_le_height_of_parameter_generic X y.1 (Finset.mem_filter.mp y.2).2.2)
      0 (Or.inl rfl)).inter
    (IntersectionProductScaf_generic_endpoint_boundary_height X a hfin y.1
      (IntersectionProductScaf_parameter_generic_mem_U X y.1 (Finset.mem_filter.mp y.2).2.1)
      (Finset.mem_filter.mp y.2).2.1
      (IntersectionProductScaf_one_le_height_of_parameter_generic X y.1 (Finset.mem_filter.mp y.2).2.2)
      1 (Or.inr rfl))
  refine ((ha hfin).inter H).mono ?_
  rintro M ⟨hcoeff, hbound⟩ y hy hdom c hc
  by_cases hp : a3n_p X y = genericPoint (a3m_Pn 1)
  · apply (IntersectionProductScaf_originalFibre_projected_input_iff X M a hfin hn y hdom c hc).mpr
    intro x hx
    by_contra hne
    have hh := hcoeff y hy hdom c hc x hne
    have hs := IntersectionProductScaf_originalFibre_support X M a hfin y c x hne
    have hb := hbound ⟨y, Finset.mem_filter.mpr ⟨hy, hdom, hp⟩⟩ (Finset.mem_attach _ _)
    have hl : height x < height y := by
      rcases hc with rfl | rfl
      · exact hb.1 x hx hs
      · exact hb.2 x hx hs
    exact (ne_of_lt hl) hh
  · exact IntersectionProductScaf_originalFibre_projected_input_of_parameter X M a hfin y hdom hp c hc
#print axioms IntersectionProductScaf_originalFibre_projected_input_of_dimension

end EndpointFibreIdentification

/-- Each original fibre is the line family of the projected input fibre, including its degree. -/
theorem IntersectionProductScaf_originalFibre_projected_input
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            ∀ c : ℂ, (c = 0 ∨ c = 1) →
              IntersectionProductScaf_originalFibreCycle M a hfin y c =
                IntersectionProductScaf_theta₀ X hfin M
                  (a1p_pushforward (a3h_πO X hfin).left
                    (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
                      (a3n_σ X c)).subschemeι)))}} := by
  exact IntersectionProductScaf_originalFibre_projected_input_of_dimension X S hn
#print axioms IntersectionProductScaf_originalFibre_projected_input

/-- The original endpoint 0 intersection has the fibre multiplicities. -/
theorem IntersectionProductScaf_t_face_zero_fibre
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            a1p_pushforward (a3k_ρ X)
              (a3i_intersect (a3n_T (a3n_T X)).left
                ((IntersectionProductScaf_data M a hfin).Θ₁
                  (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                    (Function.locallyFinsuppWithin.single y 1)))
                (Function.locallyFinsuppWithin.single (a3k_E X 0) 1)) =
              IntersectionProductScaf_originalFibreCycle M a hfin y 0}} := by
  refine (IntersectionProductScaf_originalFibre_component_expansion S hn).mono ?_
  intro a ha hfin
  refine (ha hfin).mono ?_
  intro M hM y hy hdom
  exact (IntersectionProductScaf_squareFamily_original_fibres X hn M a hfin y hdom
    0 (Or.inl rfl)).trans (hM y hy hdom 0 (Or.inl rfl)).symm

/-- The original endpoint 1 intersection has the fibre multiplicities. -/
theorem IntersectionProductScaf_t_face_one_fibre
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            a1p_pushforward (a3k_ρ X)
              (a3i_intersect (a3n_T (a3n_T X)).left
                ((IntersectionProductScaf_data M a hfin).Θ₁
                  (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                    (Function.locallyFinsuppWithin.single y 1)))
                (Function.locallyFinsuppWithin.single (a3k_E X 1) 1)) =
              IntersectionProductScaf_originalFibreCycle M a hfin y 1}} := by
  refine (IntersectionProductScaf_originalFibre_component_expansion S hn).mono ?_
  intro a ha hfin
  refine (ha hfin).mono ?_
  intro M hM y hy hdom
  exact (IntersectionProductScaf_squareFamily_original_fibres X hn M a hfin y hdom
    1 (Or.inr rfl)).trans (hM y hy hdom 1 (Or.inr rfl)).symm

/-- The two weighted original fibres give the translated input boundary. -/
theorem IntersectionProductScaf_t_face_input_fibres
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            a3m_smul (a3k_cycT X (a3n_σ X 0 (genericPoint X.left)))
              (IntersectionProductScaf_originalFibreCycle M a hfin y 0) + a3m_smul (a3k_cycT X (a3n_σ X 1
              (genericPoint X.left))) (IntersectionProductScaf_originalFibreCycle M a hfin y 1) =
              ((IntersectionProductScaf_data M a hfin).Θ₀ (a3k_bd (a3h_PnO n) (a1p_pushforward (a3h_G
              (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))))}} := by
  refine (IntersectionProductScaf_originalFibre_projected_input S hn).mono ?_
  intro a ha hfin
  refine (ha hfin).mono ?_
  intro M hM y hy hdom
  rw [hM y hy hdom 0 (Or.inl rfl), hM y hy hdom 1 (Or.inr rfl)]
  exact (IntersectionProductScaf_theta₀_boundary_fibres X M a hfin y hdom).symm

/-- The line family has the expected codimension along the cylinder. -/
theorem IntersectionProductScaf_good_cylinder_bound
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hn : height (genericPoint X.left) = n) :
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
              ∀ v, beta v ≠ 0 →
                ∀ z ∈ a3y_comps y' (a3n_b X v), a3n_p X z ∈ Set.range (a3m_Pnκ 1 0) →
                  coheight y' + coheight (a3n_b X v) ≤ coheight z + (0 : ℕ)}} := by
  exact IntersectionProductScaf_good_cylinder_bound_of_dimension beta S hn
#print axioms IntersectionProductScaf_good_cylinder_bound

/-- The line family has the expected codimension along the zero. -/
theorem IntersectionProductScaf_good_zero_bound
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hn : height (genericPoint X.left) = n) :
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
              ∀ v, beta v ≠ 0 →
                ∀ z ∈ a3y_comps y' (a3n_σ X 0 v),
                  coheight y' + coheight (a3n_σ X 0 v) ≤ coheight z + (0 : ℕ)}} := by
  exact IntersectionProductScaf_good_zero_bound_of_dimension beta S hn
#print axioms IntersectionProductScaf_good_zero_bound

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The line family has the expected codimension along the one. -/
theorem IntersectionProductScaf_good_one_bound
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hn : height (genericPoint X.left) = n) :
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
              ∀ v, beta v ≠ 0 →
                ∀ z ∈ a3y_comps y' (a3n_σ X 1 v),
                  coheight y' + coheight (a3n_σ X 1 v) ≤ coheight z + (0 : ℕ)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  have hG := a3r_generic_iInter (IntersectionProductScaf_pieceBetaSupport beta S) _
    (fun p _ => IntersectionProductScaf_generic_one_specialization_bound X hfin hn p.1 p.2)
  refine (IntersectionProductScaf_generic_det.inter hG).mono ?_
  rintro M ⟨hM, hG⟩ D hD _ w hw _ v hv z hz
  simp only [Set.mem_setOf_eq] at hM
  have hdet : IsUnit (a3r_mat M).det := by convert hM using 1 <;> congr 1
  have hc : IsUnit ((IntersectionProductScaf_lineDet M).eval 1) := by
    rw [IntersectionProductScaf_lineDet_one]
    convert hdet using 1 <;> congr 1
  obtain ⟨hwz, hvz, -⟩ := a3y_comps_spec _ _ hz
  obtain ⟨x, rfl⟩ := a3n_mem_range_σ_of_specializes X 1 hvz
  have hDx := IntersectionProductScaf_theta₀_section_specializes X hfin M 1 hc D w hw x hwz
  have hvx : v ⤳ x := by
    have h := hvz.map (a3n_q X).left.continuous
    simpa only [a3n_q_σ_apply] using h
  have hb := hG (D, v) (IntersectionProductScaf_mem_pieceBetaSupport beta S D v hD hv)
    hdet x hDx hvx
  rw [IntersectionProductScaf_theta₀_push_single_coheight X a hfin M hn D w hw,
    a3n_coheight_σ, a3n_coheight_σ, Nat.cast_zero, add_zero, ← add_assoc]
  exact add_le_add hb le_rfl


#print axioms IntersectionProductScaf_good_one_bound

/-- The square-family morphism lifts generalizations. -/
theorem IntersectionProductScaf_face_generalizing
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine a3r_generic_univ.mono fun M _ => ?_
  exact IntersectionProductScaf_familyMap₁_generalizing X hfin M hn
#print axioms IntersectionProductScaf_face_generalizing

/-- Square-family components dominate the translation parameter. -/
theorem IntersectionProductScaf_face_dom_s
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ w, ((IntersectionProductScaf_data M a hfin).Θ₁
            (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) w ≠ 0 →
            a3n_h (a3n_T X) w = genericPoint (g3c_P 1)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine a3r_generic_univ.mono fun M _ y _ _ w hw => ?_
  exact IntersectionProductScaf_theta₁_push_single_dom_s X a hfin M hn y w hw
#print axioms IntersectionProductScaf_face_dom_s

/-- Translation endpoint divisors retain original-parameter domination. -/
theorem IntersectionProductScaf_face_s_dom_t
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ w, ((IntersectionProductScaf_data M a hfin).Θ₁
            (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) w ≠ 0 →
            ∀ hdoms : a3n_h (a3n_T X) w = genericPoint (g3c_P 1), ∀ d,
              a3o_cyc (a3n_T X) w hdoms d ≠ 0 →
                a3n_h X ((a3n_q (a3n_T X)).left d) = genericPoint (g3c_P 1)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine IntersectionProductScaf_generic_matrix.mono fun M hM y _ hy w hw hdoms d hd => ?_
  rw [IntersectionProductScaf_theta₁_push_single, a3m_smul_apply] at hw
  have hsingle := (mul_ne_zero_iff.mp hw).2
  have hz : a3n_h (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y) = genericPoint (g3c_P 1) := by
    rw [a3h_G_h_apply, hy]
  obtain ⟨D, hD, hD1, _⟩ := a3z_principalCycle_ne_zero (a3n_T (a3n_T X)).left w
    (a3o_φ (a3n_T X) w hdoms) (a3o_φ_ne_zero (a3n_T X) w hdoms) d hd
  have hcoh : coheight d = coheight w + 1 := by
    rw [← hD]
    exact (a3y_coheight_eq_one_iff (a3n_T (a3n_T X)) w D).mp hD1
  have hs : w ⤳ d := hD ▸ a3z_specializes_pt w D
  rcases a3o_cyc_supp (a3n_T X) w hdoms d hd with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact IntersectionProductScaf_theta₁_single_section_dom_t X hfin M hn _ hz w hsingle
      0 (by rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one) _ ⟨x, rfl⟩ hs hcoh
  · exact IntersectionProductScaf_theta₁_single_section_dom_t X hfin M hn _ hz w hsingle
      1 (by rw [IntersectionProductScaf_lineDet_one]; exact hM) _ ⟨x, rfl⟩ hs hcoh
#print axioms IntersectionProductScaf_face_s_dom_t



/-- Original-face components avoid the two translation endpoints. -/
theorem IntersectionProductScaf_face_t_corners
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ w, ((IntersectionProductScaf_data M a hfin).Θ₁
            (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) w ≠ 0 →
            ∀ c : ℂ, (c = 0 ∨ c = 1) → ∀ z ∈ a3y_comps w (a3k_E X c),
              a3n_h (a3n_T X) z ∉ a3m_Z0 ∧ a3n_h (a3n_T X) z ∉ a3m_Zinf}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine IntersectionProductScaf_generic_matrix.mono fun M hM y _ hy w hw c hc z hz => ?_
  have ht := IntersectionProductScaf_theta₁_dom_t_of_generalizing X hfin M
    (IntersectionProductScaf_familyMap₁_generalizing X hfin M hn) y hy w hw
  have hcoh := a3k_coheight_comps_E X w ht c hc hz
  have hs := (a3y_comps_spec _ _ hz).1
  have htd : (a3n_q (a3n_T X)).left z ∈ Set.range (a3n_σ X c) := by
    apply a3n_mem_range_σ_of_specializes X c
    exact (a3n_b_specializes_iff (a3n_T X) _ z).mp (a3y_comps_spec _ _ hz).2.1
  rw [IntersectionProductScaf_theta₁_push_single, a3m_smul_apply] at hw
  have hsingle := (mul_ne_zero_iff.mp hw).2
  have hy' : a3n_h (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y) = genericPoint (g3c_P 1) := by
    rw [a3h_G_h_apply, hy]
  constructor
  · intro hz0
    have hsec : z ∈ Set.range (a3n_σ (a3n_T X) 0) :=
      ⟨_, (a3n_eq_σ0 (a3n_T X) z hz0).symm⟩
    have hdom := IntersectionProductScaf_theta₁_single_section_dom_t X hfin M hn _ hy' w hsingle
      0 (by rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one) z hsec hs hcoh
    exact a3k_not_mem_range_σ X hdom c hc htd
  · intro hz1
    have hsec : z ∈ Set.range (a3n_σ (a3n_T X) 1) :=
      ⟨_, (a3n_eq_σ1 (a3n_T X) z hz1).symm⟩
    have hdom := IntersectionProductScaf_theta₁_single_section_dom_t X hfin M hn _ hy' w hsingle
      1 (by rw [IntersectionProductScaf_lineDet_one]; exact hM) z hsec hs hcoh
    exact a3k_not_mem_range_σ X hdom c hc htd
#print axioms IntersectionProductScaf_face_t_corners



/-- The translation boundary is the difference of its two fibre cycles. -/
theorem IntersectionProductScaf_components_boundary_fibres
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁ (a1p_pushforward (a3h_G (a3h_πO
              X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) = (IntersectionProductScaf_translationFibreCycle
              M a hfin y 0) - (IntersectionProductScaf_translationFibreCycle M a hfin y 1)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine a3r_generic_univ.mono fun M _ y _ _ => ?_
  rw [IntersectionProductScaf_squareFamily_boundary_weighted_fibres X hn M a hfin y,
    IntersectionProductScaf_parameter_zero_weight, IntersectionProductScaf_parameter_one_weight]
  ext x
  simp only [a3m_smul_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, one_mul, neg_one_mul, sub_eq_add_neg,
    Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply]
#print axioms IntersectionProductScaf_components_boundary_fibres

/-- An unramified spatial neighborhood gives an unramified stalk after adjoining the projective parameter. -/
theorem IntersectionProductScaf_product_stalk_unramified_of_neighborhood
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) (A : CommRingCat.{0})
    (j : Spec A ⟶ X.left) [IsOpenImmersion j] [FormallyUnramified (j ≫ f.left)]
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X)
    (hx : (a3n_q X).left y ∈ Set.range j) :
    ((a3h_G f).left.stalkMap y).hom.FormallyUnramified := by
  let U : Over (Spec ↧ℂ) := Over.mk (j ≫ X.hom)
  let jo : U ⟶ X := Over.homMk j rfl
  have : IsOpenImmersion jo.left := inferInstanceAs (IsOpenImmersion j)
  have : FormallyUnramified (jo ≫ f).left := inferInstanceAs (FormallyUnramified (j ≫ f.left))
  have : FormallyUnramified (a3h_G (jo ≫ f)).left := by
    rw [Over.whiskerRight_left]
    exact MorphismProperty.pullbackMap (P := @FormallyUnramified)
      (inferInstance : FormallyUnramified (jo ≫ f).left)
      (inferInstance : FormallyUnramified (𝟙 a3n_P1.left))
      (Over.w (jo ≫ f)).symm (Category.id_comp _).symm
  have : IsOpenImmersion (a3h_G jo).left := by
    rw [Over.whiskerRight_left]
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (inferInstance : IsOpenImmersion jo.left)
      (inferInstance : IsOpenImmersion (𝟙 a3n_P1.left))
      (Over.w jo).symm (Category.id_comp _).symm
  obtain ⟨q, hq⟩ : (a3h_e X).hom y ∈ Set.range (a3m_prodChart j (g3c_chartι 1 0)) := by
    rw [a3m_range_prodChart]
    change _ ∈ Set.range j ∧ _
    rw [a3h_e_fst_apply]
    exact ⟨hx, (a3h_mem_U_iff X y).mp hy⟩
  let u := (a3h_e U).inv (a3m_prodChart (𝟙 (Spec A)) (g3c_chartι 1 0) q)
  have hu : (a3h_G jo).left u = y := by
    apply (a3h_e X).hom.isOpenEmbedding.injective
    have hh := congrArg (fun m => m q)
      (IntersectionProductScaf_productMap_chart jo A (𝟙 (Spec A)))
    refine Eq.trans ?_ hq
    simp only [Category.id_comp, Scheme.Hom.comp_apply] at hh
    convert hh using 1
    rfl
  have he : (a3h_G jo).left ≫ (a3h_G f).left = (a3h_G (jo ≫ f)).left := by
    simp only [a3h_G, MonoidalCategory.comp_whiskerRight, Over.comp_left]
  have : FormallyUnramified ((a3h_G jo).left ≫ (a3h_G f).left) := by
    rw [he]
    infer_instance
  rw [← hu]
  exact IntersectionProductScaf_stalk_unramified_of_open_source
    (a3h_G jo).left (a3h_G f).left u (FormallyUnramified.stalkMap _ u)
#print axioms IntersectionProductScaf_product_stalk_unramified_of_neighborhood

/-- A general finite product projection is unramified at each selected point dominating the parameter. -/
theorem IntersectionProductScaf_generic_product_projection_stalk_unramified
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
          ((a3h_G (a3h_πO X hfin)).left.stalkMap y).hom.FormallyUnramified} := by
  have H := a3r_generic_iInter S _ fun y _ =>
    IntersectionProductScaf_generic_projection_unramified_neighborhood X hn ((a3n_q X).left y)
  refine H.mono ?_
  intro a ha hfin y hy hdom
  obtain ⟨A, j, hj, hx, hun⟩ := ha y hy hfin
  have : IsOpenImmersion j := hj
  have : FormallyUnramified (j ≫ (a3h_πO X hfin).left) := hun
  exact IntersectionProductScaf_product_stalk_unramified_of_neighborhood
    (a3h_πO X hfin) A j y (IntersectionProductScaf_parameter_generic_mem_U X y hdom) hx
#print axioms IntersectionProductScaf_generic_product_projection_stalk_unramified

/-- Away from the ambient generic point and whole constant fibres, a general projection has unit self coefficient. -/
theorem IntersectionProductScaf_zero_self_coefficient
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        ∀ M : Fin (n + 1) × Fin (n + 1) → ℂ,
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            coheight y ≠ 0 →
            (∀ c : ℂ, y ≠ a3n_σ X c (genericPoint X.left)) →
              IntersectionProductScaf_translationFibreCycle M a hfin y 0 y = 1} := by
  refine ((IntersectionProductScaf_generic_nonsection_projection_degree_one X S hn).inter
    (IntersectionProductScaf_generic_product_projection_stalk_unramified X S hn)).mono ?_
  intro a ha hfin M y hy hdom hc hsec
  exact IntersectionProductScaf_zero_self_of_degree_one_unramified X M a hfin hn y
    (ha.1 hfin y hy hdom hc hsec) (ha.2 hfin y hy hdom)

#print axioms IntersectionProductScaf_zero_self_coefficient

/-- Codimension-zero input points have excess zero against every comparison cycle. -/
theorem IntersectionProductScaf_excess_zero_of_coheight_zero
    (beta : AlgebraicCycle X.left ℚ) (y : (a3n_T X).left) (hy : coheight y = 0) :
    a3k_ExcessLE X beta y 0 := by
  intro v hv
  have hbound (w z : (a3n_T X).left) (hz : z ∈ a3y_comps y w) :
      coheight y + coheight w ≤ coheight z + (0 : ℕ) := by
    rw [hy, zero_add, Nat.cast_zero, add_zero]
    exact a3k_coheight_le_of_specializes X (a3y_comps_spec _ _ hz).2.1
  exact ⟨fun z hz _ => hbound _ z hz, fun z hz => hbound _ z hz,
    fun z hz => hbound _ z hz⟩
#print axioms IntersectionProductScaf_excess_zero_of_coheight_zero

/-- Nonresidual zero-fibre coefficients either have excess zero or cancel the input coefficient. -/
theorem IntersectionProductScaf_components_zero_residual
    (beta : AlgebraicCycle X.left ℚ)
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ y',
            a3n_h X y' = genericPoint (g3c_P 1) → ¬ a3h_Residual X a y y' →
              a3k_ExcessLE X beta y' 0 ∨
              ((Function.locallyFinsuppWithin.single y 1 : AlgebraicCycle (a3n_T X).left ℚ) -
                IntersectionProductScaf_translationFibreCycle M a hfin y 0) y' = 0}} := by
  refine (IntersectionProductScaf_zero_self_coefficient (X := X) S hn).mono ?_
  intro a ha hfin
  refine a3r_generic_univ.mono ?_
  intro M _ y hy hdom y' hdom' hres
  by_cases he : y' = y
  · subst y'
    by_cases hh : coheight y = 0
    · exact Or.inl (IntersectionProductScaf_excess_zero_of_coheight_zero beta y hh)
    by_cases hs : ∃ c : ℂ, y = a3n_σ X c (genericPoint X.left)
    · obtain ⟨c, rfl⟩ := hs
      exact Or.inl (IntersectionProductScaf_constant_section_excess_of_dom X beta c hdom)
    · right
      have hc := ha hfin M y hy hdom hh (fun c he => hs ⟨c, he⟩)
      simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
        Function.locallyFinsuppWithin.single_apply, ite_true, hc, sub_self]
  · exact Or.inr (IntersectionProductScaf_zero_fibre_difference_off_input X a hfin hn M
      y y' hdom hdom' he hres)

/-- The endpoint-one fibre meets comparison cylinders in expected codimension. -/
theorem IntersectionProductScaf_components_one_cylinder
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ y',
            (IntersectionProductScaf_translationFibreCycle M a hfin y 1) y' ≠ 0 →
            a3n_h X y' = genericPoint (g3c_P 1) → ∀ v, beta v ≠ 0 →
              ∀ z ∈ a3y_comps y' (a3n_b X v),
                a3n_p X z ∈ Set.range (a3m_Pnκ 1 0) →
                  coheight y' + coheight (a3n_b X v) ≤ coheight z + (0 : ℕ)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine (IntersectionProductScaf_one_fibre_cylinder_bound X a hfin beta S hn).mono ?_
  intro M hM y hy hdom w hw _ v hv z hz hzU
  exact hM y hy hdom w hw v hv z hz hzU

#print axioms IntersectionProductScaf_components_one_cylinder

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The endpoint-one fibre meets both original endpoint sections in expected codimension. -/
theorem IntersectionProductScaf_components_one_endpoints
    (beta : AlgebraicCycle X.left ℚ) (S : Finset (a3n_T X).left)
    (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) → ∀ y',
            (IntersectionProductScaf_translationFibreCycle M a hfin y 1) y' ≠ 0 →
            a3n_h X y' = genericPoint (g3c_P 1) → ∀ v, beta v ≠ 0 →
              ∀ c : ℂ, (c = 0 ∨ c = 1) → ∀ z ∈ a3y_comps y' (a3n_σ X c v),
                coheight y' + coheight (a3n_σ X c v) ≤ coheight z + (0 : ℕ)}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  refine (IntersectionProductScaf_generic_det.inter
    (IntersectionProductScaf_generic_endpoint_component_bound X hfin beta S hn)).mono ?_
  rintro M ⟨hM, hG⟩ y hy hdom y' hy' _ v hv c hc z hz
  simp only [Set.mem_setOf_eq] at hM
  have hdet : IsUnit (a3r_mat M).det := by convert hM using 1 <;> congr 1
  have hunit : IsUnit ((IntersectionProductScaf_lineDet M).eval 1) := by
    rw [IntersectionProductScaf_lineDet_one]
    convert hdet using 1 <;> congr 1
  obtain ⟨hyz, hvz, -⟩ := a3y_comps_spec _ _ hz
  obtain ⟨x, rfl⟩ := a3n_mem_range_σ_of_specializes X c hvz
  have hi := (IntersectionProductScaf_translationFibreCycle_support X a hfin M 1 hunit hn y y').mp hy'
  have hs := hyz.map (IntersectionProductScaf_squareFibreMap X hfin M 1 hunit).left.continuous
  have he := congrArg (fun f : X.left ⟶ (a3n_T (a3h_PnO n)).left => f x)
    (IntersectionProductScaf_squareFibreMap_section X hfin M 1 c hunit)
  change (IntersectionProductScaf_squareFibreMap X hfin M 1 hunit).left (a3n_σ X c x) =
    a3n_σ (a3h_PnO n) c ((IntersectionProductScaf_lineFibreMap X hfin M 1 hunit).left x) at he
  rw [hi, he] at hs
  obtain ⟨D, hD, hDx⟩ := IntersectionProductScaf_proper_image_section_component
    (a3h_πO X hfin) y c _ hs
  have hvx : v ⤳ x := by
    simpa only [a3n_q_σ_apply] using hvz.map (a3n_q X).left.continuous
  have hb := hG hdet y hy c hc D hD v hv x hDx hvx
  rw [IntersectionProductScaf_section_component_base_coheight X y hdom c hc D hD] at hb
  rw [IntersectionProductScaf_translationFibreCycle_coheight X a hfin M 1 hunit hn y y' hy',
    a3n_coheight_σ, a3n_coheight_σ, Nat.cast_zero, add_zero, ← add_assoc]
  exact add_le_add hb le_rfl
#print axioms IntersectionProductScaf_components_one_endpoints


/-- T3: translation commutes with the boundary in the original parameter. -/
theorem IntersectionProductScaf_transCycle_t_face
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3k_dt X ((IntersectionProductScaf_data M a hfin).Θ₁
              (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                (Function.locallyFinsuppWithin.single y 1))) =
            (IntersectionProductScaf_data M a hfin).Θ₀
              (a3k_bd (a3h_PnO n) (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                (Function.locallyFinsuppWithin.single y 1)))}} := by
  have h0 := IntersectionProductScaf_t_face_zero_fibre (X := X) (n := n) S hn
  have h1 := IntersectionProductScaf_t_face_one_fibre (X := X) (n := n) S hn
  have hb := IntersectionProductScaf_t_face_input_fibres (X := X) (n := n) S hn
  refine ((h0.inter h1).inter hb).mono ?_
  rintro a ⟨⟨ha0, ha1⟩, hab⟩ hfin
  have hM := (((ha0 hfin).inter (ha1 hfin)).inter (hab hfin))
  refine IntersectionProductScaf_t_face_finset a hfin S ?_
  intro y hy hdom
  refine hM.mono ?_
  rintro M ⟨⟨h0, h1⟩, hb⟩
  change a3k_dt X _ = _
  rw [a3k_dt, a1p_pushforward_add, a3k_pushforward_smul, a3k_pushforward_smul,
    h0 y hy hdom, h1 y hy hdom]
  exact hb y hy hdom

/-- T4: the one-parameter family is in good position. -/
theorem IntersectionProductScaf_transCycle_good (beta : AlgebraicCycle X.left ℚ)
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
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
  have h0 := IntersectionProductScaf_good_cylinder_bound (X := X) (n := n) beta S hn
  have h1 := IntersectionProductScaf_good_zero_bound (X := X) (n := n) beta S hn
  have h2 := IntersectionProductScaf_good_one_bound (X := X) (n := n) beta S hn
  apply IntersectionProductScaf_transCycle_good_of_excess
  refine ((h0.inter h1).inter h2).mono ?_
  rintro a ⟨⟨ha0, ha1⟩, ha2⟩ hfin
  refine (((ha0 hfin).inter (ha1 hfin)).inter (ha2 hfin)).mono ?_
  rintro M ⟨⟨h0, h1⟩, h2⟩ D hD hp y' hy' hd v hv
  exact ⟨h0 D hD hp y' hy' hd v hv, h1 D hD hp y' hy' hd v hv,
    h2 D hD hp y' hy' hd v hv⟩

/-- T5: every member of the two-parameter cycle is in square position. -/
theorem IntersectionProductScaf_transCycle_face (S : Finset (a3n_T X).left)
    (hn : Order.height (genericPoint X.left) = n)
    (hS : ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1)) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, ∀ w, (IntersectionProductScaf_data M a hfin).Θ₁
              (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                (Function.locallyFinsuppWithin.single y 1)) w ≠ 0 →
            a3k_SquarePos X w}} := by
  have hg := IntersectionProductScaf_face_generalizing (X := X) (n := n) S hn
  have hd := IntersectionProductScaf_face_dom_s (X := X) (n := n) S hn
  have hs := IntersectionProductScaf_face_s_dom_t (X := X) (n := n) S hn
  have ht := IntersectionProductScaf_face_t_corners (X := X) (n := n) S hn
  refine (((hg.inter hd).inter hs).inter ht).mono ?_
  rintro a ⟨⟨⟨hag, had⟩, has⟩, hat⟩ hfin
  apply IntersectionProductScaf_transCycle_face_of_conditions a hfin S hS
  refine ((((hag hfin).inter (had hfin)).inter (has hfin)).inter (hat hfin)).mono ?_
  rintro M ⟨⟨⟨hg, hd⟩, hs⟩, ht⟩
  refine ⟨hg, ?_⟩
  intro y hy w hw
  exact ⟨hd y hy (hS y hy) w hw, hs y hy (hS y hy) w hw _,
    ht y hy (hS y hy) w hw⟩

/-- Finite collections of transcendental whole constant fibres satisfy the component excess bound without zero-fibre cancellation. -/
theorem IntersectionProductScaf_components_constant_sections
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (beta : AlgebraicCycle X.left ℚ) (k : ℕ)
    (S : Finset (a3n_T X).left) (hn : Order.height (genericPoint X.left) = n)
    (hS : ∀ y ∈ S, ∃ c : ℂ, Transcendental ℤ c ∧
      y = a3n_σ X c (genericPoint X.left)) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, ∀ y', ((Function.locallyFinsuppWithin.single y 1 :
              AlgebraicCycle (a3n_T X).left ℚ) -
            a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
              (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0 →
            a3n_h X y' = genericPoint (g3c_P 1) → ¬ a3h_Residual X a y y' →
              a3k_ExcessLE X beta y' k}} := by
  have hb := IntersectionProductScaf_components_boundary_fibres (X := X) (n := n) S hn
  have hc := IntersectionProductScaf_components_one_cylinder (X := X) (n := n) beta S hn
  have he := IntersectionProductScaf_components_one_endpoints (X := X) (n := n) beta S hn
  refine ((hb.inter hc).inter he).mono ?_
  rintro a ⟨⟨hab, hac⟩, hae⟩ hfin
  refine (((hab hfin).inter (hac hfin)).inter (hae hfin)).mono ?_
  rintro M ⟨⟨hb, hc⟩, he⟩ y hy y' hdiff hdom' hres
  obtain ⟨c, hct, hyc⟩ := hS y hy
  have hdom : a3n_h X y = genericPoint (g3c_P 1) := by
    rw [hyc]
    exact IntersectionProductScaf_transcendental_section_dom X c hct _
  by_cases hsame : y' = y
  · rw [hsame, hyc]
    exact a3k_excessLE_mono X (Nat.zero_le k)
      (IntersectionProductScaf_constant_section_excess X beta c hct)
  have hzero := IntersectionProductScaf_zero_fibre_difference_off_input X a hfin hn M
    y y' hdom hdom' hsame hres
  have hnonzero : IntersectionProductScaf_translationFibreCycle M a hfin y 1 y' ≠ 0 := by
    intro hz
    apply hdiff
    rw [hb y hy hdom]
    simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply] at hzero ⊢
    rw [hz, sub_zero, hzero]
  apply a3k_excessLE_mono X (Nat.zero_le k)
  intro v hv
  exact ⟨hc y hy hdom y' hnonzero hdom' v hv,
    he y hy hdom y' hnonzero hdom' v hv 0 (Or.inl rfl),
    he y hy hdom y' hnonzero hdom' v hv 1 (Or.inr rfl)⟩
#print axioms IntersectionProductScaf_components_constant_sections

/-- T6: the non-residual components have the required excess bound. -/
theorem IntersectionProductScaf_transCycle_components (beta : AlgebraicCycle X.left ℚ)
    (k : ℕ) (S : Finset (a3n_T X).left)
    (hn : Order.height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, ∀ y', ((Function.locallyFinsuppWithin.single y 1 :
              AlgebraicCycle (a3n_T X).left ℚ) -
            a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
              (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                (Function.locallyFinsuppWithin.single y 1)))) y' ≠ 0 →
            a3n_h X y' = genericPoint (g3c_P 1) → ¬ a3h_Residual X a y y' →
              a3k_ExcessLE X beta y' k}} := by
  have hb := IntersectionProductScaf_components_boundary_fibres (X := X) (n := n) S hn
  have hr := IntersectionProductScaf_components_zero_residual (X := X) (n := n) beta S hn
  have hc := IntersectionProductScaf_components_one_cylinder (X := X) (n := n) beta S hn
  have he := IntersectionProductScaf_components_one_endpoints (X := X) (n := n) beta S hn
  refine (((hb.inter hr).inter hc).inter he).mono ?_
  rintro a ⟨⟨⟨hab, har⟩, hac⟩, hae⟩ hfin
  apply IntersectionProductScaf_transCycle_components_of_dom beta k S a hfin
  refine ((((hab hfin).inter (har hfin)).inter (hac hfin)).inter (hae hfin)).mono ?_
  rintro M ⟨⟨⟨hb, hr⟩, hc⟩, he⟩ y hy hdom y' hdiff hdom' hres
  rcases hr y hy hdom y' hdom' hres with hexcess | hzero
  · exact a3k_excessLE_mono X (Nat.zero_le k) hexcess
  have hnonzero : IntersectionProductScaf_translationFibreCycle M a hfin y 1 y' ≠ 0 := by
    intro hz
    apply hdiff
    rw [hb y hy hdom]
    simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply] at hzero ⊢
    rw [hz, sub_zero, hzero]
  apply a3k_excessLE_mono X (Nat.zero_le k)
  intro v hv
  exact ⟨hc y hy hdom y' hnonzero hdom' v hv,
    he y hy hdom y' hnonzero hdom' v hv 0 (Or.inl rfl),
    he y hy hdom y' hnonzero hdom' v hv 1 (Or.inr rfl)⟩


/-- Translation operators up to cone residuals for a general projection
(`a3h_GeneralTranslationR`): for the members `S` of `X × ℙ¹` dominating `ℙ¹` of excess at most
`k + 1` against `β` and a generic finite linear projection `π : X → ℙⁿ` (`a3h_π`), the chains
`Θ₁ c` on `X × ℙ¹_t × ℙ¹_s` and `Θ₀ c` on `X × ℙ¹_s` of `a3h_BlochTranslationR`: the pull-backs
along `π × id × id` of the families of translates `h_s⁻¹ c` over `ℙ¹_s`, compatible with the faces
`t = a`, with members in square position, with the members of `[Y] - ∂_s Θ₁ ((π × id)_*[Y])`
other than the cone residuals of `Y` of excess at most `k` (the general translate, by Kleiman's
transversality over the line, `a3h_generic_translate_rel`, `a3h_generic_line`), and
`Θ₀ (π_*[D])` in good position for the faces `D` meeting `β` properly. The cone residuals are
bounded by Roberts' main lemma over the line (`a3h_generalTranslation_of_residual`).
Source: S. Bloch, *The moving lemma for higher Chow groups*, J. Algebraic Geom. 3 (1994),
537–568, §2; Kleiman, *The transversality of a general translate*, Compositio Math. 28
(1974), 287–297, Theorem 2. -/
theorem a3h_generalTranslationR_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : a3h_GeneralTranslationR X := by
  intro beta k S hS n hn
  have hlin := IntersectionProductScaf_transCycle_add (X := X) (n := n)
  have htface := IntersectionProductScaf_transCycle_t_face (X := X) (n := n) S hn
  have hgood := IntersectionProductScaf_transCycle_good (X := X) (n := n) beta S hn
  have hface := IntersectionProductScaf_transCycle_face (X := X) (n := n) S hn (fun y hy => (hS y hy).1)
  have hcomp := IntersectionProductScaf_transCycle_components (X := X) (n := n) beta k S hn
  refine ((((hlin.inter htface).inter hgood).inter hface).inter hcomp).mono ?_
  rintro a ⟨⟨⟨⟨ha, hz⟩, ho⟩, hf⟩, hc⟩ hfin
  obtain ⟨M, ⟨⟨⟨⟨hlinM, hfaceM⟩, hgoodM⟩, hsquareM⟩, hexcessM⟩⟩ :=
    (((((ha hfin).inter (hz hfin)).inter (ho hfin)).inter (hf hfin)).inter (hc hfin)).nonempty
  let T := IntersectionProductScaf_data M a hfin
  exact ⟨{
    Θ₁ := T.Θ₁
    Θ₀ := T.Θ₀
    Θ₀_add := hlinM.1
    Θ₀_smul := hlinM.2
    face := hfaceM
    square := hsquareM
    excess := hexcessM
    good := hgoodM }⟩


end HodgeLean.Adapters
