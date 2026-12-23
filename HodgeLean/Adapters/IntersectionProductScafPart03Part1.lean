module

public import HodgeLean.Adapters.IntersectionProductScafPart02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart03.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section ConeTranslation

open MvPolynomial

variable {σ τ : Type} [Fintype σ]

/-- The square matrix of the translation line, with polynomial parameter. -/
def IntersectionProductScaf_lineMatrix (M : σ × σ → ℂ) :
    Matrix σ σ (Polynomial ℂ) :=
  fun i j => (1 - Polynomial.X) * Polynomial.C (if i = j then 1 else 0) +
    Polynomial.X * Polynomial.C (M (i, j))

/-- The determinant defining the invertible part of the translation line. -/
def IntersectionProductScaf_lineDet (M : σ × σ → ℂ) : Polynomial ℂ :=
  (IntersectionProductScaf_lineMatrix M).det

/-- The translation line starts at the identity matrix. -/
theorem IntersectionProductScaf_lineMatrix_zero (M : σ × σ → ℂ) :
    (Polynomial.evalRingHom (0 : ℂ)).mapMatrix
      (IntersectionProductScaf_lineMatrix M) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [IntersectionProductScaf_lineMatrix, Matrix.one_apply, h]

/-- The translation line ends at the specified square matrix. -/
theorem IntersectionProductScaf_lineMatrix_one (M : σ × σ → ℂ) :
    (Polynomial.evalRingHom (1 : ℂ)).mapMatrix
      (IntersectionProductScaf_lineMatrix M) = a3r_mat M := by
  ext i j
  by_cases h : i = j <;> simp [IntersectionProductScaf_lineMatrix, a3r_mat, h]

/-- Parameter zero belongs to the invertible locus for every square matrix. -/
theorem IntersectionProductScaf_lineDet_zero (M : σ × σ → ℂ) :
    (IntersectionProductScaf_lineDet M).eval 0 = 1 := by
  change (Polynomial.evalRingHom (0 : ℂ)) _ = _
  rw [IntersectionProductScaf_lineDet, RingHom.map_det,
    IntersectionProductScaf_lineMatrix_zero, Matrix.det_one]

/-- At parameter one the invertibility test is the determinant of the square matrix. -/
theorem IntersectionProductScaf_lineDet_one (M : σ × σ → ℂ) :
    (IntersectionProductScaf_lineDet M).eval 1 = (a3r_mat M).det := by
  change (Polynomial.evalRingHom (1 : ℂ)) _ = _
  rw [IntersectionProductScaf_lineDet, RingHom.map_det,
    IntersectionProductScaf_lineMatrix_one]

/-- A general square translation matrix has invertible determinant. -/
theorem IntersectionProductScaf_generic_det :
    a3r_Generic {M : σ × σ → ℂ | IsUnit (a3r_mat M).det} := by
  let A : Matrix σ σ (MvPolynomial (σ × σ) ℂ) := fun i j => MvPolynomial.X (i, j)
  have heval (M : σ × σ → ℂ) : MvPolynomial.eval M A.det = (a3r_mat M).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval M (MvPolynomial.X (i, j)) = M (i, j)
    exact MvPolynomial.eval_X (i, j)
  refine ⟨A.det, ?_, fun M hM => isUnit_iff_ne_zero.mpr (heval M ▸ hM)⟩
  intro h
  have hh := heval (fun ij => if ij.1 = ij.2 then 1 else 0)
  rw [h, map_zero] at hh
  have hi : a3r_mat (fun ij : σ × σ => if ij.1 = ij.2 then (1 : ℂ) else 0) = 1 := by
    ext i j
    rfl
  rw [hi, Matrix.det_one] at hh
  exact zero_ne_one hh

/-- For a generic translation matrix, the endpoint belongs to the invertible line locus. -/
theorem IntersectionProductScaf_generic_lineDet_one :
    a3r_Generic {M : σ × σ → ℂ |
      IsUnit ((IntersectionProductScaf_lineDet M).eval 1)} := by
  exact IntersectionProductScaf_generic_det.mono fun M hM => by
    change IsUnit (a3r_mat M).det at hM
    change IsUnit ((IntersectionProductScaf_lineDet M).eval 1)
    rw [IntersectionProductScaf_lineDet_one]
    exact hM

/-- Both distinguished translation endpoints lie in the invertible locus generically. -/
theorem IntersectionProductScaf_generic_lineDet_endpoints :
    a3r_Generic {M : σ × σ → ℂ |
      IsUnit ((IntersectionProductScaf_lineDet M).eval 0) ∧
        IsUnit ((IntersectionProductScaf_lineDet M).eval 1)} := by
  exact IntersectionProductScaf_generic_lineDet_one.mono fun M hM => by
    change IsUnit ((IntersectionProductScaf_lineDet M).eval 1) at hM
    change IsUnit ((IntersectionProductScaf_lineDet M).eval 0) ∧
      IsUnit ((IntersectionProductScaf_lineDet M).eval 1)
    exact ⟨by rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one, hM⟩

#print axioms IntersectionProductScaf_generic_det
#print axioms IntersectionProductScaf_generic_lineDet_one
#print axioms IntersectionProductScaf_generic_lineDet_endpoints

/-- The determinant polynomial never vanishes identically. -/
theorem IntersectionProductScaf_lineDet_ne_zero (M : σ × σ → ℂ) :
    IntersectionProductScaf_lineDet M ≠ 0 := by
  intro h
  have hz := IntersectionProductScaf_lineDet_zero M
  rw [h, Polynomial.eval_zero] at hz
  exact zero_ne_one hz

end ConeTranslation

section TranslationIdeals

/-- Extension to the principal open set followed by contraction to the ambient affine chart. -/
def IntersectionProductScaf_contractAway {R : Type} [CommRing R] (d : R)
    (I : Ideal R) : Ideal R :=
  Ideal.comap (algebraMap R (Localization.Away d))
    (Ideal.map (algebraMap R (Localization.Away d)) I)

/-- Clearing a power of the determinant characterizes the contracted ideal. -/
theorem IntersectionProductScaf_mem_contractAway {R : Type} [CommRing R]
    (d : R) (I : Ideal R) (f : R) :
    f ∈ IntersectionProductScaf_contractAway d I ↔ ∃ k : ℕ, d ^ k * f ∈ I := by
  rw [IntersectionProductScaf_contractAway, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d)]
  simp only [Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨d ^ k, ⟨k, rfl⟩, hk⟩

/-- The original equations belong to the contracted ideal. -/
theorem IntersectionProductScaf_le_contractAway {R : Type} [CommRing R]
    (d : R) (I : Ideal R) : I ≤ IntersectionProductScaf_contractAway d I :=
  Ideal.le_comap_map

/-- Contraction adds no equations at a prime where the determinant is nonzero. -/
theorem IntersectionProductScaf_contractAway_le_prime_iff {R : Type} [CommRing R]
    (d : R) (I P : Ideal R) [P.IsPrime] (hd : d ∉ P) :
    IntersectionProductScaf_contractAway d I ≤ P ↔ I ≤ P := by
  constructor
  · exact fun h => (IntersectionProductScaf_le_contractAway d I).trans h
  · intro h f hf
    obtain ⟨k, hk⟩ := (IntersectionProductScaf_mem_contractAway d I f).mp hf
    rcases (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› (h hk)) with hd' | hf'
    · exact False.elim (hd ((Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› k hd')))
    · exact hf'

/-- Substitution of `h_s x` in the equations, retaining the base variables. -/
def IntersectionProductScaf_inverseLineIdeal {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Ideal (Polynomial (MvPolynomial (σ ⊕ τ) ℂ)) :=
  I.map (a3h_substLine M).toRingHom

/-- The affine translation family obtained by contraction from the invertible locus. -/
def IntersectionProductScaf_lineClosureIdeal {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Ideal (Polynomial (MvPolynomial (σ ⊕ τ) ℂ)) :=
  IntersectionProductScaf_contractAway
    ((IntersectionProductScaf_lineDet M).map (MvPolynomial.C))
    (IntersectionProductScaf_inverseLineIdeal M I)

end TranslationIdeals
section Specialization

/-- Contraction from a principal open does not change an image in which its denominator
is invertible. -/
theorem IntersectionProductScaf_map_contractAway {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (I : Ideal R) (hd : IsUnit (f d)) :
    Ideal.map f (IntersectionProductScaf_contractAway d I) = Ideal.map f I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨k, hk⟩ := (IntersectionProductScaf_mem_contractAway d I x).mp hx
    have hm := Ideal.mem_map_of_mem f hk
    rw [map_mul, map_pow] at hm
    exact (Ideal.unit_mul_mem_iff_mem _ (hd.pow k)).mp hm
  · exact Ideal.map_mono (IntersectionProductScaf_le_contractAway d I)

/-- Specialization at parameter zero recovers the input equations. -/
theorem IntersectionProductScaf_inverseLineIdeal_zero {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Ideal.map (Polynomial.evalRingHom 0) (IntersectionProductScaf_inverseLineIdeal M I) = I := by
  rw [IntersectionProductScaf_inverseLineIdeal, Ideal.map_map]
  have he : (Polynomial.evalRingHom 0).comp (a3h_substLine (τ := τ) M).toRingHom =
      RingHom.id _ := by
    apply RingHom.ext
    intro F
    exact a3h_substLine_eval_zero M F
  rw [he, Ideal.map_id]

/-- Specialization at parameter one is the inverse translate. -/
theorem IntersectionProductScaf_inverseLineIdeal_one {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Ideal.map (Polynomial.evalRingHom 1) (IntersectionProductScaf_inverseLineIdeal M I) =
      I.map (a3h_substT M).toRingHom := by
  rw [IntersectionProductScaf_inverseLineIdeal, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro F
  exact a3h_substLine_eval_one M F

end Specialization
section OpenFamilyCycles

variable {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left] (f : U ⟶ Z)

/-- The cycle of an inverse image on an open chart, extended by the closures of its
components in the ambient scheme. The inverse-image coefficients are generic lengths. -/
def IntersectionProductScaf_openFamilyCycle (j : U ⟶ W) [IsOpenImmersion j.left]
    [QuasiCompact j.left] (f : U ⟶ Z) (c : AlgebraicCycle Z.left ℚ) :
    AlgebraicCycle W.left ℚ :=
  a1p_pushforward j.left (ccm3_flatPullback f.left c)

/-- The open-family construction respects addition of cycles. -/
theorem IntersectionProductScaf_openFamilyCycle_add (c d : AlgebraicCycle Z.left ℚ) :
    IntersectionProductScaf_openFamilyCycle j f (c + d) =
      IntersectionProductScaf_openFamilyCycle j f c +
        IntersectionProductScaf_openFamilyCycle j f d := by
  rw [IntersectionProductScaf_openFamilyCycle, IntersectionProductTrans_flatPullback_add,
    a1p_pushforward_add]
  rfl

/-- The open-family construction respects rational coefficients. -/
theorem IntersectionProductScaf_openFamilyCycle_smul (r : ℚ) (c : AlgebraicCycle Z.left ℚ) :
    IntersectionProductScaf_openFamilyCycle j f (a3m_smul r c) =
      a3m_smul r (IntersectionProductScaf_openFamilyCycle j f c) := by
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : CompactSpace U.left := by
    have h := QuasiCompact.isCompact_preimage (f := U.hom) _ isOpen_univ isCompact_univ
    rw [Set.preimage_univ] at h
    exact isCompact_univ_iff.mp h
  have : IsNoetherian U.left := ⟨⟩
  rw [IntersectionProductScaf_openFamilyCycle, IntersectionProductTrans_flatPullback_smul,
    a3k_pushforward_smul]
  rfl

end OpenFamilyCycles
section GenericMatrix

open MvPolynomial

/-- A general square matrix is invertible. -/
theorem IntersectionProductScaf_generic_matrix {σ : Type} [Fintype σ] :
    a3r_Generic {M : σ × σ → ℂ | IsUnit (a3r_mat M).det} := by
  let A : Matrix σ σ (MvPolynomial (σ × σ) ℂ) := fun i j => X (i, j)
  have heval (M : σ × σ → ℂ) : eval M A.det = (a3r_mat M).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval M (X (i, j)) = M (i, j)
    simp
  refine ⟨A.det, ?_, fun M hM => isUnit_iff_ne_zero.mpr (by rwa [heval] at hM)⟩
  intro h
  have hz := heval (fun ij => if ij.1 = ij.2 then 1 else 0)
  have hid : a3r_mat (fun ij : σ × σ => if ij.1 = ij.2 then (1 : ℂ) else 0) = 1 := by
    ext i j
    simp [a3r_mat, Matrix.one_apply]
  rw [h, map_zero, hid, Matrix.det_one] at hz
  exact zero_ne_one hz

end GenericMatrix
section BaseRestriction

open MvPolynomial

/-- The same inverse translation on equations with no original base parameter. -/
def IntersectionProductScaf_substLine0 {σ : Type} [Fintype σ] (M : σ × σ → ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun i => (1 - Polynomial.X) * Polynomial.C (X i) +
    Polynomial.X * Polynomial.C (∑ j, C (M (i, j)) * X j)

/-- Restriction of the original base parameter commutes with inverse translation
at the level of equations. -/
theorem IntersectionProductScaf_substLine_restrict {σ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (t : ℂ) :
    (Polynomial.mapRingHom (a3h_evt (σ' := σ) t).toRingHom).comp
        (a3h_substLine M).toRingHom =
      (IntersectionProductScaf_substLine0 M).toRingHom.comp (a3h_evt t).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [IntersectionProductScaf_substLine0, a3h_substLine, a3h_evt]
  · intro i
    rcases i with i | i
    · simp [IntersectionProductScaf_substLine0, a3h_substLine, a3h_evt, map_sum, Polynomial.map_sum]
    · simp [IntersectionProductScaf_substLine0, a3h_substLine, a3h_evt]

end BaseRestriction

#print axioms IntersectionProductScaf_lineMatrix
#print axioms IntersectionProductScaf_lineDet
#print axioms IntersectionProductScaf_lineMatrix_zero
#print axioms IntersectionProductScaf_lineMatrix_one
#print axioms IntersectionProductScaf_lineDet_zero
#print axioms IntersectionProductScaf_lineDet_one
#print axioms IntersectionProductScaf_lineDet_ne_zero
#print axioms IntersectionProductScaf_contractAway
#print axioms IntersectionProductScaf_mem_contractAway
#print axioms IntersectionProductScaf_le_contractAway
#print axioms IntersectionProductScaf_contractAway_le_prime_iff
#print axioms IntersectionProductScaf_inverseLineIdeal
#print axioms IntersectionProductScaf_lineClosureIdeal
#print axioms IntersectionProductScaf_map_contractAway
#print axioms IntersectionProductScaf_inverseLineIdeal_zero
#print axioms IntersectionProductScaf_inverseLineIdeal_one
#print axioms IntersectionProductScaf_openFamilyCycle
#print axioms IntersectionProductScaf_openFamilyCycle_add
#print axioms IntersectionProductScaf_openFamilyCycle_smul
#print axioms IntersectionProductScaf_generic_matrix
#print axioms IntersectionProductScaf_substLine0
#print axioms IntersectionProductScaf_substLine_restrict

/-- Contraction from the invertible locus preserves the fibre at parameter zero. -/
theorem IntersectionProductScaf_lineClosureIdeal_zero {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ)) :
    Ideal.map (Polynomial.evalRingHom 0) (IntersectionProductScaf_lineClosureIdeal M I) = I := by
  have hd : ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C (σ := σ ⊕ τ))).eval 0 = 1 := by
    simpa only [map_zero, IntersectionProductScaf_lineDet_zero, map_one] using
      (Polynomial.eval_map_apply (f := MvPolynomial.C (σ := σ ⊕ τ))
        (p := IntersectionProductScaf_lineDet M) 0)
  rw [IntersectionProductScaf_lineClosureIdeal,
    IntersectionProductScaf_map_contractAway _ _ _ (by
      change IsUnit (((IntersectionProductScaf_lineDet M).map
        (MvPolynomial.C (σ := σ ⊕ τ))).eval 0)
      rw [hd]
      exact isUnit_one),
    IntersectionProductScaf_inverseLineIdeal_zero]

/-- For an invertible endpoint matrix, contraction preserves the inverse translate at one. -/
theorem IntersectionProductScaf_lineClosureIdeal_one {σ τ : Type} [Fintype σ]
    (M : σ × σ → ℂ) (I : Ideal (MvPolynomial (σ ⊕ τ) ℂ))
    (hM : IsUnit (a3r_mat M).det) :
    Ideal.map (Polynomial.evalRingHom 1) (IntersectionProductScaf_lineClosureIdeal M I) =
      I.map (a3h_substT M).toRingHom := by
  have hd : ((IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C (σ := σ ⊕ τ))).eval 1 = MvPolynomial.C (a3r_mat M).det := by
    simpa only [map_one, IntersectionProductScaf_lineDet_one] using
      (Polynomial.eval_map_apply (f := MvPolynomial.C (σ := σ ⊕ τ))
        (p := IntersectionProductScaf_lineDet M) 1)
  rw [IntersectionProductScaf_lineClosureIdeal,
    IntersectionProductScaf_map_contractAway _ _ _
      (by
        change IsUnit (((IntersectionProductScaf_lineDet M).map
          (MvPolynomial.C (σ := σ ⊕ τ))).eval 1)
        rw [hd]
        exact hM.map MvPolynomial.C),
    IntersectionProductScaf_inverseLineIdeal_one]

#print axioms IntersectionProductScaf_lineClosureIdeal_zero
#print axioms IntersectionProductScaf_lineClosureIdeal_one

/-- Extending a point through an open immersion leaves its residue-field degree equal to one. -/
theorem IntersectionProductScaf_open_degree {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] (u : U) : a1p_degree j u = 1 := by
  let _ := (j.residueFieldMap u).hom.toAlgebra
  let e := (asIso (j.residueFieldMap u)).commRingCatIsoToRingEquiv
  change Module.finrank (W.residueField (j u)) (U.residueField u) = 1
  rw [Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _)
    (S₁ := U.residueField u) (by ext; rfl)]
  exact Module.finrank_self _

/-- A component extended from an open subscheme retains its coefficient. -/
theorem IntersectionProductScaf_open_single {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] [QuasiCompact j] (u : U) (r : ℚ) :
    a1p_pushforward j (Function.locallyFinsuppWithin.single u r) =
      Function.locallyFinsuppWithin.single (j u) r := by
  rw [a1p_pushforward_single, IntersectionProductScaf_open_degree]
  simp

#print axioms IntersectionProductScaf_open_degree
#print axioms IntersectionProductScaf_open_single

/-- Extension of an ideal through an open immersion restricts to the original ideal. -/
theorem IntersectionProductScaf_open_ideal_restrict
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j]
    (I : U.IdealSheafData) : (I.map j).comap j = I := by
  have hp : CategoryTheory.IsPullback I.subschemeι (𝟙 I.subscheme) j (I.subschemeι ≫ j) := by
    apply CategoryTheory.IsPullback.of_isLimit
      (c := CategoryTheory.Limits.PullbackCone.mk I.subschemeι (𝟙 I.subscheme) (by simp))
    refine CategoryTheory.Limits.PullbackCone.IsLimit.mk (by simp) (fun s => s.snd)
      ?_ (by simp) ?_
    · intro s
      apply (cancel_mono j).mp
      simpa only [Category.assoc] using s.condition.symm
    · intro s m _ hm
      simpa only [Category.comp_id] using hm
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (I.subschemeι ≫ j) I.subschemeι (𝟙 I.subscheme) j hp V).symm.trans
      (congrArg (fun K : U.IdealSheafData => K.ideal V) I.ker_subschemeι)

#print axioms IntersectionProductScaf_open_ideal_restrict

/-- The subscheme of an extended ideal restricts to the original subscheme. -/
theorem IntersectionProductScaf_open_ideal_pullback
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j]
    (I : U.IdealSheafData) :
    IsPullback I.subschemeι (I.subschemeMap (I.map j) j le_rfl) j
      (I.map j).subschemeι := by
  apply isPullback_of_isClosedImmersion I.subschemeι (I.map j).subschemeι
    (I.subschemeMap (I.map j) j le_rfl) j
  · exact (I.subschemeMap_subschemeι (I.map j) j le_rfl).symm
  · rw [Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι, IntersectionProductScaf_open_ideal_restrict]

#print axioms IntersectionProductScaf_open_ideal_pullback

/-- Extension through an open immersion preserves every local ring length on the original subscheme. -/
theorem IntersectionProductScaf_open_ideal_length
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j]
    (I : U.IdealSheafData) (u : I.subscheme) :
    Module.length (I.subscheme.presheaf.stalk u) (I.subscheme.presheaf.stalk u) =
      Module.length ((I.map j).subscheme.presheaf.stalk
        (I.subschemeMap (I.map j) j le_rfl u))
        ((I.map j).subscheme.presheaf.stalk (I.subschemeMap (I.map j) j le_rfl u)) := by
  have : IsOpenImmersion (I.subschemeMap (I.map j) j le_rfl) :=
    MorphismProperty.of_isPullback (IntersectionProductScaf_open_ideal_pullback j I)
      (inferInstance : IsOpenImmersion j)
  exact (a2g_length_self_eq
    (asIso ((I.subschemeMap (I.map j) j le_rfl).stalkMap u)).commRingCatIsoToRingEquiv).symm

#print axioms IntersectionProductScaf_open_ideal_length

/-- A generic point of a component has no distinct generalization. -/
theorem IntersectionProductScaf_component_generalization {Y : Scheme}
    (y : Y) (hy : closure ({y} : Set Y) ∈ irreducibleComponents Y)
    (z : Y) (hz : z ⤳ y) : z = y := by
  have hsub : closure ({y} : Set Y) ⊆ closure ({z} : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr
      (specializes_iff_mem_closure.mp hz)) isClosed_closure
  have hrev := hy.2 isIrreducible_singleton.closure hsub
  exact (hz.antisymm (specializes_iff_mem_closure.mpr
    (hrev (subset_closure (Set.mem_singleton z))))).eq

#print axioms IntersectionProductScaf_component_generalization

/-- A generalizing map sends generic points of components to generic points of components. -/
theorem IntersectionProductScaf_generalizing_component {U W : Scheme}
    (f : U ⟶ W) (hf : GeneralizingMap f) (u : U)
    (hu : closure ({u} : Set U) ∈ irreducibleComponents U) :
    closure ({f u} : Set W) ∈ irreducibleComponents W := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({f u} : Set W)) isIrreducible_singleton.closure
  let v := hC.1.genericPoint
  have hv : closure ({v} : Set W) = C :=
    hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hsp : v ⤳ f u := by
    apply specializes_iff_mem_closure.mpr
    rw [hv]
    exact hsub (subset_closure (Set.mem_singleton (f u)))
  obtain ⟨u', hu', he⟩ := hf hsp
  have hue := IntersectionProductScaf_component_generalization u hu u' hu'
  have he' : f u = v := by simpa only [hue] using he
  rw [he', hv]
  exact hC

#print axioms IntersectionProductScaf_generalizing_component

/-- A generic point of the original subscheme remains generic after extension through an open immersion. -/
theorem IntersectionProductScaf_open_ideal_component
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j]
    (I : U.IdealSheafData) (u : I.subscheme)
    (hu : closure ({u} : Set I.subscheme) ∈ irreducibleComponents I.subscheme) :
    closure ({I.subschemeMap (I.map j) j le_rfl u} : Set (I.map j).subscheme) ∈
      irreducibleComponents (I.map j).subscheme := by
  have : IsOpenImmersion (I.subschemeMap (I.map j) j le_rfl) :=
    MorphismProperty.of_isPullback (IntersectionProductScaf_open_ideal_pullback j I)
      (inferInstance : IsOpenImmersion j)
  exact IntersectionProductScaf_generalizing_component _
    (I.subschemeMap (I.map j) j le_rfl).isOpenEmbedding.generalizingMap u hu

#print axioms IntersectionProductScaf_open_ideal_component

/-- A dense morphism from a scheme with finitely many component points covers every component point. -/
theorem IntersectionProductScaf_dense_component_preimage {U W : Scheme}
    (f : U ⟶ W) (hf : DenseRange f) (hfin : (genericPoints U).Finite)
    (v : W) (hv : closure ({v} : Set W) ∈ irreducibleComponents W) :
    ∃ u : U, closure ({u} : Set U) ∈ irreducibleComponents U ∧ f u = v := by
  have hd : Dense (f '' genericPoints U) :=
    hf.dense_image f.continuous (by rw [dense_iff_closure_eq, genericPoints.closure])
  have hmem := hd v
  rw [Set.image_eq_iUnion, hfin.closure_biUnion] at hmem
  obtain ⟨u, hu, huv⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨u, hu, IntersectionProductScaf_component_generalization v hv (f u)
    (specializes_iff_mem_closure.mpr huv)⟩

#print axioms IntersectionProductScaf_dense_component_preimage

/-- The original subscheme has dense image in the subscheme of its extended ideal. -/
theorem IntersectionProductScaf_open_ideal_dense
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j]
    (I : U.IdealSheafData) : DenseRange (I.subschemeMap (I.map j) j le_rfl) := by
  have he : I.subschemeMap (I.map j) j le_rfl = (I.subschemeι ≫ j).toImage := by
    apply (cancel_mono (I.map j).subschemeι).mp
    rw [I.subschemeMap_subschemeι]
    exact (I.subschemeι ≫ j).toImage_imageι.symm
  rw [he]
  exact (I.subschemeι ≫ j).toImage.denseRange

#print axioms IntersectionProductScaf_open_ideal_dense




/-- Extension through an open immersion preserves every coefficient on its image. -/
theorem IntersectionProductScaf_open_apply {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] [QuasiCompact j] (c : AlgebraicCycle U ℚ) (u : U) :
    a1p_pushforward j c (j u) = c u := by
  rw [a1p_pushforward_apply_eq_sum j c (j u) {u}]
  · simp only [Finset.sum_singleton, IntersectionProductScaf_open_degree,
      Nat.cast_one, mul_one]
  · intro v hv
    exact Finset.mem_singleton.mpr (j.isOpenEmbedding.injective hv.1)
  · intro v hv
    have hvu := Finset.mem_singleton.mp hv
    subst v
    exact Set.mem_preimage.mpr rfl

/-- Extension through an open immersion has no coefficient outside its image. -/
theorem IntersectionProductScaf_open_apply_of_not_mem_range {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] [QuasiCompact j] (c : AlgebraicCycle U ℚ) (w : W)
    (hw : w ∉ Set.range j) : a1p_pushforward j c w = 0 := by
  rw [a1p_pushforward_apply_eq_sum j c w ∅]
  · exact Finset.sum_empty
  · intro v hv
    exact (hw ⟨v, hv.1⟩).elim
  · simp only [Finset.coe_empty, Set.empty_subset]

/-- Restriction of a finite cycle to an open subscheme preserves its coefficients. -/
def IntersectionProductScaf_openCycleRestriction {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] (c : AlgebraicCycle W ℚ) (hc : c.support.Finite) :
    AlgebraicCycle U ℚ where
  toFun u := c (j u)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro u _
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Set.univ_inter]
    exact hc.preimage j.isOpenEmbedding.injective.injOn

/-- Extending a restricted cycle recovers it when every member lies in the open subscheme. -/
theorem IntersectionProductScaf_openCycleRestriction_push {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] [QuasiCompact j] (c : AlgebraicCycle W ℚ)
    (hc : c.support.Finite) (hs : c.support ⊆ Set.range j) :
    a1p_pushforward j (IntersectionProductScaf_openCycleRestriction j c hc) = c := by
  ext w
  by_cases hw : w ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hw
    rw [IntersectionProductScaf_open_apply]
    rfl
  · rw [IntersectionProductScaf_open_apply_of_not_mem_range j _ w hw]
    exact (not_not.mp fun h => hw (hs h)).symm

#print axioms IntersectionProductScaf_openCycleRestriction
#print axioms IntersectionProductScaf_openCycleRestriction_push

/-- Nonzero coefficients of extension are exactly the images of nonzero coefficients. -/
theorem IntersectionProductScaf_open_support {U W : Scheme} (j : U ⟶ W)
    [IsOpenImmersion j] [QuasiCompact j] (c : AlgebraicCycle U ℚ) (w : W) :
    a1p_pushforward j c w ≠ 0 ↔ ∃ u, j u = w ∧ c u ≠ 0 := by
  constructor
  · intro hw
    by_cases hr : w ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hr
      exact ⟨u, rfl, by rwa [IntersectionProductScaf_open_apply] at hw⟩
    · exact (hw (IntersectionProductScaf_open_apply_of_not_mem_range j c w hr)).elim
  · rintro ⟨u, rfl, hu⟩
    rwa [IntersectionProductScaf_open_apply]

/-- Inverse image of a prime cycle is its scheme-theoretic fundamental cycle. -/
theorem IntersectionProductScaf_flatPullback_single {U Z : Scheme}
    (f : U ⟶ Z) (z : Z) :
    ccm3_flatPullback f (Function.locallyFinsuppWithin.single z 1) =
      ccm3_flatPullbackPrime f z := by
  unfold ccm3_flatPullback
  rw [finsum_eq_single _ z (fun x hx => ?_)]
  · ext u
    simp only [Function.locallyFinsuppWithin.mapRange_apply,
      Function.locallyFinsuppWithin.single_apply, ite_true, one_mul]
  · ext u
    simp only [Function.locallyFinsuppWithin.mapRange_apply,
      Function.locallyFinsuppWithin.single_apply, ite_eq_right hx, zero_mul]
    rfl

/-- The members of an open prime family are the images of the generic points of its
scheme-theoretic inverse image. -/
theorem IntersectionProductScaf_openFamilyCycle_single_support
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) (w : W.left) :
    IntersectionProductScaf_openFamilyCycle j f
        (Function.locallyFinsuppWithin.single z 1) w ≠ 0 ↔
      ∃ u : (ccm3_inverseIdeal f.left z).subscheme,
        j.left ((ccm3_inverseIdeal f.left z).subschemeι u) = w ∧
        closure ({u} : Set (ccm3_inverseIdeal f.left z).subscheme) ∈
          irreducibleComponents (ccm3_inverseIdeal f.left z).subscheme := by
  rw [IntersectionProductScaf_openFamilyCycle,
    IntersectionProductScaf_flatPullback_single, IntersectionProductScaf_open_support]
  constructor
  · rintro ⟨v, hv, hc⟩
    obtain ⟨u, hu, hg⟩ := (ccm3_flatPullbackPrime_support f z v).mp hc
    exact ⟨u, hu ▸ hv, hg⟩
  · rintro ⟨u, hu, hg⟩
    exact ⟨_, hu, (ccm3_flatPullbackPrime_support f z _).mpr ⟨u, rfl, hg⟩⟩

/-- A nonzero member of an open prime family yields a component point and a minimal prime
on every specified affine source chart containing that point. -/
theorem IntersectionProductScaf_openFamilyCycle_component_on_affine
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) (w : W.left)
    (hw : IntersectionProductScaf_openFamilyCycle j f
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0)
    (V : U.left.affineOpens)
    (hV : ∀ u : (ccm3_inverseIdeal f.left z).subscheme,
      j.left ((ccm3_inverseIdeal f.left z).subschemeι u) = w →
        (ccm3_inverseIdeal f.left z).subschemeι u ∈ V.1) :
    ∃ (u : (ccm3_inverseIdeal f.left z).subscheme)
      (v : Spec (.of (Γ(U.left, V.1) ⧸
        (ccm3_inverseIdeal f.left z).ideal V))),
      j.left ((ccm3_inverseIdeal f.left z).subschemeι u) = w ∧
      (ccm3_inverseIdeal f.left z).subschemeCover.f V v = u ∧
      v.asIdeal.comap (Ideal.Quotient.mk
        ((ccm3_inverseIdeal f.left z).ideal V)) ∈
          ((ccm3_inverseIdeal f.left z).ideal V).minimalPrimes := by
  obtain ⟨u, huw, hu⟩ :=
    (IntersectionProductScaf_openFamilyCycle_single_support j f z w).mp hw
  obtain ⟨v, hvu, hv⟩ := IntersectionProductScaf_subscheme_component_on_affine
    (ccm3_inverseIdeal f.left z) V u hu (hV u huw)
  exact ⟨u, v, huw, hvu, hv⟩

#print axioms IntersectionProductScaf_open_apply
#print axioms IntersectionProductScaf_open_support
#print axioms IntersectionProductScaf_flatPullback_single
#print axioms IntersectionProductScaf_openFamilyCycle_single_support
#print axioms IntersectionProductScaf_openFamilyCycle_component_on_affine

/-- The image of an inverse-image component specializes the input generic point. -/
theorem IntersectionProductScaf_inverseIdeal_image {U Z : Scheme}
    (f : U ⟶ Z) (z : Z) (u : (ccm3_inverseIdeal f z).subscheme) :
    f ((ccm3_inverseIdeal f z).subschemeι u) ∈ closure ({z} : Set Z) := by
  have hu : (ccm3_inverseIdeal f z).subschemeι u ∈
      (ccm3_inverseIdeal f z).support := by
    change (ccm3_inverseIdeal f z).subschemeι u ∈
      ((ccm3_inverseIdeal f z).support : Set U)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨u, rfl⟩
  change (ccm3_inverseIdeal f z).subschemeι u ∈
    ((ccm3_primeIdeal Z z).comap f).support at hu
  rw [Scheme.IdealSheafData.support_comap] at hu
  change f ((ccm3_inverseIdeal f z).subschemeι u) ∈
    ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({z} : Set Z), isClosed_closure⟩).support : Set Z) at hu
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hu
  exact hu

/-- Extending an inverse-image ideal preserves specialization of any retained parameter. -/
theorem IntersectionProductScaf_extended_inverseIdeal_parameter_specializes
    {U V Z B : Scheme} (i : U ⟶ V) [QuasiCompact i] (f : U ⟶ Z)
    (r : V ⟶ B) (s : Z ⟶ B) (hcomm : i ≫ r = f ≫ s)
    (z : Z) (x : V) (hx : x ∈ ((ccm3_inverseIdeal f z).map i).support) :
    s z ⤳ r x := by
  rw [Scheme.IdealSheafData.support_map] at hx
  change x ∈ closure (i '' (ccm3_inverseIdeal f z).support) at hx
  apply specializes_iff_mem_closure.mpr
  apply (closure_minimal (t := r ⁻¹' closure ({s z} : Set B)) ?_
    (isClosed_closure.preimage r.continuous)) hx
  rintro _ ⟨u, hu, rfl⟩
  have hz := specializes_iff_mem_closure.mpr
    (IntersectionProductScaf_inverseIdeal_image f z ⟨u, hu⟩)
  have he := congrArg (fun g : U ⟶ B => g u) hcomm
  change r (i u) = s (f u) at he
  change r (i u) ∈ closure ({s z} : Set B)
  rw [he]
  exact specializes_iff_mem_closure.mp (hz.map s.continuous)
#print axioms IntersectionProductScaf_extended_inverseIdeal_parameter_specializes

/-- A generalizing map sends a component of an inverse image to the input generic point. -/
theorem IntersectionProductScaf_inverseIdeal_component_image {U Z : Scheme}
    (f : U ⟶ Z) (hf : GeneralizingMap f) (z : Z)
    (u : (ccm3_inverseIdeal f z).subscheme)
    (hu : closure ({u} : Set (ccm3_inverseIdeal f z).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f z).subscheme) :
    f ((ccm3_inverseIdeal f z).subschemeι u) = z := by
  let I := ccm3_inverseIdeal f z
  obtain ⟨v, hv, hfv⟩ := hf
    (specializes_iff_mem_closure.mpr (IntersectionProductScaf_inverseIdeal_image f z u))
  have hvI : v ∈ I.support := by
    change v ∈ ((ccm3_primeIdeal Z z).comap f).support
    rw [Scheme.IdealSheafData.support_comap]
    change f v ∈ ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({z} : Set Z), isClosed_closure⟩).support : Set Z)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hfv]
    exact subset_closure (Set.mem_singleton z)
  obtain ⟨v', hv'⟩ := Set.mem_range.mp (I.range_subschemeι.symm.subset hvI)
  have hvu : Specializes v' u := by
    apply I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    simpa only [hv'] using hv
  have hsub : closure ({u} : Set I.subscheme) ⊆ closure ({v'} : Set I.subscheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr
      (specializes_iff_mem_closure.mp hvu)) isClosed_closure
  have hrev := hu.2 isIrreducible_singleton.closure hsub
  have huv : Specializes u v' := specializes_iff_mem_closure.mpr
    (hrev (subset_closure (Set.mem_singleton v')))
  have heq : v' = u := (hvu.antisymm huv).eq
  simpa only [I, ← hv', heq] using hfv

/-- Under a flat map, a prime pullback has support in the fibre over the input point. -/
theorem IntersectionProductScaf_flatPullbackPrime_image
    {U Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : U ⟶ Z) [Flat f.left] (z : Z.left) (u : U.left)
    (hu : ccm3_flatPullbackPrime f.left z u ≠ 0) : f.left u = z := by
  obtain ⟨v, hv, hc⟩ := (ccm3_flatPullbackPrime_support f z u).mp hu
  rw [← hv]
  exact IntersectionProductScaf_inverseIdeal_component_image f.left
    (Flat.generalizingMap f.left) z v hc

/-- Members of a flat open prime family have representatives mapping to the input point. -/
theorem IntersectionProductScaf_openFamilyCycle_single_image
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) [Flat f.left] (z : Z.left) (w : W.left)
    (hw : IntersectionProductScaf_openFamilyCycle j f
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0) :
    ∃ u : U.left, j.left u = w ∧ f.left u = z := by
  rw [IntersectionProductScaf_openFamilyCycle,
    IntersectionProductScaf_flatPullback_single, IntersectionProductScaf_open_support] at hw
  obtain ⟨u, hu, hc⟩ := hw
  exact ⟨u, hu, IntersectionProductScaf_flatPullbackPrime_image f z u hc⟩

#print axioms IntersectionProductScaf_inverseIdeal_image
#print axioms IntersectionProductScaf_inverseIdeal_component_image
#print axioms IntersectionProductScaf_flatPullbackPrime_image
#print axioms IntersectionProductScaf_openFamilyCycle_single_image

/-- The coefficient of an extended inverse-image component is its generic local length. -/
theorem IntersectionProductScaf_openFamilyCycle_single_coeff
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) (u : (ccm3_inverseIdeal f.left z).subscheme)
    (hu : closure ({u} : Set (ccm3_inverseIdeal f.left z).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f.left z).subscheme) :
    IntersectionProductScaf_openFamilyCycle j f
      (Function.locallyFinsuppWithin.single z 1)
      (j.left ((ccm3_inverseIdeal f.left z).subschemeι u)) =
        ((ccm3_genericLength f.left z u).toNat : ℚ) := by
  rw [IntersectionProductScaf_openFamilyCycle,
    IntersectionProductScaf_flatPullback_single, IntersectionProductScaf_open_apply]
  exact ccm3_flatPullbackPrime_coeff f z u hu

/-- The actual extended family coefficient is the local length on the extended subscheme. -/
theorem IntersectionProductScaf_openFamilyCycle_extended_coeff
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) (u : (ccm3_inverseIdeal f.left z).subscheme)
    (hu : closure ({u} : Set (ccm3_inverseIdeal f.left z).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f.left z).subscheme) :
    let I := ccm3_inverseIdeal f.left z
    let v := I.subschemeMap (I.map j.left) j.left le_rfl u
    IntersectionProductScaf_openFamilyCycle j f
      (Function.locallyFinsuppWithin.single z 1) (j.left (I.subschemeι u)) =
        ((Module.length ((I.map j.left).subscheme.presheaf.stalk v)
          ((I.map j.left).subscheme.presheaf.stalk v)).toNat : ℚ) := by
  dsimp only
  rw [IntersectionProductScaf_openFamilyCycle_single_coeff j f z u hu]
  exact congrArg (fun l : ℕ∞ => (l.toNat : ℚ))
    (IntersectionProductScaf_open_ideal_length j.left (ccm3_inverseIdeal f.left z) u)

#print axioms IntersectionProductScaf_openFamilyCycle_extended_coeff

/-- The explicit family has exactly the component support of the extended inverse-image subscheme. -/
theorem IntersectionProductScaf_openFamilyCycle_extended_support
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) (w : W.left) :
    let I := ccm3_inverseIdeal f.left z
    IntersectionProductScaf_openFamilyCycle j f
      (Function.locallyFinsuppWithin.single z 1) w ≠ 0 ↔
        ∃ v : (I.map j.left).subscheme, (I.map j.left).subschemeι v = w ∧
          closure ({v} : Set (I.map j.left).subscheme) ∈
            irreducibleComponents (I.map j.left).subscheme := by
  let I := ccm3_inverseIdeal f.left z
  let e := I.subschemeMap (I.map j.left) j.left le_rfl
  have he (u : I.subscheme) : (I.map j.left).subschemeι (e u) = j.left (I.subschemeι u) :=
    congrArg (fun g : I.subscheme ⟶ W.left => g u)
      (I.subschemeMap_subschemeι (I.map j.left) j.left le_rfl)
  constructor
  · intro hw
    obtain ⟨u, hu, hcomp⟩ :=
      (IntersectionProductScaf_openFamilyCycle_single_support j f z w).mp hw
    exact ⟨e u, (he u).trans hu, IntersectionProductScaf_open_ideal_component j.left I u hcomp⟩
  · rintro ⟨v, hv, hcomp⟩
    obtain ⟨u, hu, hev⟩ := IntersectionProductScaf_dense_component_preimage e
      (IntersectionProductScaf_open_ideal_dense j.left I)
      (ccm3_inverse_components_finite f z) v hcomp
    apply (IntersectionProductScaf_openFamilyCycle_single_support j f z w).mpr
    exact ⟨u, (he u).symm.trans ((congrArg (I.map j.left).subschemeι hev).trans hv), hu⟩

#print axioms IntersectionProductScaf_openFamilyCycle_extended_support

/-- Every component of the extended subscheme has its generic local length as family coefficient. -/
theorem IntersectionProductScaf_openFamilyCycle_extended_component_coeff
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left)
    (v : ((ccm3_inverseIdeal f.left z).map j.left).subscheme)
    (hv : closure ({v} : Set ((ccm3_inverseIdeal f.left z).map j.left).subscheme) ∈
      irreducibleComponents ((ccm3_inverseIdeal f.left z).map j.left).subscheme) :
    IntersectionProductScaf_openFamilyCycle j f (Function.locallyFinsuppWithin.single z 1)
        (((ccm3_inverseIdeal f.left z).map j.left).subschemeι v) =
      ((Module.length (((ccm3_inverseIdeal f.left z).map j.left).subscheme.presheaf.stalk v)
        (((ccm3_inverseIdeal f.left z).map j.left).subscheme.presheaf.stalk v)).toNat : ℚ) := by
  let I := ccm3_inverseIdeal f.left z
  let e := I.subschemeMap (I.map j.left) j.left le_rfl
  obtain ⟨u, hu, hev⟩ := IntersectionProductScaf_dense_component_preimage e
    (IntersectionProductScaf_open_ideal_dense j.left I)
    (ccm3_inverse_components_finite f z) v hv
  have he : (I.map j.left).subschemeι (e u) = j.left (I.subschemeι u) :=
    congrArg (fun g : I.subscheme ⟶ W.left => g u)
      (I.subschemeMap_subschemeι (I.map j.left) j.left le_rfl)
  have hw : j.left (I.subschemeι u) = (I.map j.left).subschemeι v :=
    he.symm.trans (congrArg (I.map j.left).subschemeι hev)
  have hc := IntersectionProductScaf_openFamilyCycle_extended_coeff j f z u hu
  change IntersectionProductScaf_openFamilyCycle j f (Function.locallyFinsuppWithin.single z 1)
      (j.left (I.subschemeι u)) =
    ((Module.length ((I.map j.left).subscheme.presheaf.stalk (e u))
      ((I.map j.left).subscheme.presheaf.stalk (e u))).toNat : ℚ) at hc
  rw [hw] at hc
  exact hc.trans (congrArg (fun x : (I.map j.left).subscheme =>
    ((Module.length ((I.map j.left).subscheme.presheaf.stalk x)
      ((I.map j.left).subscheme.presheaf.stalk x)).toNat : ℚ)) hev)

#print axioms IntersectionProductScaf_openFamilyCycle_extended_component_coeff

/-- With finitely many component points, the fundamental cycle is their finite sum. -/
theorem IntersectionProductScaf_fundCycle_eq_sum {V W : Scheme}
    (i : V ⟶ W) (hfin : (genericPoints V).Finite) :
    a2g_fundCycle i = ∑ v ∈ hfin.toFinset,
      Function.locallyFinsuppWithin.single (i v)
        ((Module.length (V.presheaf.stalk v) (V.presheaf.stalk v)).toNat : ℚ) := by
  classical
  rw [a2g_fundCycle, finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · apply Finset.sum_congr rfl
    intro v hv
    exact ite_eq_left (hfin.mem_toFinset.mp hv)
  · intro v hv
    by_contra hn
    have hg : v ∉ genericPoints V := fun h => hn (hfin.mem_toFinset.mpr h)
    change (if v ∈ genericPoints V then _ else 0) ≠ 0 at hv
    exact hv (ite_eq_right hg)

#print axioms IntersectionProductScaf_fundCycle_eq_sum

/-- The explicit prime family is the fundamental cycle of its extended inverse-image ideal. -/
theorem IntersectionProductScaf_openFamilyCycle_eq_fundCycle
    {U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (z : Z.left) :
    IntersectionProductScaf_openFamilyCycle j f (Function.locallyFinsuppWithin.single z 1) =
      a2g_fundCycle ((ccm3_inverseIdeal f.left z).map j.left).subschemeι := by
  classical
  let I := ccm3_inverseIdeal f.left z
  let J := I.map j.left
  let e := I.subschemeMap J j.left le_rfl
  have hI : (genericPoints I.subscheme).Finite := ccm3_inverse_components_finite f z
  have hJ : (genericPoints J.subscheme).Finite := (hI.image e).subset (by
    intro v hv
    obtain ⟨u, hu, hev⟩ := IntersectionProductScaf_dense_component_preimage e
      (IntersectionProductScaf_open_ideal_dense j.left I) hI v hv
    exact ⟨u, hu, hev⟩)
  rw [IntersectionProductScaf_fundCycle_eq_sum _ hJ]
  ext w
  by_cases hw : ∃ v : J.subscheme, J.subschemeι v = w ∧ v ∈ genericPoints J.subscheme
  · obtain ⟨v, rfl, hv⟩ := hw
    rw [IntersectionProductScaf_openFamilyCycle_extended_component_coeff j f z v hv,
      a3m_sum_apply, Finset.sum_eq_single v]
    · rw [Function.locallyFinsuppWithin.single_apply, ite_eq_left (by rfl)]
    · intro v' _ hne
      have hi : J.subschemeι v ≠ J.subschemeι v' := by
        intro hh
        exact hne ((J.subschemeι.isClosedEmbedding.injective hh).symm)
      rw [Function.locallyFinsuppWithin.single_apply]
      exact ite_eq_right hi
    · intro hn
      exact (hn (hJ.mem_toFinset.mpr hv)).elim
  · have hz : IntersectionProductScaf_openFamilyCycle j f
        (Function.locallyFinsuppWithin.single z 1) w = 0 := by
      by_contra hn
      exact hw ((IntersectionProductScaf_openFamilyCycle_extended_support j f z w).mp hn)
    rw [hz, a3m_sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hi : w ≠ J.subschemeι v := by
      intro hh
      exact hw ⟨v, hh.symm, hJ.mem_toFinset.mp hv⟩
    rw [Function.locallyFinsuppWithin.single_apply]
    exact ite_eq_right hi

#print axioms IntersectionProductScaf_openFamilyCycle_eq_fundCycle



/-- Pushing a prime into an open family multiplies its inverse image by the residue degree. -/
theorem IntersectionProductScaf_openFamilyCycle_push_single
    {V U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (g : V ⟶ Z) [QuasiCompact g.left] (v : V.left) :
    IntersectionProductScaf_openFamilyCycle j f
        (a1p_pushforward g.left (Function.locallyFinsuppWithin.single v 1)) =
      a3m_smul (a1p_degree g.left v : ℚ)
        (IntersectionProductScaf_openFamilyCycle j f
          (Function.locallyFinsuppWithin.single (g.left v) 1)) := by
  rw [a1p_pushforward_single, one_mul]
  have hs : (Function.locallyFinsuppWithin.single (g.left v)
      (a1p_degree g.left v : ℚ) : AlgebraicCycle Z.left ℚ) =
      a3m_smul (a1p_degree g.left v : ℚ)
        (Function.locallyFinsuppWithin.single (g.left v) 1) := by
    ext z
    simp only [a3m_smul_apply, Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp only [mul_one, mul_zero]
  rw [hs, IntersectionProductScaf_openFamilyCycle_smul]

/-- Every member over a pushed prime maps to a specialization of its image point. -/
theorem IntersectionProductScaf_openFamilyCycle_push_single_specializes
    {V U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (g : V ⟶ Z) [QuasiCompact g.left] (v : V.left) (w : W.left)
    (hw : IntersectionProductScaf_openFamilyCycle j f
      (a1p_pushforward g.left (Function.locallyFinsuppWithin.single v 1)) w ≠ 0) :
    ∃ u : U.left, j.left u = w ∧ g.left v ⤳ f.left u := by
  rw [IntersectionProductScaf_openFamilyCycle_push_single, a3m_smul_apply] at hw
  obtain ⟨u, hu, _⟩ :=
    (IntersectionProductScaf_openFamilyCycle_single_support j f (g.left v) w).mp
      (mul_ne_zero_iff.mp hw).2
  exact ⟨_, hu, specializes_iff_mem_closure.mpr
    (IntersectionProductScaf_inverseIdeal_image f.left (g.left v) u)⟩

#print axioms IntersectionProductScaf_openFamilyCycle_push_single_specializes

/-- A member over a pushed prime maps to its image point when the family map is generalizing. -/
theorem IntersectionProductScaf_openFamilyCycle_push_single_image
    {V U Z W : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (j : U ⟶ W) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (f : U ⟶ Z) (hf : GeneralizingMap f.left)
    (g : V ⟶ Z) [QuasiCompact g.left] (v : V.left) (w : W.left)
    (hw : IntersectionProductScaf_openFamilyCycle j f
      (a1p_pushforward g.left (Function.locallyFinsuppWithin.single v 1)) w ≠ 0) :
    ∃ u : U.left, j.left u = w ∧ f.left u = g.left v := by
  rw [IntersectionProductScaf_openFamilyCycle_push_single, a3m_smul_apply] at hw
  have hc := (mul_ne_zero_iff.mp hw).2
  obtain ⟨u, hu, hg⟩ :=
    (IntersectionProductScaf_openFamilyCycle_single_support j f (g.left v) w).mp hc
  exact ⟨_, hu, IntersectionProductScaf_inverseIdeal_component_image f.left hf _ u hg⟩

#print axioms IntersectionProductScaf_openFamilyCycle_single_coeff
#print axioms IntersectionProductScaf_openFamilyCycle_push_single
#print axioms IntersectionProductScaf_openFamilyCycle_push_single_image

end HodgeLean.Adapters
