module

public import HodgeLean.Foundations.Abdulali.RationalCentralizer
public import HodgeLean.Foundations.Abdulali.SkewBilinearMatrix
public import HodgeLean.Foundations.Library.Lie.SpecialOrthogonalSimple
public import HodgeLean.Foundations.Program.MilneTensorOrbit
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

public section

/-! # Ideals of the quaternionic skew centralizer

The orthogonal normal form carries the complexified skew centralizer to the skew
matrices in six coordinates, and commutator-stable subspaces to Lie ideals.
-/

open scoped TensorProduct Quaternion Matrix

namespace HodgeLean.Foundations.Abdulali.QuaternionCentralizerSimpleProofs

open LieAlgebra.Orthogonal HodgeLean.Foundations.Library.Lie HodgeLean.Foundations.Program

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A commutator-stable subspace of the image of the six-coordinate skew matrices
under an algebra map is zero or the whole image. -/
private theorem skew_image_ideal {A : Type*} [Ring A] [Algebra ℂ A]
    (Φ : Matrix (Fin 6) (Fin 6) ℂ →ₐ[ℂ] A) (S I : Submodule ℂ A)
    (hS : ∀ X, X ∈ S ↔ ∃ M : Matrix (Fin 6) (Fin 6) ℂ, Mᵀ = -M ∧ Φ M = X)
    (hI : I ≤ S) (hBracket : ∀ X ∈ S, ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ I = S := by
  let J : LieIdeal ℂ (so (Fin 6) ℂ) :=
    { (I.comap Φ.toLinearMap).comap (so (Fin 6) ℂ).toSubmodule.subtype with
      lie_mem := by
        intro X Y hY
        have hX : Φ X.val ∈ S := (hS _).mpr ⟨X.val, (mem_so (Fin 6) ℂ X.val).mp X.property, rfl⟩
        have hY' : Φ Y.val ∈ I := hY
        have h := hBracket _ hX _ hY'
        rw [← map_mul, ← map_mul, ← map_sub] at h
        exact h }
  have hJ (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : M ∈ so (Fin 6) ℂ) :
      (⟨M, hM⟩ : so (Fin 6) ℂ) ∈ J ↔ Φ M ∈ I := Iff.rfl
  rcases pel_so6_isSimple_aux.eq_bot_or_eq_top J with h | h
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun Y hY => ?_)
    obtain ⟨M, hM, rfl⟩ := (hS Y).mp (hI hY)
    have hMem := (hJ M ((mem_so (Fin 6) ℂ M).mpr hM)).mpr hY
    rw [h, LieSubmodule.mem_bot] at hMem
    have hZero : M = 0 := congrArg Subtype.val hMem
    rw [hZero, map_zero]
  · refine Or.inr (le_antisymm hI fun X hX => ?_)
    obtain ⟨M, hM, rfl⟩ := (hS X).mp hX
    refine (hJ M ((mem_so (Fin 6) ℂ M).mpr hM)).mp ?_
    rw [h]
    exact LieSubmodule.mem_top _

/-- A nondegenerate symmetric form in six coordinates is the dot product after a
change of coordinates. -/
private theorem exists_dot_coordinates (B : LinearMap.BilinForm ℂ (Fin 6 → ℂ))
    (hs : B.IsSymm) (hB : B.Nondegenerate) :
    ∃ g : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ), ∀ u v, B (g.symm u) (g.symm v) = u ⬝ᵥ v := by
  have hOne : (Matrix.toBilin' (1 : Matrix (Fin 6) (Fin 6) ℂ)).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      (by rw [Matrix.det_one]; exact one_ne_zero)
  have hOneSymm (u v : Fin 6 → ℂ) :
      Matrix.toBilin' (1 : Matrix (Fin 6) (Fin 6) ℂ) u v =
        Matrix.toBilin' (1 : Matrix (Fin 6) (Fin 6) ℂ) v u := by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.one_mulVec, Matrix.one_mulVec,
      dotProduct_comm]
  obtain ⟨g, hg⟩ := m1b_symmetric_forms_same_orbit B _ hB hOne hs.eq hOneSymm
  refine ⟨g, fun u v => ?_⟩
  have h := LinearMap.congr_fun (LinearMap.congr_fun hg u) v
  rw [Matrix.toBilin'_apply', Matrix.one_mulVec] at h
  exact h

/-- In dot-product coordinates the skew equation says that the matrix is skew. -/
private theorem skew_iff_transpose (B : LinearMap.BilinForm ℂ (Fin 6 → ℂ))
    (g : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)) (hg : ∀ u v, B (g.symm u) (g.symm v) = u ⬝ᵥ v)
    (M : Matrix (Fin 6) (Fin 6) ℂ) :
    (∀ u v, B (g.symm.conj (Matrix.toLin' M) u) v + B u (g.symm.conj (Matrix.toLin' M) v) = 0) ↔
      Mᵀ = -M := by
  let C : LinearMap.BilinForm ℂ (Fin 6 → ℂ) :=
    B.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap
  have hC (u v : Fin 6 → ℂ) : C u v = B (g.symm u) (g.symm v) := rfl
  have hMatrix : LinearMap.toMatrix₂' ℂ C = 1 := by
    ext i j
    rw [LinearMap.toMatrix₂'_apply, hC, hg, dotProduct_single_one, Matrix.one_apply,
      Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hT (u : Fin 6 → ℂ) :
      g.symm.conj (Matrix.toLin' M) (g.symm u) = g.symm (Matrix.toLin' M u) := by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  have h := skew_iff_matrix C (Matrix.toLin' M)
  rw [hMatrix, LinearMap.toMatrix'_toLin', Matrix.mul_one, Matrix.one_mul,
    add_eq_zero_iff_eq_neg] at h
  rw [← h]
  constructor
  · intro hSkew u v
    have h' := hSkew (g.symm u) (g.symm v)
    rw [hT, hT] at h'
    exact h'
  · intro hSkew u v
    have h' := hSkew (g u) (g v)
    rw [hC, hC, ← hT, ← hT, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h'
    exact h'

/-- An operator is determined by its action on the second tensor factor. -/
private theorem lTensor_injective_fin_two {T T' : Module.End ℂ (Fin 6 → ℂ)}
    (h : T.lTensor (Fin 2 → ℂ) = T'.lTensor (Fin 2 → ℂ)) : T = T' := by
  rw [← sub_eq_zero, Module.FaithfullyFlat.zero_iff_lTensor_zero ℂ (Fin 2 → ℂ),
    LinearMap.lTensor_sub, h, sub_self]

/-- Body of `rational_quaternion_skew_centralizer_ideal`.
Source: Abdulali, Internat. J. Math. 10 (1999), 667–675, §4, p. 673. -/
theorem rational_quaternion_skew_centralizer_ideal_aux
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : Module.finrank ℚ V = 12) (b : ℚ) (hb : b ≠ 0)
    (ρ : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] Module.End ℚ V)
    (E : LinearMap.BilinForm ℚ V) (hAlt : E.IsAlt) (hnd : E.Nondegenerate)
    (hadj : ∀ q z w, E (ρ q z) w = E z (ρ (star q) w))
    (I : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] V)))
    (hI : I ≤ complexSpan (skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)))
    (hBracket : ∀ X ∈ complexSpan (skewCentralizerOfFamily E
        fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)),
      ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ I = complexSpan (skewCentralizerOfFamily E
      fun i => ρ (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i)) := by
  obtain ⟨-, -, e, B, -, -, -, hs, hB, -, -, hCentral⟩ :=
    rational_quaternion_skew_centralizer hdim b hb ρ E hAlt hnd hadj
  obtain ⟨g, hg⟩ := exists_dot_coordinates B hs hB
  let Φ : Matrix (Fin 6) (Fin 6) ℂ →ₐ[ℂ] Module.End ℂ (ℂ ⊗[ℚ] V) :=
    (e.conjAlgEquiv ℂ).toAlgHom.comp
      ((Module.End.lTensorAlgHom ℂ (Fin 6 → ℂ) (Fin 2 → ℂ)).comp
        ((g.symm.conjAlgEquiv ℂ).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom))
  have hΦ (M : Matrix (Fin 6) (Fin 6) ℂ) :
      Φ M = e.conj ((g.symm.conj (Matrix.toLin' M)).lTensor (Fin 2 → ℂ)) := rfl
  refine skew_image_ideal Φ _ I (fun X => ?_) hI hBracket
  rw [hCentral X]
  constructor
  · rintro ⟨T, ⟨hT, hX⟩, -⟩
    have hMatrix : g.symm.conj (Matrix.toLin' (LinearMap.toMatrix' (g.conj T))) = T := by
      rw [Matrix.toLin'_toMatrix']
      exact LinearEquiv.conj_symm_conj g T
    refine ⟨LinearMap.toMatrix' (g.conj T), ?_, ?_⟩
    · rw [← skew_iff_transpose B g hg, hMatrix]
      exact hT
    · rw [hΦ, hMatrix, ← hX]
      exact LinearEquiv.conj_conj_symm e X
  · rintro ⟨M, hM, rfl⟩
    have hX : e.symm.conj (Φ M) =
        (g.symm.conj (Matrix.toLin' M)).lTensor (Fin 2 → ℂ) := by
      rw [hΦ]
      exact LinearEquiv.conj_symm_conj e _
    exact ⟨g.symm.conj (Matrix.toLin' M), ⟨(skew_iff_transpose B g hg M).mpr hM, hX⟩,
      fun T hT => lTensor_injective_fin_two (hT.2.symm.trans hX)⟩

end HodgeLean.Foundations.Abdulali.QuaternionCentralizerSimpleProofs
