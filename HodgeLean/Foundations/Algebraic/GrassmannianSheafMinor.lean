module

public import HodgeLean.Foundations.Algebraic.GrassmannianSheafChart

@[expose] public section

/-! # Sheaves on the Grassmannian: epimorphisms of free sheaves have invertible minors locally

A `k × n` matrix over a field whose rows are linearly independent has an invertible `k × k`
minor on some `k` columns. If the morphism of free sheaves `𝒪ⁿ ⟶ 𝒪ᵏ` of a matrix `Y` on a scheme
is an epimorphism, then near every point `x` some `k × k` minor of `Y` is invertible: otherwise,
pulled back to the residue field at `x`, the matrix would have a nonzero row vector in its left
kernel, and the morphism of that row vector would be a nonzero morphism killing an epimorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ}

theorem f5sheaf_epi_matHom_of_mul_eq_one {X : Scheme.{0}} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (N : Matrix κ ι Γ(X, ⊤)) (S : Matrix ι κ Γ(X, ⊤)) (h : N * S = 1) :
    Epi (f5sheaf_matHom N) := by
  have : IsSplitEpi (f5sheaf_matHom N) :=
    ⟨⟨f5sheaf_matHom S, by rw [f5sheaf_matHom_comp, h, f5sheaf_matHom_one]⟩⟩
  infer_instance

/-- The `n × k` matrix selecting the columns `I`.
Source: Bourbaki, Algèbre, Ch. II, §10. -/
def f5sheaf_selMat {A : Type} [CommRing A] (I : f5_PluckerIndex k n) : Matrix (Fin n) (Fin k) A :=
  Matrix.of fun j b => if j = I.1.orderEmbOfFin I.2 b then 1 else 0

theorem f5sheaf_normMat_mul_selMat {A : Type} [CommRing A] (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → A) : f5rep_normMat I y * f5sheaf_selMat (A := A) I = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (I.1.orderEmbOfFin I.2 b)]
  · rw [f5sheaf_selMat, Matrix.of_apply, ite_eq_left rfl, mul_one, f5rep_normMat_orderEmb,
      Matrix.one_apply]
    simp only [eq_comm]
  · intro j _ hj
    rw [f5sheaf_selMat, Matrix.of_apply, ite_eq_right hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

instance f5sheaf_epi_matHom_normMat {X : Scheme.{0}} (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → Γ(X, ⊤)) : Epi (f5sheaf_matHom (f5rep_normMat I y)) :=
  f5sheaf_epi_matHom_of_mul_eq_one _ _ (f5sheaf_normMat_mul_selMat I y)


/-! ### Linear algebra over a field -/

/-- A matrix over a field with linearly independent rows has an invertible maximal minor. -/
theorem f5sheaf_exists_isUnit_minor {K : Type} [Field K] (A : Matrix (Fin k) (Fin n) K)
    (hA : ∀ v : Fin k → K, Matrix.vecMul v A = 0 → v = 0) :
    ∃ I : f5_PluckerIndex k n, IsUnit (f5rep_cols A I).det := by
  classical
  set c : Fin n → (Fin k → K) := fun j a => A a j with hc
  have hspan : Submodule.span K (Set.range c) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set v : Fin k → K := fun a => f (Pi.single a 1)
    have hcj : ∀ j, c j = ∑ a, A a j • (Pi.single a 1 : Fin k → K) := by
      intro j; ext b; simp [c, Pi.single_apply]
    have hv : Matrix.vecMul v A = 0 := by
      ext j
      have h0 : f (c j) = 0 := hle (Submodule.subset_span ⟨j, rfl⟩)
      rw [hcj, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [Matrix.vecMul, dotProduct, v, mul_comm] using h0
    have hv0 := hA v hv
    apply hf0
    apply LinearMap.pi_ext
    intro a x
    have : f (Pi.single a 1) = 0 := congrFun hv0 a
    rw [show (Pi.single a x : Fin k → K) = x • Pi.single a 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, this, smul_zero]
    rfl
  obtain ⟨ι', a, ha, hspan', hli⟩ := exists_linearIndependent' K c
  rw [hspan] at hspan'
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = k := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hli hspan'.ge), Module.finrank_fin_fun]
  let I : f5_PluckerIndex k n := ⟨Finset.univ.map ⟨a, ha⟩, by simp [hcard]⟩
  refine ⟨I, ?_⟩
  have hr : (Set.range fun b : Fin k => c (I.1.orderEmbOfFin I.2 b)) = Set.range (c ∘ a) := by
    rw [show (fun b : Fin k => c (I.1.orderEmbOfFin I.2 b)) = c ∘ (I.1.orderEmbOfFin I.2) from rfl,
      Set.range_comp, Finset.range_orderEmbOfFin, Set.range_comp]
    simp [I]
  have hli' : LinearIndependent K fun b : Fin k => c (I.1.orderEmbOfFin I.2 b) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [hr, hspan']
    · rw [Fintype.card_fin, Module.finrank_fin_fun]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  convert hli' using 1
  funext b a
  rfl


/-! ### Minors near a point -/

theorem f5sheaf_residue_appTop {U : Scheme.{0}} (x : U) :
    (U.fromSpecResidueField x).appTop ≫ (Scheme.ΓSpecIso (U.residueField x)).hom =
      U.presheaf.germ ⊤ x trivial ≫ U.residue x := by
  rw [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop,
    Category.assoc, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
  have : (Spec (U.presheaf.stalk x)).presheaf.map (homOfLE (le_top : (⊤ : (Spec
      (U.presheaf.stalk x)).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE (le_top : (⊤ : (Spec (U.presheaf.stalk x)).Opens) ≤ ⊤)) = 𝟙 _ from rfl]
    exact (Spec (U.presheaf.stalk x)).presheaf.map_id _
  rw [reassoc_of% this, Iso.inv_hom_id_assoc]

theorem f5sheaf_mem_basicOpen_of_residue {U : Scheme.{0}} (x : U) (a : Γ(U, ⊤))
    (h : IsUnit (((U.fromSpecResidueField x).appTop ≫
      (Scheme.ΓSpecIso (U.residueField x)).hom) a)) : x ∈ U.basicOpen a := by
  rw [f5sheaf_residue_appTop, CommRingCat.comp_apply] at h
  rw [Scheme.mem_basicOpen U a x trivial]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h.ne_zero

/-- Near every point, an epimorphism of free sheaves of ranks `n ⟶ k` given by a matrix has an
invertible maximal minor. -/
theorem f5sheaf_exists_minor_mem {U : Scheme.{0}} (Y : Matrix (Fin k) (Fin n) Γ(U, ⊤))
    [Epi (f5sheaf_matHom Y)] (x : U) :
    ∃ I : f5_PluckerIndex k n, x ∈ U.basicOpen (f5rep_cols Y I).det := by
  classical
  set p := U.fromSpecResidueField x
  set χ := (p.appTop ≫ (Scheme.ΓSpecIso (U.residueField x)).hom).hom
  by_contra hno
  push Not at hno
  have hdet : ∀ I, (f5rep_cols (Y.map χ) I).det = 0 := by
    intro I
    by_contra hne
    have hc : f5rep_cols (Y.map χ) I = (f5rep_cols Y I).map χ := rfl
    have hm := RingHom.map_det χ (f5rep_cols Y I)
    rw [show χ.mapMatrix (f5rep_cols Y I) = (f5rep_cols Y I).map χ from rfl] at hm
    rw [hc, ← hm] at hne
    exact hno I (f5sheaf_mem_basicOpen_of_residue x _ (Ne.isUnit hne))
  have hrows : ¬ ∀ v, Matrix.vecMul v (Y.map χ) = 0 → v = 0 := by
    intro h
    obtain ⟨I, hI⟩ := f5sheaf_exists_isUnit_minor _ h
    rw [hdet I] at hI
    exact not_isUnit_zero hI
  push Not at hrows
  obtain ⟨v, hv, hv0⟩ := hrows
  obtain ⟨e, he⟩ := f5sheaf_pb_matHom p Y
  have : Epi (f5sheaf_pb p (f5sheaf_matHom Y)) := by
    unfold f5sheaf_pb; infer_instance
  have hepi : Epi (f5sheaf_matHom (f5sheaf_matPullback p Y)) := by
    rw [← he]; infer_instance
  set ψ := Scheme.ΓSpecIso (U.residueField x)
  set R : Matrix (Fin 1) (Fin k) Γ(Spec (U.residueField x), ⊤) :=
    Matrix.of fun _ a => ψ.inv (v a)
  have hR : R * f5sheaf_matPullback p Y = 0 := by
    ext i j
    apply (ConcreteCategory.injective_of_mono_of_preservesPullback ψ.hom)
    rw [Matrix.zero_apply, map_zero, Matrix.mul_apply, map_sum]
    have := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [R, Matrix.of_apply, f5sheaf_matPullback, Matrix.map_apply, map_mul]
    rw [← CommRingCat.comp_apply ψ.inv, Iso.inv_hom_id, CommRingCat.id_apply]
    rfl
  have hR0 : f5sheaf_matHom R = 0 := by
    rw [← cancel_epi (f5sheaf_matHom (f5sheaf_matPullback p Y)), f5sheaf_matHom_comp, hR,
      f5sheaf_matHom_zero, comp_zero]
  rw [← f5sheaf_matHom_zero] at hR0
  have hR0' := f5sheaf_matHom_injective hR0
  apply hv0
  funext a
  have := congrFun (congrFun hR0' 0) a
  simp only [R, Matrix.of_apply, Matrix.zero_apply] at this
  have h2 := congrArg ψ.hom this
  rw [← CommRingCat.comp_apply ψ.inv, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at h2
  exact h2

end HodgeLean.Foundations.Algebraic
