module

public import HodgeLean.Foundations.Algebraic.GrassmannianDefs

@[expose] public section

/-! # Grassmannian representability: rank-one quotients

For `k = 1` the Plücker indices are the singletons, the minors are the entries `x_{0j}`, and the
Plücker map `p_{j} ↦ t x_{0j}` is injective. So the Plücker ring is the polynomial ring in `n`
degree-one variables, and the Grassmannian is projective space with `n` homogeneous coordinates.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjIso

variable {A B σ τ : Type} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

theorem f5rep_irrelevant_le_of_inverse (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : ∀ x, f (g x) = x) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  rw [← hfg x]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi (g.map_mem hx))

/-- A graded ring isomorphism induces an isomorphism of `Proj`.
Source: EGA II, §2.8 (functoriality of `Proj`). -/
def f5rep_projIsoOfInverse (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x) : Proj ℬ ≅ Proj 𝒜 where
  hom := Proj.map f (f5rep_irrelevant_le_of_inverse f g hfg)
  inv := Proj.map g (f5rep_irrelevant_le_of_inverse g f hgf)
  hom_inv_id := by
    rw [← Proj.map_comp]
    convert Proj.map_id (𝒜 := ℬ)
    exact GradedRingHom.ext hfg
  inv_hom_id := by
    rw [← Proj.map_comp]
    convert Proj.map_id (𝒜 := 𝒜)
    exact GradedRingHom.ext hgf

example (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    (f5rep_projIsoOfInverse f g hfg hgf).hom =
      Proj.map f (f5rep_irrelevant_le_of_inverse f g hfg) := rfl

end ProjIso


variable (n : ℕ)

/-- The singleton Plücker indices of rank one.
Source: EGA I, §9.8.2 (the case `k = 1`). -/
def f5rep_single : Fin n ≃ f5_PluckerIndex 1 n :=
  Equiv.ofBijective (fun j => ⟨{j}, Finset.card_singleton j⟩) (by
    constructor
    · intro i j h
      simpa using congrArg Subtype.val h
    · rintro ⟨I, hI⟩
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hI
      exact ⟨j, rfl⟩)

example (j : Fin n) : (f5rep_single n j).1 = {j} := rfl

/-- The rank-one Plücker map from the polynomial ring in `n` variables.
Source: EGA I, §9.8.2. -/
def f5rep_rankOneHom :
    MvPolynomial (Fin n) (ULift.{0} ℤ) →ₐ[ULift.{0} ℤ] f5_PluckerRing 1 n :=
  (f5_pluckerSurj 1 n).comp (renameEquiv _ (f5rep_single n)).toAlgHom

example (q : MvPolynomial (Fin n) (ULift.{0} ℤ)) :
    f5rep_rankOneHom n q = f5_pluckerSurj 1 n (renameEquiv _ (f5rep_single n) q) := rfl

/-- The left inverse of the rank-one Plücker map, `t ↦ 1`, `x_{0j} ↦ X j`.
Source: EGA I, §9.8.2. -/
def f5rep_rankOneRetract : f5_MatrixRing 1 n →ₐ[ULift.{0} ℤ] MvPolynomial (Fin n) (ULift.{0} ℤ) :=
  aeval fun o => o.elim 1 fun p => X p.2

example : f5rep_rankOneRetract n (X none) = 1 := by simp [f5rep_rankOneRetract]

theorem f5rep_rankOneRetract_comp (q : MvPolynomial (Fin n) (ULift.{0} ℤ)) :
    f5rep_rankOneRetract n (f5rep_rankOneHom n q).1 = q := by
  change ((f5rep_rankOneRetract n).comp ((f5_pluckerHom 1 n).range.val.comp
    (f5rep_rankOneHom n))) q = AlgHom.id (ULift.{0} ℤ) _ q
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
  have h : (f5_pluckerHom 1 n).range.val (f5rep_rankOneHom n (X j)) =
      f5_pluckerHom 1 n (X (f5rep_single n j)) := by
    simp only [f5rep_rankOneHom, AlgHom.comp_apply]
    rw [AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X]
    rfl
  rw [h, f5_pluckerHom, aeval_X, f5_minor, Matrix.det_unique]
  simp only [f5rep_rankOneRetract, map_mul, aeval_X, Option.elim_none, Option.elim_some, one_mul,
    Matrix.of_apply]
  congr 1
  exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem (s := {j}) _ _)

theorem f5rep_rankOneHom_bijective : Function.Bijective (f5rep_rankOneHom n) := by
  constructor
  · intro p q h
    rw [← f5rep_rankOneRetract_comp n p, ← f5rep_rankOneRetract_comp n q, h]
  · intro x
    obtain ⟨q, rfl⟩ := AlgHom.rangeRestrict_surjective (f5_pluckerHom 1 n) x
    refine ⟨(renameEquiv _ (f5rep_single n)).symm q, ?_⟩
    simp [f5rep_rankOneHom, f5_pluckerSurj]

/-- The rank-one Plücker map as a ring isomorphism.
Source: EGA I, §9.8.2. -/
def f5rep_rankOneEquiv : MvPolynomial (Fin n) (ULift.{0} ℤ) ≃+* f5_PluckerRing 1 n :=
  RingEquiv.ofBijective (f5rep_rankOneHom n) (f5rep_rankOneHom_bijective n)

example (q : MvPolynomial (Fin n) (ULift.{0} ℤ)) : f5rep_rankOneEquiv n q = f5rep_rankOneHom n q :=
  rfl

/-- The rank-one Plücker map as a graded ring map.
Source: EGA I, §9.8.2; EGA II, §2.1 (graded ring maps). -/
def f5rep_rankOneGraded :
    homogeneousSubmodule (Fin n) (ULift.{0} ℤ) →+*ᵍ f5_pluckerGrading 1 n where
  toRingHom := (f5rep_rankOneEquiv n).toRingHom
  map_mem {_ _} hq := ⟨_, (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hq).rename_isHomogeneous), rfl⟩

example (q) : f5rep_rankOneGraded n q = f5rep_rankOneHom n q := rfl

/-- The inverse of the rank-one Plücker map as a graded ring map.
Source: EGA I, §9.8.2; EGA II, §2.1 (graded ring maps). -/
def f5rep_rankOneGradedInv :
    f5_pluckerGrading 1 n →+*ᵍ homogeneousSubmodule (Fin n) (ULift.{0} ℤ) where
  toRingHom := (f5rep_rankOneEquiv n).symm.toRingHom
  map_mem {d x} hx := by
    obtain ⟨q, hq, rfl⟩ := hx
    have : f5_pluckerSurj 1 n q =
        f5rep_rankOneEquiv n ((renameEquiv _ (f5rep_single n)).symm q) := by
      simp [f5rep_rankOneEquiv, f5rep_rankOneHom]
    change (f5rep_rankOneEquiv n).symm (f5_pluckerSurj 1 n q) ∈ _
    rw [this, RingEquiv.symm_apply_apply]
    exact (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp hq).rename_isHomogeneous)

example (x) : f5rep_rankOneGradedInv n x = (f5rep_rankOneEquiv n).symm x := rfl

theorem f5rep_rank_one :
    Nonempty (f5_grassmannian 1 n ≅
      Over.mk (ProjectiveSpace.toBase (Fin n) (Spec (CommRingCat.of ℤ)))) := by
  have : IsIso (terminal.from (Spec (CommRingCat.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  exact ⟨Over.isoMk (f5rep_projIsoOfInverse (f5rep_rankOneGraded n) (f5rep_rankOneGradedInv n)
    (fun x => (f5rep_rankOneEquiv n).apply_symm_apply x)
    (fun x => (f5rep_rankOneEquiv n).symm_apply_apply x) ≪≫
    (asIso (pullback.snd (terminal.from (Spec (CommRingCat.of ℤ)))
      (terminal.from (Proj (homogeneousSubmodule (Fin n) (ULift.{0} ℤ)))))).symm)
    (specZIsTerminal.hom_ext _ _)⟩

end HodgeLean.Foundations.Algebraic
