module

public import HodgeLean.Foundations.Library.Algebra.HopfCartier
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Finite commutative group schemes over a field of characteristic zero are étale

The FLT port supplies, for a finite flat commutative group object `H` over `Spec k`, a
finite Hopf algebra `A` whose `k`-algebra maps to every `k`-algebra `L` are the `L`-points
of `H`, naturally in `L`. Since `H` is affine, the naturality identifies `A` with the
global sections of `H` as `k`-algebras. Cartier's theorem makes `A` étale over `k`, hence
`H` is étale over `Spec k`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory WithConv

namespace HodgeLean.Foundations.Library.AlgebraicGeometry.FiniteGrpObjEtale

universe u

/-- A finite commutative group object over the spectrum of a field of characteristic zero
is étale over it.

Source: Edixhoven, van der Geer and Moonen, *Abelian Varieties* (preliminary book version),
Ch. 3, Theorem (3.20) (Cartier), checked against source. -/
theorem etale_hom_of_isFinite_of_charZero {k : Type u} [Field k] [CharZero k]
    (H : Over (Spec (CommRingCat.of k))) [GrpObj H] [IsCommMonObj H] [IsFinite H.hom] :
    Etale H.hom := by
  haveI : Flat H.hom := inferInstance
  obtain ⟨A, _, _, hfin, -, -, e, -, he⟩ := exists_hopfAlgebra_flat_of_grpObj_over_spec k H
  haveI : Module.Finite k A := hfin
  haveI : Algebra.Etale k A :=
    HodgeLean.Foundations.Library.Algebra.HopfCartier.etale_of_finite_of_charZero
  haveI : IsAffine H.left := isAffine_of_isAffineHom H.hom
  set B : CommRingCat.{u} := Γ(H.left, ⊤) with hBdef
  let ι : CommRingCat.of k ⟶ B := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ H.hom.appTop
  letI : Algebra k B := ι.hom.toAlgebra
  have htri : H.left.isoSpec.inv ≫ H.hom = Spec.map ι := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have hH : H.hom = H.left.isoSpec.hom ≫ Spec.map ι := by
    rw [← htri, Iso.hom_inv_id_assoc]
  let p₀ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) ⟶ H :=
    Over.homMk H.left.isoSpec.inv htri
  let φ₀ : A →ₐ[k] B := ((e B).symm p₀).ofConv
  let ψ := e A (toConv (AlgHom.id k A))
  -- The point `p₀` is the pullback of the universal point `ψ` along `φ₀`.
  have h1 : H.left.isoSpec.inv = Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫ ψ.left := by
    have h := he A B φ₀ (toConv (AlgHom.id k A))
    simp only [ofConv_toConv, AlgHom.comp_id, φ₀, toConv_ofConv,
      Equiv.apply_symm_apply] at h
    exact h
  -- The universal point read on global sections.
  let χ' : B ⟶ CommRingCat.of A :=
    Spec.preimage (ψ.left ≫ H.left.isoSpec.hom : Spec (CommRingCat.of A) ⟶ Spec B)
  have hχ : Spec.map χ' = ψ.left ≫ H.left.isoSpec.hom := Spec.map_preimage _
  have hχk : ι ≫ χ' = CommRingCat.ofHom (algebraMap k A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hχ, Category.assoc, ← hH]
    exact Over.w ψ
  let χ : B →ₐ[k] A :=
    { χ'.hom with
      commutes' := fun r => congrArg (fun f => f.hom r) hχk }
  have h2 : χ.comp φ₀ = AlgHom.id k A := by
    apply WithConv.toConv_injective
    apply (e A).injective
    apply Over.OverMorphism.ext
    have h := he B A χ ((e B).symm p₀)
    rw [Equiv.apply_symm_apply] at h
    refine h.trans ?_
    change Spec.map χ' ≫ H.left.isoSpec.inv = ψ.left
    rw [hχ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : φ₀.comp χ = AlgHom.id k B := by
    have hid : χ' ≫ CommRingCat.ofHom φ₀.toRingHom = 𝟙 B := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχ, ← Category.assoc, ← h1, Iso.inv_hom_id]
      exact (Spec.map_id _).symm
    ext x
    exact congrArg (fun f => f.hom x) hid
  haveI : Algebra.Etale k B := Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom φ₀ χ h3 h2)
  have hιe : RingHom.Etale ι.hom := RingHom.etale_algebraMap.2 inferInstance
  haveI : Etale (Spec.map ι) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hιe
  rw [hH]
  infer_instance

end HodgeLean.Foundations.Library.AlgebraicGeometry.FiniteGrpObjEtale

#print axioms HodgeLean.Foundations.Library.AlgebraicGeometry.FiniteGrpObjEtale.etale_hom_of_isFinite_of_charZero
