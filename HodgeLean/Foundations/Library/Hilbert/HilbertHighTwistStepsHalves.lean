module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwistDefs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # The formal halves of the two high-twist chart statements (H-hilb U9)

The parts of `chartIdeal_highTwist_baseChange` and `chartIdeal_highTwist_generate` that hold in
every degree, with no Serre vanishing:
* `twistQuotient_finite`: every graded piece `(R[x]/J)_m` is a finite `R`-module;
* `chartIdeal_highTwist_baseChange_forward`: after a base change `t : T ⟶ H` into `U`, if
  `1 ⊗ [s] = 0` then `s` restricts to zero on every chart of `Z_T` (from the general
  `one_tmul_mkQ_eq_zero_imp`: a class with `1 ⊗ [x] = 0` dies under every compatible map to a
  `B`-algebra);
* `chartKIdeal_highTwist_generate_forward`: if `K` pulls back to zero along `t`, every element of
  `chartKIdeal` restricts to zero on every chart of `Z_T` (from the general
  `app_eq_zero_of_comap_eq_bot`: a section dying on `V(K)` pulls back to zero along a map `φ` with
  `K.comap φ = ⊥`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every graded piece `(R[x₀, …, x_d]/J)_m` is a finite `R`-module: it is a quotient of the
degree-`m` forms, which are spanned by the finitely many monomials of degree `m`. Source:
Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Prop. 5.15 (citation not checked against the
text); Mathlib `MvPolynomial.homogeneousSubmodule_fg`. -/
theorem twistQuotient_finite (R : Type*) [CommRing R] (d m : ℕ)
    (J : Ideal (MvPolynomial (Fin (d + 1)) R)) : Module.Finite R (twistQuotient R d m J) := by
  haveI : Module.Finite R (homogeneousSubmodule (Fin (d + 1)) R m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (d + 1)) R m)
  infer_instance

/-- A class `[x]` in `M/p` with `1 ⊗ [x] = 0` in `B ⊗_R M/p` dies under every additive map
`L : M → N` into a ring `N` that kills `p` and is `R`-linear through a ring map `β : B → N`.
Source: Bourbaki, Algebra I (1974), Ch. II §3.1 and §5.1 (universal property of the tensor product
and of scalar extension) (citation not checked against the text); Mathlib `TensorProduct.lift`. -/
theorem one_tmul_mkQ_eq_zero_imp {R B N M : Type*} [CommRing R] [CommRing B] [CommRing N]
    [Algebra R B] [AddCommGroup M] [Module R M] (P : Submodule R M) (β : B →+* N)
    (L : M →+ N) (hL : ∀ (r : R) (x : M), L (r • x) = β (algebraMap R B r) * L x)
    (hP : ∀ x ∈ P, L x = 0) (x : M) (hx : (1 : B) ⊗ₜ[R] P.mkQ x = 0) : L x = 0 := by
  letI : Module R N := Module.compHom N (β.comp (algebraMap R B))
  have hsmul : ∀ (r : R) (n : N), r • n = β (algebraMap R B r) * n := fun _ _ => rfl
  let L' : M →ₗ[R] N :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun r y => by rw [RingHom.id_apply, hsmul]; exact hL r y }
  let Lq : M ⧸ P →ₗ[R] N := P.liftQ L' fun y hy => hP y hy
  let b : B →ₗ[R] M ⧸ P →ₗ[R] N :=
    LinearMap.mk₂ R (fun c y => β c * Lq y)
      (fun c₁ c₂ y => by rw [map_add, add_mul])
      (fun r c y => by
        rw [hsmul, Algebra.smul_def, map_mul, mul_assoc])
      (fun c y₁ y₂ => by rw [map_add, mul_add])
      (fun r c y => by
        rw [map_smul, hsmul, hsmul, mul_left_comm])
  have h1 : TensorProduct.lift b ((1 : B) ⊗ₜ[R] P.mkQ x) = L x := by
    rw [TensorProduct.lift.tmul]
    show β 1 * Lq (P.mkQ x) = L x
    rw [map_one, one_mul]
    rfl
  rw [← h1, hx, map_zero]

/-- A section `g` over `W` that dies on the closed subscheme `V(K)` pulls back to zero along every
morphism `φ` with `K.comap φ = ⊥`: the pulled-back closed immersion is then an isomorphism.
Source: Stacks Project (2026), Tag 01JU, Lemma 26.17.6 (base change of a closed immersion is the
closed immersion of the inverse image ideal) (citation not checked against the text); Mathlib
`AlgebraicGeometry.Scheme.IdealSheafData.comap`. -/
theorem app_eq_zero_of_comap_eq_bot {X Y : Scheme.{0}} (φ : X ⟶ Y) (K : Y.IdealSheafData)
    (hK : K.comap φ = ⊥) (W : Y.Opens) (g : Γ(Y, W))
    (hg : (K.subschemeι.app W).hom g = 0) : (φ.app W).hom g = 0 := by
  have ha : IsIso (pullback.fst φ K.subschemeι) := by
    refine IsClosedImmersion.isIso_of_ker_eq (pullback.fst φ K.subschemeι) (𝟙 X)
      (pullback.fst φ K.subschemeι) (Category.comp_id _) ?_
    rw [Scheme.Hom.ker_eq_bot_of_isIso (𝟙 X)]
    exact hK
  have e := Scheme.Hom.congr_app (pullback.condition (f := φ) (g := K.subschemeι)) W
  have h2 : ((pullback.fst φ K.subschemeι).app (φ ⁻¹ᵁ W)).hom ((φ.app W).hom g) = 0 := by
    refine (congrArg (fun f => f.hom g) e).trans ?_
    show ((pullback φ K.subschemeι).presheaf.map _).hom
      (((pullback.snd φ K.subschemeι).app (K.subschemeι ⁻¹ᵁ W)).hom
        ((K.subschemeι.app W).hom g)) = 0
    rw [hg, map_zero, map_zero]
  have hinj : Function.Injective ((pullback.fst φ K.subschemeι).app (φ ⁻¹ᵁ W)).hom :=
    (asIso ((pullback.fst φ K.subschemeι).app (φ ⁻¹ᵁ W))).commRingCatIsoToRingEquiv.injective
  exact hinj (h2.trans (map_zero _).symm)

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (U : H.affineOpens)

/-- On constants, the chart ring map followed by pullback to `Z_T` is the test map followed by the
structure map of `Z_T`: both read `(fst ≫ q) = (snd ≫ t)` on sections. -/
theorem chartRingHom_C_pullback (T : Scheme.{0}) (t : T ⟶ H)
    (i : Fin ((chartPresentation p).ambientDimension + 1))
    (hle : pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ chartOpen p h Z U i ≤
      pullback.snd (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ (t ⁻¹ᵁ U.1)) (r : Γ(H, U)) :
    ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i)).hom
        (chartRingHom p h Z U i (C r)) =
      ((pullback.snd (Z.subschemeι ≫ pullback.snd p h) t).appLE (t ⁻¹ᵁ U.1) _ hle).hom
        ((t.app U.1).hom r) := by
  have hC : chartRingHom p h Z U i (C r) =
      ((Z.subschemeι ≫ pullback.snd p h).appLE U.1 (chartOpen p h Z U i) inf_le_left).hom r :=
    RingHom.congr_fun (chartRingHom_comp_C p h Z U i inf_le_left) r
  have e : (Z.subschemeι ≫ pullback.snd p h).appLE U.1 (chartOpen p h Z U i) inf_le_left ≫
        (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i) =
      t.app U.1 ≫ (pullback.snd (Z.subschemeι ≫ pullback.snd p h) t).appLE (t ⁻¹ᵁ U.1) _ hle := by
    have key : ∀ (f g : pullback (Z.subschemeι ≫ pullback.snd p h) t ⟶ H) (_ : f = g)
        (e₁ : pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ chartOpen p h Z U i ≤
          f ⁻¹ᵁ U.1)
        (e₂ : pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ chartOpen p h Z U i ≤
          g ⁻¹ᵁ U.1), f.appLE U.1 _ e₁ = g.appLE U.1 _ e₂ := by
      intro f g hfg _ _
      subst hfg
      rfl
    rw [Scheme.Hom.app_eq_appLE (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t),
      Scheme.Hom.app_eq_appLE t]
    refine (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm)
    exact key _ _ pullback.condition _ _
  rw [hC]
  have := congrArg (fun f => f.hom r) e
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this

/-- Forward half of the base-change criterion of `chartIdeal_highTwist_baseChange`, in every degree:
after a base change `t : T ⟶ H` into `U`, if `1 ⊗ [s] = 0` in `Γ(T, t⁻¹ U) ⊗ (R[x]/J)_m`, then `s`
restricts to zero on every chart of `Z_T`. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977),
§II.5, Prop. 5.15 (the graded pieces of `S/J` map to the sections of `O_Z(m)`) (citation not checked
against the text); Bourbaki, Algebra I (1974), Ch. II §5.1 (scalar extension) (citation not checked
against the text). -/
theorem chartIdeal_highTwist_baseChange_forward (m : ℕ) (T : Scheme.{0}) (t : T ⟶ H)
    (ht : t ⁻¹ᵁ U.1 = ⊤)
    (s : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m) :
    letI := (t.app U.1).hom.toAlgebra;
    (1 : Γ(T, t ⁻¹ᵁ U.1)) ⊗ₜ[Γ(H, U)]
        (Submodule.mkQ (((chartIdeal p h Z U).restrictScalars Γ(H, U)).comap
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
            Γ(H, U) m).subtype) s) = 0 →
      ∀ i, ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
          (chartOpen p h Z U i)).hom
        (chartRingHom p h Z U i
          (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
          = 0 := by
  letI := (t.app U.1).hom.toAlgebra
  intro hs i
  have hle : pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ chartOpen p h Z U i ≤
      pullback.snd (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ (t ⁻¹ᵁ U.1) := by
    rw [ht, Scheme.Hom.preimage_top]
    exact le_top
  let L : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m →+
      Γ(pullback (Z.subschemeι ≫ pullback.snd p h) t,
        pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ⁻¹ᵁ chartOpen p h Z U i) :=
    (((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
        (chartOpen p h Z U i)).hom.comp (chartRingHom p h Z U i)).toAddMonoidHom.comp
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
        Γ(H, U) m).subtype.toAddMonoidHom
  refine one_tmul_mkQ_eq_zero_imp _
    ((pullback.snd (Z.subschemeι ≫ pullback.snd p h) t).appLE (t ⁻¹ᵁ U.1) _ hle).hom L
    (fun r x => ?_) (fun x hx => ?_) s hs
  · show ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i)).hom
        (chartRingHom p h Z U i ((r • x : homogeneousSubmodule _ _ m) :
          MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))) = _
    rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul,
      chartRingHom_C_pullback p h Z U T t i hle r, RingHom.algebraMap_toAlgebra]
    rfl
  · show ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i)).hom
        (chartRingHom p h Z U i (x :
          MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))) = 0
    rw [chartRingHom_of_mem_chartIdeal p h Z U i
      (x : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) hx, map_zero]

/-- Forward half of the generation criterion of `chartIdeal_highTwist_generate`, in every degree,
with `J' = chartKIdeal`: if `K` pulls back to zero along `t`, every element of `chartKIdeal`
restricts to zero on every chart of `Z_T`. Source: Stacks Project (2026), Tag 01JU, Lemma 26.17.6
(citation not checked against the text); Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Prop.
5.15 (citation not checked against the text). -/
theorem chartKIdeal_highTwist_generate_forward (K : Z.subscheme.IdealSheafData)
    (T : Scheme.{0}) (t : T ⟶ H)
    (hK : K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥)
    (i : Fin ((chartPresentation p).ambientDimension + 1))
    (f : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
    (hf : f ∈ chartKIdeal p h Z K U) :
    ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i)).hom
      (chartRingHom p h Z U i f) = 0 :=
  app_eq_zero_of_comap_eq_bot _ K hK _ _
    (subschemeι_app_chartRingHom_of_mem_chartKIdeal p h Z K U i f hf)

end HodgeLean.Foundations.Library.Hilbert
