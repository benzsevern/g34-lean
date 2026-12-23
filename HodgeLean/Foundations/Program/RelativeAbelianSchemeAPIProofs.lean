module

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeProjective

@[expose] public section

set_option maxHeartbeats 400000

/-! # relative abelian schemes: proofs

One `_aux` theorem per statement of the `RelativeAbelianSchemeAPI.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

universe u

variable {S T U : Scheme.{u}}

theorem b1_baseChange_isIntegral_of_field_aux {K : Type u} [Field K]
    (A : RelativeAbelianScheme S) (y : Spec (.of K) ⟶ S) :
    IsIntegral (b1_baseChange A y).total.left :=
  A.geometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

theorem b1_fiber_isIntegral_aux (A : RelativeAbelianScheme S) (s : S) :
    IsIntegral (b1_fiber A s).total.left :=
  b1_baseChange_isIntegral_of_field_aux A _

theorem b1_baseChange_one_fst_aux (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    η[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g = g ≫ η[A.total].left := by
  change (Functor.LaxMonoidal.ε (Over.pullback g) ≫
    (Over.pullback g).map η[A.total]).left ≫ _ = _
  simp [Over.comp_left]

theorem b1_baseChange_mul_fst_aux (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    μ[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g =
      pullback.map (pullback.snd A.total.hom g) (pullback.snd A.total.hom g)
          A.total.hom A.total.hom (pullback.fst A.total.hom g) (pullback.fst A.total.hom g) g
          pullback.condition.symm pullback.condition.symm ≫ μ[A.total].left := by
  change (Functor.LaxMonoidal.μ (Over.pullback g) A.total A.total ≫
    (Over.pullback g).map μ[A.total]).left ≫ _ = _
  rw [Over.comp_left, Category.assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simpa using Over.μ_pullback_left_fst_fst (f := g) A.total A.total
  · simpa using Over.μ_pullback_left_fst_snd (f := g) A.total A.total

theorem b1_baseChange_inv_fst_aux (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    ι[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g =
      pullback.fst A.total.hom g ≫ ι[A.total].left := by
  change ((Over.pullback g).map ι[A.total]).left ≫ _ = _
  simp

/-- Pasting of pullback squares as a natural isomorphism `g^* ⋙ h^* ≅ (h ≫ g)^*` of functors
between categories of objects over a scheme, with components `pullbackLeftPullbackSndIso`.
Source: Hartshorne, *Algebraic Geometry*, II.3.3 (pasting of fibre products); Mathlib
`pullbackLeftPullbackSndIso`. -/
def b1_pullbackCompIso (g : T ⟶ S) (h : U ⟶ T) :
    Over.pullback g ⋙ Over.pullback h ≅ Over.pullback (h ≫ g) :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (pullbackLeftPullbackSndIso X.hom g h) (by simp))
    (fun {X Y} f ↦ by
      ext1
      apply pullback.hom_ext <;> simp)

example (g : T ⟶ S) (h : U ⟶ T) (X : Over S) :
    ((b1_pullbackCompIso g h).hom.app X).left = (pullbackLeftPullbackSndIso X.hom g h).hom := rfl

/-- The composition isomorphism for any morphism `k` equal to `h ≫ g`. Both group laws are images
of the group law of `A` under cartesian monoidal functors, and every natural transformation
between such functors is monoidal (`NatTrans.IsMonoidal.of_cartesianMonoidalCategory`), so the
component of `b1_pullbackCompIso` is a monoid-object morphism (`Functor.mapMonNatIso`). -/
theorem b1_baseChange_comp_iso_of_eq (A : RelativeAbelianScheme S) (g : T ⟶ S) (h : U ⟶ T)
    (k : U ⟶ S) (hk : h ≫ g = k) :
    ∃ e : (b1_baseChange (b1_baseChange A g) h).total ≅ (b1_baseChange A k).total,
      IsMonHom e.hom ∧
        e.hom.left ≫ pullback.fst A.total.hom k =
          pullback.fst (pullback.snd A.total.hom g) h ≫ pullback.fst A.total.hom g := by
  subst hk
  let M : Mon (Over S) := ⟨A.total⟩
  let E := (Functor.mapMonCompIso.app M).symm ≪≫
    (Functor.mapMonNatIso (b1_pullbackCompIso g h)).app M
  refine ⟨(Mon.forget _).mapIso E, (inferInstance : IsMonHom E.hom.hom), ?_⟩
  change (𝟙 _ ≫ (pullbackLeftPullbackSndIso A.total.hom g h).hom) ≫ _ = _
  rw [Category.id_comp, pullbackLeftPullbackSndIso_hom_fst]

theorem b1_baseChange_comp_iso_aux (A : RelativeAbelianScheme S) (g : T ⟶ S) (h : U ⟶ T) :
    ∃ e : (b1_baseChange (b1_baseChange A g) h).total ≅ (b1_baseChange A (h ≫ g)).total,
      IsMonHom e.hom ∧
        e.hom.left ≫ pullback.fst A.total.hom (h ≫ g) =
          pullback.fst (pullback.snd A.total.hom g) h ≫ pullback.fst A.total.hom g :=
  b1_baseChange_comp_iso_of_eq A g h _ rfl

theorem b1_fiber_baseChange_iso_aux (A : RelativeAbelianScheme S) (g : T ⟶ S) (t : T) :
    ∃ e : (b1_fiber (b1_baseChange A g) t).total ≅
        (b1_baseChange (b1_fiber A (g t)) (Spec.map (g.residueFieldMap t))).total,
      IsMonHom e.hom ∧
        e.hom.left ≫ pullback.fst (A.total.hom.fiberToSpecResidueField (g t))
            (Spec.map (g.residueFieldMap t)) ≫ A.total.hom.fiberι (g t) =
          pullback.fst (pullback.snd A.total.hom g) (T.fromSpecResidueField t) ≫
            pullback.fst A.total.hom g := by
  -- Both sides are base changes of `A` along `Spec κ(t) ⟶ S`, through the residue-field map.
  obtain ⟨e₁, he₁, h₁⟩ := b1_baseChange_comp_iso_of_eq A g (T.fromSpecResidueField t)
    (T.fromSpecResidueField t ≫ g) rfl
  obtain ⟨e₂, he₂, h₂⟩ := b1_baseChange_comp_iso_of_eq A (S.fromSpecResidueField (g t))
    (Spec.map (g.residueFieldMap t)) (T.fromSpecResidueField t ≫ g)
    (g.SpecMap_residueFieldMap_fromSpecResidueField t)
  have h₂' : e₂.inv.left ≫ pullback.fst (pullback.snd A.total.hom (S.fromSpecResidueField (g t)))
      (Spec.map (g.residueFieldMap t)) ≫ pullback.fst A.total.hom (S.fromSpecResidueField (g t)) =
      pullback.fst A.total.hom (T.fromSpecResidueField t ≫ g) := by
    refine (congrArg (e₂.inv.left ≫ ·) h₂).symm.trans ?_
    have aux : ∀ {X Y : Over (Spec (T.residueField t))} (e : X ≅ Y) {Z : Scheme.{u}}
        (f : Y.left ⟶ Z), e.inv.left ≫ e.hom.left ≫ f = f := fun e _ f ↦ by
      rw [← Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.id_comp]
    exact aux e₂ _
  have key : (e₁.hom ≫ e₂.inv).left ≫ pullback.fst (pullback.snd A.total.hom
      (S.fromSpecResidueField (g t))) (Spec.map (g.residueFieldMap t)) ≫
        pullback.fst A.total.hom (S.fromSpecResidueField (g t)) =
      pullback.fst (pullback.snd A.total.hom g) (T.fromSpecResidueField t) ≫
        pullback.fst A.total.hom g := by
    rw [Over.comp_left, Category.assoc, h₂', h₁]
  exact ⟨e₁ ≪≫ e₂.symm, (inferInstance : IsMonHom (e₁.hom ≫ e₂.inv)), key⟩

theorem b1_complexFiberPointMap_bijective_aux {S : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    Function.Bijective (b1_complexFiberPointMap A σ) := by
  refine ⟨fun P Q h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg CommaMorphism.left h
    simp only [b1_complexFiberPointMap, Over.homMk_left] at h'
    have hP : P.left ≫ pullback.snd A.total.hom σ.left = 𝟙 _ := Over.w P
    have hQ : Q.left ≫ pullback.snd A.total.hom σ.left = 𝟙 _ := Over.w Q
    exact Over.OverMorphism.ext (pullback.hom_ext h' (hP.trans hQ.symm))
  · have hf : f.left ≫ A.total.hom = σ.left := Over.w f
    refine ⟨Over.homMk (pullback.lift f.left (𝟙 _) (by simp [hf])) ?_, ?_⟩
    · change pullback.lift f.left (𝟙 _) _ ≫ pullback.snd A.total.hom σ.left = 𝟙 _
      exact pullback.lift_snd _ _ _
    · exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem b1_complexFiberPointMap_mul_aux {S : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (P Q : ComplexPoint (b1_complexFiber A σ).total) :
    b1_complexFiberPointMap A σ (P * Q) =
      b1_complexFiberPointMap A σ P * b1_complexFiberPointMap A σ Q := by
  ext1
  rw [Hom.mul_def, Hom.mul_def]
  have h := b1_baseChange_mul_fst_aux A σ.left
  change ((CartesianMonoidalCategory.lift P Q).left ≫ μ[(b1_complexFiber A σ).total].left) ≫
    pullback.fst A.total.hom σ.left = _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [Over.comp_left]
  congr 1
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Over.lift_left,
      pullback.lift_fst]
    · rfl
    · exact (Over.w P).trans (Over.w Q).symm
  · erw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Over.lift_left,
      pullback.lift_snd]
    · rfl
    · exact (Over.w P).trans (Over.w Q).symm

theorem b1_baseChange_isProjective_aux (A : RelativeAbelianScheme S) (g : T ⟶ S)
    (hA : IsProjective A.total.hom) : IsProjective (b1_baseChange A g).total.hom :=
  b1_isProjective_pullback_snd A.total.hom g hA

end HodgeLean.Foundations.Program
