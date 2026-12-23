module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningRanksStepsProofs

open Scheme.Modules

/-- A point of `X` over the image of `b` lies in the image of the base change `a`. -/
private theorem mem_range_of_isPullback {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y} (h : IsPullback a p' p b)
    (x : X) (y : Y') (hxy : p x = b y) : x ∈ Set.range a := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
  exact hz

/-- The preimage of the image of an open of `Y'` lies in the image of the base change. -/
private theorem preimage_image_le_opensRange {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y} [IsOpenImmersion a]
    [IsOpenImmersion b] (h : IsPullback a p' p b) (V : Y'.Opens) :
    p ⁻¹ᵁ (b ''ᵁ V) ≤ a.opensRange := by
  intro x hx
  have hx' : p x ∈ b ''ᵁ V := hx
  obtain ⟨y, -, hy⟩ := hx'
  exact mem_range_of_isPullback h x y hy.symm

/-- Restricted to `Y'`, the pushforward of the restriction unit of `a` is invertible. -/
private theorem restrict_pushforward_restrictUnit_isIso {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion a]
    [IsOpenImmersion b] (h : IsPullback a p' p b) (N : X.Modules) :
    IsIso ((restrictFunctor b).map ((pushforward p).map ((restrictAdjunction a).unit.app N))) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  let W : X.Opens := p ⁻¹ᵁ (b ''ᵁ V)
  have hle : W ≤ a ''ᵁ a ⁻¹ᵁ W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact le_inf (preimage_image_le_opensRange h V) le_rfl
  haveI : IsIso (homOfLE (a.image_preimage_le W)) :=
    ⟨⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  change IsIso (N.presheaf.map (homOfLE (a.image_preimage_le W)).op)
  infer_instance

/-- Restricted to `Y'`, the pushforward of the pullback unit of `a` is invertible. -/
private theorem pullback_pushforward_unit_isIso {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion a]
    [IsOpenImmersion b] (h : IsPullback a p' p b) (N : X.Modules) :
    IsIso ((pullback b).map ((pushforward p).map
      ((pullbackPushforwardAdjunction a).unit.app N))) := by
  refine (NatIso.isIso_map_iff (restrictFunctorIsoPullback b) _).mp ?_
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction a)
    (pullbackPushforwardAdjunction a) N
  rw [← hu, Functor.map_comp, Functor.map_comp]
  haveI := restrict_pushforward_restrictUnit_isIso p p' a b h N
  infer_instance

/-- The degree-zero comparison is the mate of the pullback square. -/
private theorem comparisonSquare_mate {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules) :
    (mateEquiv (pullbackPushforwardAdjunction p) (pullbackPushforwardAdjunction p')
      (pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom).app M =
      pushforwardBaseChangeMap p p' a b w M := by
  let E := (pullbackPushforwardAdjunction p').homEquiv
    ((pullback b).obj ((pushforward p).obj M)) ((pullback a).obj M)
  apply E.symm.injective
  exact (mateEquiv_counit (pullbackPushforwardAdjunction p)
    (pullbackPushforwardAdjunction p')
      (pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom M).trans
      (E.symm_apply_apply _).symm

theorem pushforwardBaseChangeMap_isIso_of_isOpenImmersion_aux {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion b]
    [QuasiCompact p] [QuasiSeparated p] (h : IsPullback a p' p b)
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b h.w.symm M) := by
  haveI : IsOpenImmersion a := by
    rw [← h.isoPullback_hom_fst]
    infer_instance
  let adjp := pullbackPushforwardAdjunction p
  let adjp' := pullbackPushforwardAdjunction p'
  let adja := pullbackPushforwardAdjunction a
  let adjb := pullbackPushforwardAdjunction b
  let sq : TwoSquare (pullback b) (pullback p) (pullback p') (pullback a) :=
    (pullbackComp p' b ≪≫ pullbackCongr h.w.symm ≪≫ (pullbackComp a p).symm).hom
  let β := mateEquiv adjp adjp' sq
  let γ := mateEquiv adja adjb β
  have hγ : γ = conjugateEquiv (adjp.comp adja) (adjb.comp adjp') sq :=
    iterated_mateEquiv_conjugateEquiv adjp adjp' adjb adja sq
  haveI : IsIso sq := inferInstanceAs (IsIso (Iso.hom _))
  haveI : IsIso γ := by
    rw [hγ]
    infer_instance
  haveI : IsIso (Functor.whiskerRight adja.unit (pushforward p ⋙ pullback b)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro N
    exact pullback_pushforward_unit_isIso p p' a b h N
  have hβ : β = (mateEquiv adja adjb).symm γ := ((mateEquiv adja adjb).symm_apply_apply β).symm
  haveI : IsIso β := by
    rw [hβ, mateEquiv_symm_apply]
    infer_instance
  have key : IsIso (β.app M) := inferInstance
  rw [← comparisonSquare_mate p p' a b h.w.symm M]
  exact key

#print axioms pushforwardBaseChangeMap_isIso_of_isOpenImmersion_aux

end ProjectiveFlatteningRanksStepsProofs

end HodgeLean.Foundations.Library.Hilbert
