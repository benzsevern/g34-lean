module

public import HodgeLean.Foundations.Library.BaseChange.FieldExtensionCounitProofs
import HodgeLean.Foundations.Library.BaseChange.LineCoherence

/-! # Relative counit under field extension

Implication from qcqs and quasicoherence to invertibility of the canonical degree-zero
pushforward comparison along a field extension. After transporting its source, the
pulled-back counit is the new counit composed with the pullback of this comparison.
The kernel of a twisted restriction is the input in unit 6 of the uniform Hilbert
field bound. Positive-degree comparison and faithful-flat reflection belong to other
steps. -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The canonical pushforward comparison is invertible for a quasi-coherent module
over a qcqs scheme over a field, after any extension of that field.
Source: Stacks Project, revision a04446e57e, Lemma 30.5.2 (Tag 02KH), degree zero,
checked against source. -/
theorem pushforwardBaseChangeMap_isIso_fieldExtension
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (a : XL ⟶ X) (sq : IsPullback a pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (pushforwardBaseChangeMap p pL a (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      sq.w.symm M) :=
  FieldExtensionCounitProofs.pushforwardBaseChangeMap_isIso_fieldExtension_aux p pL a sq M

/-- For a commuting square, the pulled-back counit factors through the new counit.
First transport the iterated pullback, then pull back the pushforward comparison.
Source: Stacks Project, revision a04446e57e, Remark 20.28.3 (Tag 08HY), ordinary
adjunction analogue, checked against source. -/
theorem pullback_counit_eq_baseChange
    {X Y XL YL : Scheme.{u}} (p : X ⟶ Y) (pL : XL ⟶ YL)
    (a : XL ⟶ X) (b : YL ⟶ Y) (w : pL ≫ b = a ≫ p) (M : X.Modules) :
    (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M) =
      (pullbackComp pL b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).inv.app
          ((pushforward p).obj M) ≫
        (pullback pL).map (pushforwardBaseChangeMap p pL a b w M) ≫
        (pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj M) :=
  FieldExtensionCounitProofs.pullback_counit_eq_baseChange_aux p pL a b w M

example {X Y XL YL : Scheme.{u}} (p : X ⟶ Y) (pL : XL ⟶ YL)
    (a : XL ⟶ X) (b : YL ⟶ Y) (w : pL ≫ b = a ≫ p) (M : X.Modules) :
    (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M) =
      (pullbackComp pL b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).inv.app
          ((pushforward p).obj M) ≫
        (pullback pL).map (pushforwardBaseChangeMap p pL a b w M) ≫
        (pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj M) :=
  pullback_counit_eq_baseChange p pL a b w M

/-- Unit 6 uses the comparison at the kernel of a twisted restriction map.
Generation of the extended kernel implies that the original evaluation map is epi
after pullback. -/
example {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (a : XL ⟶ X) (sq : IsPullback a pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] {T F : X.Modules} (q : T ⟶ F)
    [(kernel q).IsQuasicoherent]
    [Epi ((pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj (kernel q)))] :
    Epi ((pullback a).map ((pullbackPushforwardAdjunction p).counit.app (kernel q))) := by
  haveI := pushforwardBaseChangeMap_isIso_fieldExtension p pL a sq (kernel q)
  rw [pullback_counit_eq_baseChange p pL a _ sq.w.symm (kernel q)]
  infer_instance

/-- The identity structure map on the rational point and the structure sheaf meet
the hypotheses for the extension from the rationals to the complex numbers. The
affine comparison supplies invertibility independently of the qcqs comparison. -/
example :
    let b := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
    let p := 𝟙 (Spec (.of ℚ))
    let pL := 𝟙 (Spec (.of ℂ))
    let M := HodgeLean.Foundations.Curves.Picard.LineBundles.unit (Spec (.of ℚ))
    let sq := (IsPullback.id_vert b).flip
    IsIso (pushforwardBaseChangeMap p pL b b sq.w M) := by
  intro b p pL M sq
  exact pushforwardBaseChangeMap_isIso_of_affine p pL b b sq M
    (HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent _)

/-- Under a qcqs field extension the counit comparison gives a source isomorphism.
Source: Stacks Project, revision a04446e57e, Lemma 30.5.2 and Remark 20.28.3,
degree zero and ordinary adjunction, checked against source. -/
theorem pullback_counit_fieldExtension {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pushforward p).obj M)) ≅
      (Scheme.Modules.pullback pL).obj ((Scheme.Modules.pushforward pL).obj
        ((Scheme.Modules.pullback h).obj M)),
      (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app M) =
        e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction pL).counit.app
          ((Scheme.Modules.pullback h).obj M) :=
  FieldExtensionCounitProofs.pullback_counit_fieldExtension_aux p pL h H M

example {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pushforward p).obj M)) ≅
      (Scheme.Modules.pullback pL).obj ((Scheme.Modules.pushforward pL).obj
        ((Scheme.Modules.pullback h).obj M)),
      (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app M) =
        e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction pL).counit.app
          ((Scheme.Modules.pullback h).obj M) :=
  pullback_counit_fieldExtension p pL h H M

#print axioms pushforwardBaseChangeMap_isIso_fieldExtension
#print axioms pullback_counit_eq_baseChange
#print axioms pullback_counit_fieldExtension

end AlgebraicGeometry.Scheme.Modules
