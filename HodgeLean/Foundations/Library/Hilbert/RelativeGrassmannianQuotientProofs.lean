module

public import HodgeLean.Foundations.Library.Hilbert.RelativeGrassmannianQuotientDefs
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafUniv
import HodgeLean.Foundations.Library.Hilbert.EquationQuotient

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

theorem relativeGrassmannianUniversalQuotient_aux
    (k n : ℕ) (S : Scheme.{0}) (s : S ⟶ Spec (CommRingCat.of ℤ)) :
    IsUniversalQuotientOver (G := f5_grassmannianOver k n S s) k n
      ((Scheme.Modules.pullback
        (Limits.pullback.snd s (f5_grassmannian k n).hom)).obj
        (f5sheaf_univQ k n))
      (f5sheaf_pb (Limits.pullback.snd s (f5_grassmannian k n).hom)
        (f5sheaf_univπ k n)) := by
  let G := f5_grassmannianOver k n S s
  let p : G.left ⟶ (f5_grassmannian k n).left :=
    pullback.snd s (f5_grassmannian k n).hom
  let π := f5sheaf_univπ k n
  change IsUniversalQuotientOver (G := G) k n _ (f5sheaf_pb p π)
  refine ⟨?_, ?_, ?_⟩
  · let e := f5sheaf_pullbackFreeIso p (Fin n)
    have hmap : Epi ((Scheme.Modules.pullback p).map π) :=
      (inferInstance : Epi ((Scheme.Modules.pullback p).map (f5sheaf_univπ k n)))
    have hinv : Epi e.inv := @IsIso.epi_of_iso _ _ _ _ e.inv e.isIso_inv
    exact @epi_comp _ _ _ _ _ e.inv hinv ((Scheme.Modules.pullback p).map π) hmap
  · intro x
    obtain ⟨I, hI⟩ := f5sheaf_chart_cover (p x)
    let V := p ⁻¹ᵁ f5_chart k n I
    have hrange : Set.range (V.ι ≫ p) ⊆ (f5_chart k n I : Set _) := by
      rintro _ ⟨z, rfl⟩
      exact z.property
    obtain ⟨y, hy⟩ := f5sheaf_exists_coord V.toScheme I (V.ι ≫ p) hrange
    obtain ⟨e, _⟩ := f5sheaf_rs_pb_univπ p V I y hy
    exact ⟨V, hI, ⟨e⟩⟩
  · intro T F q hq hF
    obtain ⟨g, hg⟩ := @hilb_f5_classify_quotient S T k n F s q hq hF
    have hcompare (f : T ⟶ G) := f5sheaf_pb_comp f.left p π
    have hg' := (hcompare g).symm.trans hg
    refine ⟨g, ?_, ?_⟩
    · obtain ⟨e, he⟩ := hg'
      exact ⟨e, (Category.assoc _ _ _).symm.trans he⟩
    · intro f
      rintro ⟨e, he⟩
      have hf' : f5sheaf_QuotIso (f5sheaf_pb f.left (f5sheaf_pb p π)) q :=
        ⟨e, (Category.assoc _ _ _).trans he⟩
      have hf := (hcompare f).trans hf'
      have hsnd : f.left ≫ p = g.left ≫ p :=
        f5sheaf_hom_eq_of_quotIso _ _ (hf.trans hg.symm)
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact (Over.w f).trans (Over.w g).symm
      · exact hsnd

#print axioms relativeGrassmannianUniversalQuotient_aux

end HodgeLean.Foundations.Library.Hilbert
