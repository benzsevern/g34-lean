module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianKernelIdealDefs
import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotient
import all HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientProofs

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (productMap)

namespace HodgeLean.Foundations.Library.Hilbert.GrassmannianKernelIdealProofs

private theorem compositeQuotient
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    f5sheaf_QuotIso (grassmannianLocusSectionQuotient (f ≫ i))
      (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)) := by
  let G := projectiveDegreeGrassmannian n d k
  let g : G.left ⟶ (f5_grassmannian k (projectiveDegreeRank n d)).left :=
    pullback.snd f5_complexStructure (f5_grassmannian k (projectiveDegreeRank n d)).hom
  change f5sheaf_QuotIso
    (f5sheaf_pb ((f.left ≫ i.left) ≫ g) (f5sheaf_univπ k (projectiveDegreeRank n d)))
    (f5sheaf_pb f.left (f5sheaf_pb (i.left ≫ g) (f5sheaf_univπ k (projectiveDegreeRank n d))))
  rw [Category.assoc]
  exact f5sheaf_pb_comp f.left (i.left ≫ g) (f5sheaf_univπ k (projectiveDegreeRank n d))

private theorem evaluatedIdeal_congr
    {Y S : Scheme.{0}} (p : Y ⟶ S) {A B C : S.Modules} {L : Y.Modules}
    {u : A ⟶ B} {v : A ⟶ C} (h : f5sheaf_QuotIso u v)
    (ev : (Scheme.Modules.pullback p).obj A ⟶ L) :
    coefficientIdealOfModuleMap ((Scheme.Modules.pullback p).map (kernel.ι u) ≫ ev) =
      coefficientIdealOfModuleMap ((Scheme.Modules.pullback p).map (kernel.ι v) ≫ ev) := by
  obtain ⟨b, hb⟩ := h
  have hs : u ≫ b.hom = (Iso.refl _).hom ≫ v := hb.trans (Category.id_comp v).symm
  let e := kernel.mapIso u v (Iso.refl _) b hs
  have he : e.hom ≫ kernel.ι v = kernel.ι u := by
    simp only [e, kernel.mapIso_hom, kernel.map, kernel.lift_ι, Iso.refl_hom, Category.comp_id]
  let P := Scheme.Modules.pullback p
  have hEval : P.map (kernel.ι u) ≫ ev =
      (P.mapIso e).hom ≫ (P.map (kernel.ι v) ≫ ev) := by
    calc
      _ = P.map (e.hom ≫ kernel.ι v) ≫ ev :=
        congrArg (fun q => P.map q ≫ ev) he.symm
      _ = _ := by rw [P.map_comp, Category.assoc, Functor.mapIso_hom]
  rw [hEval]
  exact GrassmannianDegreeQuotientProofs.coefficientIdeal_precomposeIso (P.mapIso e) _

/-- Naturality of the evaluated ideal in the Grassmannian parameter map. -/
theorem grassmannianKernelIdeal_pullback_aux
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    [IsLocallyNoetherian H.left] [IsLocallyNoetherian T.left]
    (hd : 0 < d)
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      grassmannianLocusDegreeIdeal (f ≫ i) := by
  refine (GrassmannianDegreeQuotientProofs.pullback_locusDegreeIdeal_eq_evaluatedKernel i f).trans ?_
  exact evaluatedIdeal_congr
    (pullback.snd (degreeProjectiveSpace n).hom T.hom) (compositeQuotient i f).symm _

#print axioms grassmannianKernelIdeal_pullback_aux

end HodgeLean.Foundations.Library.Hilbert.GrassmannianKernelIdealProofs
