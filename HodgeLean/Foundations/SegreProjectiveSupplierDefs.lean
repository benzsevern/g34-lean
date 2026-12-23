module
-- shake: keep-all

public import HodgeLean.Foundations.SegreProjectiveIntegral
public import HodgeLean.Foundations.ProjCoordinateReindexDefs
public import HodgeLean.Foundations.SegreProjectiveBaseChangeDefs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public section

/-! The integral gluing and the ordered relative Segre map for projective fibre products. -/

noncomputable section

namespace HodgeLean.Papers.YunG2.Draft.SegreSupplier

open HodgeLean.Foundations

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.ComplexProjectiveSpace ProjectiveSpace

/-- Glue the universal Segre chart maps in their coordinate-pair indexing.
Source: Hartshorne, *Algebraic Geometry*, Thm. II.3.3, Step 3;
`spec_g3c_chartMap_compat_aux`. -/
def g3c_absoluteSegre (n m : ℕ) : g3c_prod n m ⟶ g3c_segreTarget n m :=
  (g3c_prodCover n m).glueMorphisms (fun ij => g3c_chartMap n m ij.1 ij.2)
    (fun a b => spec_g3c_chartMap_compat_aux n m a b)

example (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    g3c_prodChartι n m i j ≫ g3c_absoluteSegre n m = g3c_chartMap n m i j :=
  (g3c_prodCover n m).ι_glueMorphisms _ _ (i, j)

/-- Base change the integral Segre map after reindexing its target in row-major order.
Source: Hartshorne, *Algebraic Geometry*, Thm. II.3.3, Step 3 and Ex. II.5.11;
`g3c_projectiveProductBaseChangeIso` and `projCoordinateReindex`. -/
def g3c_relativeSegre (T : Scheme.{0}) (n m : ℕ) :
    pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T) ⟶
      ℙ(Fin (n * m + n + m + 1); T) :=
  let idxEquiv : Fin (n + 1) × Fin (m + 1) ≃ Fin (n * m + n + m + 1) :=
    finProdFinEquiv.trans (finCongr (by ring))
  let φ : g3c_segreTarget n m ≅ g3c_P (n * m + n + m) :=
    projCoordinateReindex idxEquiv
  (g3c_projectiveProductBaseChangeIso T n m).hom ≫
    pullback.map (terminal.from T) (terminal.from (g3c_prod n m))
      (terminal.from T) (terminal.from (g3c_P (n * m + n + m)))
      (𝟙 T) (g3c_absoluteSegre n m ≫ φ.hom) (𝟙 _)
      (terminal.hom_ext _ _) (terminal.hom_ext _ _)

example (T : Scheme.{0}) :
    pullback (toBase (Fin 2) T) (toBase (Fin 2) T) ⟶ ℙ(Fin 4; T) :=
  g3c_relativeSegre T 1 1

end HodgeLean.Papers.YunG2.Draft.SegreSupplier
