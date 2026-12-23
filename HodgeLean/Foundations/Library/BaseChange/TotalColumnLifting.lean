module

public import HodgeLean.Foundations.Library.BaseChange.FilteredTotalDifferential
public import Mathlib.Tactic.Abel
public import HodgeLean.Foundations.Library.BaseChange.InitialColumnQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [B.HasTotal (ComplexShape.up ℤ)]

/-- The two original summands of the total differential, on an actual element. -/
theorem totalDifferential_ι_value (n m a b : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = n) (hnm : n + 1 = m) (x : (B.X a).X b) :
    (B.total (ComplexShape.up ℤ)).d n m (B.ιTotal (ComplexShape.up ℤ) a b n hab x) =
      B.ιTotal (ComplexShape.up ℤ) (a + 1) b m
        (by change a + b = n at hab; change a + 1 + b = m; omega)
        ((B.d a (a + 1)).f b x) +
      a.negOnePow • B.ιTotal (ComplexShape.up ℤ) a (m - a) m
        (by change a + (m - a) = m; omega) ((B.X a).d b (m - a) x) := by
  have h : B.ιTotal (ComplexShape.up ℤ) a b n hab ≫
      (B.total (ComplexShape.up ℤ)).d n m =
      (B.d a (a + 1)).f b ≫ B.ιTotal (ComplexShape.up ℤ) (a + 1) b m
        (by change a + b = n at hab; change a + 1 + b = m; omega) +
      (a.negOnePow • ((B.X a).d b (m - a) ≫ B.ιTotal (ComplexShape.up ℤ) a (m - a) m
        (by change a + (m - a) = m; omega))) := by
    rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    rw [B.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl)
      b m (by change a + b = n at hab; change a + 1 + b = m; omega)]
    rw [B.d₂_eq (ComplexShape.up ℤ) a
      (show (ComplexShape.up ℤ).Rel b (m - a) from by
        change a + b = n at hab; change b + 1 = m - a; omega)
      m (by change a + (m - a) = m; omega)]
    rw [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (a, b) = 1 from rfl, one_smul]
    rfl
  exact congrArg (fun f : (B.X a).X b ⟶ (B.total (ComplexShape.up ℤ)).X m => f x) h

/-- Exactness of the leading column lifts a total cocycle by one filtration step.
Source: Weibel, An Introduction to Homological Algebra, §5.6, acyclic columns argument. -/
theorem totalColumnFiltration_boundary_step
    (hcols : ∀ a b, (B.X a).ExactAt b) (n : ℤ) (p : ℕ)
    (z : (B.total (ComplexShape.up ℤ)).X n) (hz : z ∈ totalColumnFiltration B n p)
    (hcycle : (B.total (ComplexShape.up ℤ)).d n (n + 1) z = 0) :
    ∃ y : (B.total (ComplexShape.up ℤ)).X (n - 1),
      z - (B.total (ComplexShape.up ℤ)).d (n - 1) n y ∈ totalColumnFiltration B n (p + 1) := by
  have hc := totalColumnProjection_cocycle B n p z hz hcycle
  have he := hcols (p : ℤ) (n - p)
  rw [HomologicalComplex.exactAt_iff' _ (n - 1 - p) (n - p) (n + 1 - p)
    (by simp; omega) (by simp; omega), ShortComplex.moduleCat_exact_iff_range_eq_ker] at he
  change LinearMap.range ((B.X (p : ℤ)).d (n - 1 - p) (n - p)).hom =
    LinearMap.ker ((B.X (p : ℤ)).d (n - p) (n + 1 - p)).hom at he
  obtain ⟨x, hx⟩ := (show (totalColumnProjection B n p z) ∈
      LinearMap.range ((B.X (p : ℤ)).d (n - 1 - p) (n - p)).hom from by
    rw [he]
    exact hc)
  let w := (p : ℤ).negOnePow • x
  let y := B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - 1 - p) (n - 1)
    (by change (p : ℤ) + (n - 1 - p) = n - 1; omega) w
  let t := B.ιTotal (ComplexShape.up ℤ) ((p : ℤ) + 1) (n - 1 - p) n
    (by change (p : ℤ) + 1 + (n - 1 - p) = n; omega)
      ((B.d (p : ℤ) ((p : ℤ) + 1)).f (n - 1 - p) w)
  have ht : t ∈ totalColumnFiltration B n (p + 1) :=
    totalColumnFiltration_range_le B n (p + 1) _ _ _ (by omega) ⟨_, rfl⟩
  have hd := totalDifferential_ι_value B (n - 1) n (p : ℤ) (n - 1 - p)
    (by change (p : ℤ) + (n - 1 - p) = n - 1; omega) (by omega) w
  have hsign : (p : ℤ).negOnePow •
      B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - p) n
        (by change (p : ℤ) + (n - p) = n; omega)
        ((B.X (p : ℤ)).d (n - 1 - p) (n - p) w) =
      B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - p) n
        (by change (p : ℤ) + (n - p) = n; omega) (totalColumnProjection B n p z) := by
    dsimp only [w]
    simp only [Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
    rw [hx]
  rw [hsign] at hd
  refine ⟨y, ?_⟩
  have hr := totalColumnFiltration_remove_leading B n p z hz
  have hresult := (totalColumnFiltration B n (p + 1)).sub_mem hr ht
  have hid : z - (B.total (ComplexShape.up ℤ)).d (n - 1) n y =
      (z - B.ιTotal (ComplexShape.up ℤ) (p : ℤ) (n - p) n
        (by change (p : ℤ) + (n - p) = n; omega) (totalColumnProjection B n p z)) - t := by
    change z - (B.total (ComplexShape.up ℤ)).d (n - 1) n y = _
    change (B.total (ComplexShape.up ℤ)).d (n - 1) n y = t + _ at hd
    rw [hd]
    abel
  rw [hid]
  exact hresult

#print axioms totalDifferential_ι_value
#print axioms totalColumnFiltration_boundary_step
end HodgeLean.Foundations.Library.BaseChange
