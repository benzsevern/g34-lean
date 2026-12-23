module

public import HodgeLean.Foundations.Program.G32LatticeGenerators
public import HodgeLean.Foundations.Library.FiniteIntertwiningMatrices
public import HodgeLean.Foundations.Program.G32GroupDefs

@[expose] public section

/-! # Spanning complex realization of the integral G32 lattice -/

noncomputable section

namespace HodgeLean.Foundations.Program

open HodgeLean.Papers

/-- Columns of the retained lattice basis followed by their multiples by `w`.
Source: G32 v0.16, Appendix A, retained lattice basis `(P, ωP)`. -/
def g32LatticeEmbedding (w : ℂ) : Matrix (Fin 4) (Fin 8) ℂ :=
  !![(1-w)/3, 0, 0, 0, w*((1-w)/3), 0, 0, 0;
     (1-w)/3, (1-w)/3, 0, 0, w*((1-w)/3), w*((1-w)/3), 0, 0;
     (1-w)/3, (1-w)/3*(1+w), 1, 0, w*((1-w)/3), w*((1-w)/3*(1+w)), w, 0;
     0, (1-w)/3, 0, 1, 0, w*((1-w)/3), 0, w]

/-- A right inverse supported on the first four lattice coordinates. -/
def g32LatticeRetraction (w : ℂ) : Matrix (Fin 8) (Fin 4) ℂ :=
  !![2+w, 0, 0, 0;
     -2-w, 2+w, 0, 0;
     w, -1-w, 1, 0;
     1, -1, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

set_option maxHeartbeats 400000 in
/-- The lattice embedding spans the complex representation. -/
theorem g32LatticeEmbedding_retraction (w : ℂ) (hw : w^2+w+1=0) :
    g32LatticeEmbedding w * g32LatticeRetraction w = 1 := by
  have h2 : w^2 = -w-1 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [g32LatticeEmbedding, g32LatticeRetraction, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;>
    ring_nf <;> simp only [h2, h3] <;> ring_nf

set_option maxHeartbeats 400000 in
/-- The printed generator acts through its integral lattice matrix. -/
theorem g32LatticeEmbedding_generator1 (w : ℂ) (hw : w^2+w+1=0) :
    g32R1 w * g32LatticeEmbedding w =
      g32LatticeEmbedding w * (g32LatticeGenerator1.map (Int.castRingHom ℂ)) := by
  have h2 : w^2 = -w-1 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [g32R1, g32LatticeEmbedding, g32LatticeGenerator1, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.map_apply] <;>
    ring_nf <;> simp only [h2, h3] <;> ring_nf

set_option maxHeartbeats 400000 in
/-- The printed generator acts through its integral lattice matrix. -/
theorem g32LatticeEmbedding_generator2 (w : ℂ) (hw : w^2+w+1=0) :
    g32R2 w * g32LatticeEmbedding w =
      g32LatticeEmbedding w * (g32LatticeGenerator2.map (Int.castRingHom ℂ)) := by
  have h2 : w^2 = -w-1 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h4 : w^4 = w := by calc
    w^4 = w^3*w := by ring
    _ = w := by rw [h3, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [g32R2, g32LatticeEmbedding, g32LatticeGenerator2, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.map_apply] <;>
    ring_nf <;> simp only [h2, h3, h4] <;> ring_nf

set_option maxHeartbeats 400000 in
/-- The printed generator acts through its integral lattice matrix. -/
theorem g32LatticeEmbedding_generator3 (w : ℂ) (hw : w^2+w+1=0) :
    g32X w * g32LatticeEmbedding w =
      g32LatticeEmbedding w * (g32LatticeGenerator3.map (Int.castRingHom ℂ)) := by
  have h2 : w^2 = -w-1 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h4 : w^4 = w := by calc
    w^4 = w^3*w := by ring
    _ = w := by rw [h3, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [g32X, g32LatticeEmbedding, g32LatticeGenerator3, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.map_apply] <;>
    ring_nf <;> simp only [h2, h3, h4] <;> ring_nf

set_option maxHeartbeats 400000 in
/-- The printed generator acts through its integral lattice matrix. -/
theorem g32LatticeEmbedding_generator4 (w : ℂ) (hw : w^2+w+1=0) :
    g32Y w * g32LatticeEmbedding w =
      g32LatticeEmbedding w * (g32LatticeGenerator4.map (Int.castRingHom ℂ)) := by
  have h2 : w^2 = -w-1 := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h4 : w^4 = w := by calc
    w^4 = w^3*w := by ring
    _ = w := by rw [h3, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [g32Y, g32LatticeEmbedding, g32LatticeGenerator4, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.map_apply] <;>
    ring_nf <;> simp only [h2, h3, h4] <;> ring_nf

end HodgeLean.Foundations.Program
