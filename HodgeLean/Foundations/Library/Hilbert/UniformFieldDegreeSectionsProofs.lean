module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularity

import HodgeLean.Foundations.Library.Hilbert.HilbertFieldBoundAdapter
import HodgeLean.Foundations.Library.Hilbert.ProjectiveUniformFieldBound

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

theorem uniformFieldDegreeSections_aux (n : ℕ) (P : Polynomial ℚ) :
    UniformHilbertDegreeFieldBound n P := by
  obtain ⟨D, hD⟩ := projectiveField_uniform_degree_bound n P
  exact uniformHilbertDegreeFieldBound_of_projective n P D hD

#print axioms uniformFieldDegreeSections_aux

end HodgeLean.Foundations.Library.Hilbert
