import Tarannikov.CentreGrid

namespace Tarannikov.Centre

/-- Scale 32, centre magnitude 30. -/
theorem centre_thirty : IsGreatest (centreRanks 5 2) 11 := by
  have he : capacity 5 2 = 11 := by decide
  rw [← he]
  exact sharp_centre _ _ (by decide)

/-- Scale 32, maximum coefficient magnitude 1. -/
theorem peak_one : IsGreatest (peakRanks 5 31) 62 := by
  have he : capacity 5 31 = 62 := by decide
  rw [← he]
  exact sharp_peak _ _ (by decide)

/-- Denominator dividing 64 and density 2/64. -/
theorem sparse_indicator : IsGreatest (binaryRanks 6 2) 11 := by
  have he : capacity 5 2 = 11 := by decide
  rw [← he]
  exact sharp_indicator 5 2 (by decide)

#print axioms two_step_bound
#print axioms nonedge_shift
#print axioms signed_normal
#print axioms Pulse.jump
#print axioms Pulse.disjoint
#print axioms variable_packing
#print axioms deep_bound
#print axioms cap_line
#print axioms cap_join
#print axioms Join.spans
#print axioms Join.flat
#print axioms centre_thirty
#print axioms peak_one
#print axioms sparse_indicator

end Tarannikov.Centre
