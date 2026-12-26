module

public import Tang.Witnesses

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Formal Conjectures and Root.lean. See NOTICE.
public section

open Polynomial MeasureTheory ENNReal

namespace Erdos1044

/-- At each positive degree, Xⁿ − 1 attains the minimum of the supremum of
component boundary lengths. No uniqueness assertion is made. -/
theorem erdos_1044.variants.fixed_degree (n : ℕ) (hn : 0 < n) :
    IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
      (maxBoundaryLength (X ^ n - 1)) := by
  exact Tang.fixed_of_analytic Tang.analyticBound n hn

end Erdos1044
