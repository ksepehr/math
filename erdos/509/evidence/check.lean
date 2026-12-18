
-- Spell out the pinned target independently of the type_of% notation.
theorem Record509.full_statement :
    ∀ f : Polynomial ℂ, f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι) :=
  OMA.solution

#print Erdos509.BoundedDiscCover
#print axioms OMA.solution
#print axioms Record509.full_statement
