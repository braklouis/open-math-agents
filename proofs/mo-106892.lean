import OMAStatements.S_mo_106892

/-!
Interval precedence is by definition the four endpoint comparisons, so the two
sides are just rearrangements of each other: if the right endpoint of the first
interval lies strictly before the left endpoint of the second, then it lies
strictly before both endpoints, and conversely the last of the four comparisons
is the one that is asked for.
-/
theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro h
    exact ⟨by linarith, by linarith, h, by linarith⟩
  · rintro ⟨-, -, h, -⟩
    exact h
