import OMAStatements.S_mo_107981

/-!
Both displayed formulas are the two roots of `G = p*s + q*s*G^2` read off the quadratic
formula, and the root with the plus sign is the larger one.  The only input is the
discriminant identity `d^2 = 1 - 4*p*q*s^2`.
-/
theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hd
  dsimp only
  set d : ℝ := Real.sqrt (1 - 4 * p * q * s ^ 2) with hddef
  have hd2 : d ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hd
  have hs : s ≠ 0 := by intro h; rw [h, mul_zero] at hqs; exact absurd hqs (lt_irrefl 0)
  have hq : q ≠ 0 := by intro h; rw [h, zero_mul] at hqs; exact absurd hqs (lt_irrefl 0)
  have hden : (0 : ℝ) < 2 * q * s := by linarith
  have hne : (2 * q * s : ℝ) ≠ 0 := ne_of_gt hden
  have key : ∀ t : ℝ, t ^ 2 = 1 →
      p * s + q * s * ((1 + t * d) / (2 * q * s)) ^ 2 = (1 + t * d) / (2 * q * s) := by
    intro t ht
    rw [eq_div_iff hne]
    field_simp
    ring_nf
    nlinarith [hd2, ht]
  have hlo : p * s + q * s * ((1 - d) / (2 * q * s)) ^ 2 = (1 - d) / (2 * q * s) := by
    have := key (-1) (by norm_num)
    simpa [mul_neg, sub_eq_add_neg] using this
  have hhi : p * s + q * s * ((1 + d) / (2 * q * s)) ^ 2 = (1 + d) / (2 * q * s) := by
    have := key 1 (by norm_num)
    simpa using this
  refine ⟨hlo.symm, hhi.symm, ?_⟩
  rw [div_le_div_iff_of_pos_right hden]
  nlinarith [Real.sqrt_nonneg (1 - 4 * p * q * s ^ 2), hddef]
