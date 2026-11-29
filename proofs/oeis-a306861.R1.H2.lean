import OMAReductions.R_oeis_a306861_R1

-- Step oeis-a306861.R1.H2: hypothesis H2 of reduction oeis-a306861.R1
-- Credit: @braklouis
-- H2 := ∀ d k : ℕ, 3 ≤ d →   wrap k (10^d / 8 - 1) = (8 * repunit k + 1) * (10^d / 8 * 10^k - 1)

open OMA.S_oeis_a306861

private theorem repunit_scale (k : ℕ) : 9 * repunit k + 1 = 10^k := by
  have h : (10:ℕ)^k % 9 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  have v := Nat.mod_add_div (10^k) 9
  rw [h] at v
  unfold repunit
  rw [show 10^k-1=9*(10^k/9) by omega,Nat.mul_div_cancel_left _ (by decide : 0<9)]
  omega

theorem OMA.solution : OMA.R_oeis_a306861_R1.H2 := by
  intro d k hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hd
  let x := (10:ℕ)^m
  have xp : 0 < x := pow_pos (by decide) _
  have p3 : (10:ℕ)^(m+3)=x*1000 := by rw [pow_add]; rfl
  have p2 : (10:ℕ)^(m+2)=x*100 := by rw [pow_add]; rfl
  have q : (10:ℕ)^(m+3)/8=x*125 := by rw [p3]; omega
  have len : (Nat.digits 10 (x*125-1)).length=m+3 := by
    have hi := (Nat.digits_length_le_iff (k:=m+3) (by decide : 1<10) _).mpr (by rw [p3]; omega : x*125-1<10^(m+3))
    have lo := (Nat.lt_digits_length_iff (k:=m+2) (by decide : 1<10) _).mpr (by rw [p2]; omega : 10^(m+2) ≤ x*125-1)
    omega
  rw [q,wrap,len,pow_add,p3,←repunit_scale k]
  have h₁ : 1 ≤ x*125 := by omega
  have h₂ : 1 ≤ x*125*(9*repunit k+1) := Nat.mul_pos h₁ (by omega)
  zify [h₁,h₂]
  ring

