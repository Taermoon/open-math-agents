import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2

/-!
# Evenness and the factor `2 ^ a + 1` for unitary perfect numbers

Proves `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R2.H1`: every unitary perfect number `n`
satisfies `0 < padicValNat 2 n` and `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R2
-- Credit: @Taermoon
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvpos : 0 < padicValNat 2 n := by
    by_contra hlt
    have hv0 : padicValNat 2 n = 0 := by omega
    have h2ndvd : ¬ 2 ∣ n := by
      intro hd
      have h1 : 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn0).mp (pow_one 2 ▸ hd)
      omega
    have h2nf : 2 ∉ n.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
    have hflt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors :=
      Finset.filter_true_of_mem fun p hp h => h2nf (h ▸ hp)
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [hflt, hv0] at hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
      have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
      rw [hemp, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      have hn_eq := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
      have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
      rw [hp, Finset.prod_singleton] at hn_eq hprod
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hp
  refine ⟨hvpos, ?_⟩
  have h2dvd : 2 ∣ n := by
    simpa using (padicValNat_dvd_iff_le hn0).mpr hvpos
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfeq : n.factorization 2 = padicValNat 2 n :=
    Nat.le_antisymm
      ((padicValNat_dvd_iff_le hn0).mp ((Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl))
      ((Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp ((padicValNat_dvd_iff_le hn0).mpr le_rfl))
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hfeq, add_comm 1] at hsplit
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := (padicValNat_dvd_iff_le hn0).mpr le_rfl
  have hdvd_mul : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
    exact ⟨_, hsplit.symm⟩
  have hnot2 : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hd
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 hvpos.ne')).mp hd)
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.pow_right (padicValNat 2 n + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

