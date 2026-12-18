import Target
import Gy.First

open Gy

private theorem gap_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → x i * x (i+2) ≤ x (i+1)^2)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ j, 1 ≤ j → j < n →
      gap (z x n) (j-1) ≤ x n / x (n+1) * gap (z x n) j := by
  induction n, hn using Nat.le_induction with
  | base => intro j hj hj'; omega
  | succ n hn ih =>
    intro j ha hb
    have h := step x hx n hn
    have hh := h.gap_le ih j ha hb
    have hs : x n / x (n+1) ≤ x (n+1) / x (n+2) := by
      rw [div_le_div_iff₀ (hx _ (by omega)) (hx _ (by omega))]
      simpa only [pow_two] using hc n hn
    have hw : 0 ≤ gap (z x (n+1)) j := sub_nonneg.mpr (h.inc j hb).le
    exact hh.trans (mul_le_mul_of_nonneg_right hs hw)

private theorem across_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → x i * x (i+2) ≤ x (i+1)^2)
    (n p j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) (hpn : p ≤ n) :
    z x n p * z x p j ≤ z x n j := by
  induction n, hpn using Nat.le_induction with
  | base => rw [ztop, one_mul]
  | succ n hn ih =>
    have h := step x hx n (by omega)
    have hnext := step x hx (n+1) (by omega)
    have hp := h.pos (j := p) (by omega) hn
    have hj' := h.pos hj (by omega)
    have hpp := hnext.pos (j := p) (by omega) (by omega)
    have hpj := (step x hx p (by omega)).pos hj hjp
    have hrow := h.ratio_le (gap_rows x hx hc n (by omega))
    have hr : ∀ i, j ≤ i → i ≤ n →
        z x (n+1) i / z x n i ≤ z x (n+1) j / z x n j := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi hrec =>
        intro hle
        exact (hrow i (by omega) (by omega)).trans (hrec (by omega))
    have cross := hr p hjp hn
    rw [div_le_div_iff₀ hp hj'] at cross
    apply le_of_mul_le_mul_right _ hp
    linarith only [cross, mul_le_mul_of_nonneg_left ih hpp.le]

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    firstFrozen (p-1) (j-1) * firstFrozen (n-1) (p-1) * firstFrozen n j ≤
    firstFrozen p j * firstFrozen n p * firstFrozen (n-1) (j-1)
  rw [firstFrozen_eq]
  intro n p j hj hjp hpn
  by_cases h1 : j = 1
  · subst j
    by_cases h2 : p = 1
    · subst p
      simp [Nat.stirlingFirst_self, mul_comm]
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p-2, by omega⟩
    rw [hm, Nat.sub_self, Nat.stirlingFirst_succ_zero, zero_mul, zero_mul]
    exact Nat.zero_le _
  have bound := across_rows idSeq idPos idConcave (n-1) (p-1) (j-1)
    (by omega) (by omega) (by omega)
  unfold z at bound
  have a := Epos idSeq idPos (n-1) (n-1-(p-1)) (by omega)
  have b := Epos idSeq idPos (p-1) (p-1-(j-1)) (by omega)
  have c := Epos idSeq idPos (n-1) (n-1-(j-1)) (by omega)
  field_simp at bound
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  rw [first_eq_E p j hjp, first_eq_E n p hpn, first_eq_E n j (by omega),
    first_eq_E (p-1) (j-1) (by omega), first_eq_E (n-1) (j-1) (by omega),
    first_eq_E (n-1) (p-1) (by omega)]
  rw [show n-1-(j-1)=n-j by omega, show n-1-(p-1)=n-p by omega,
    show p-1-(j-1)=p-j by omega] at bound ⊢
  linarith only [bound]
