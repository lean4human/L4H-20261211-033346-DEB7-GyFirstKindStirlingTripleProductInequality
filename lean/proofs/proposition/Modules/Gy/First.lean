import Gy.Rows

namespace Gy

noncomputable def idSeq (i : ℕ) : ℝ := i

theorem idPos (i : ℕ) (hi : 1 ≤ i) : 0 < idSeq i := by
  unfold idSeq
  exact_mod_cast Nat.zero_lt_of_lt hi

theorem idConcave (i : ℕ) (_hi : 1 ≤ i) :
    idSeq i * idSeq (i+2) ≤ idSeq (i+1) ^ 2 := by
  unfold idSeq
  push_cast
  linarith

theorem first_eq_E (n j : ℕ) (hj : j ≤ n) :
    (Nat.stirlingFirst n j : ℝ) = E idSeq (n-1) (n-j) := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega]
    simp [E]
  | succ n ih =>
    cases j with
    | zero =>
      have hem : (Finset.range n).powersetCard (n+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [E, hem]
    | succ j =>
      by_cases he : j = n
      · subst j
        simp [Nat.stirlingFirst_self, E]
      have hrec := Erec idSeq (n-1) (n-(j+1))
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hrec
      rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul,
        ih (j+1) (by omega), ih j (by omega), Nat.succ_sub_succ_eq_sub n j,
        show n+1-1 = n by omega, show n-j = n-(j+1)+1 by omega, hrec,
        add_comm ((n : ℝ) * E idSeq (n-1) (n-(j+1)))]
      rfl

def firstFrozen : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun k => if k = 0 then 1 else 0)
    (fun m prev k =>
      match k with
      | 0 => 0
      | k + 1 => prev k + m * prev (k + 1))

theorem firstFrozen_eq : firstFrozen = Nat.stirlingFirst := by
  funext n k
  induction n generalizing k with
  | zero => cases k <;> simp [firstFrozen]
  | succ n ih =>
    cases k with
    | zero => simp [firstFrozen]
    | succ k =>
      rw [Nat.stirlingFirst_succ_succ, ← ih (k+1), ← ih k, add_comm (n * firstFrozen n (k+1))]
      rfl

end Gy
