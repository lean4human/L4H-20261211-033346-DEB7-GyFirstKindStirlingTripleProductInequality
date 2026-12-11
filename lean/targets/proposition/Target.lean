import Mathlib

def wishpool_target_prop : Prop :=
  let c : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun k => if k = 0 then 1 else 0)
      (fun m prev k =>
        match k with
        | 0 => 0
        | k + 1 => prev k + m * prev (k + 1))
  ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    c (p - 1) (j - 1) * c (n - 1) (p - 1) * c n j ≤
      c p j * c n p * c (n - 1) (j - 1)
