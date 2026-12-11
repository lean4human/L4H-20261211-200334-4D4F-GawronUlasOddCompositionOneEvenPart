import Mathlib

def wishpool_target_prop : Prop :=
  let compositionCount (A : Set ℕ) (i n : ℕ) : ℕ :=
    Nat.card { parts : Fin i → Fin (n + 1) //
      (∀ j : Fin i, 0 < (parts j).val ∧ (parts j).val ∈ A) ∧
        Finset.sum Finset.univ (fun j : Fin i => (parts j).val) = n }
  let alternatingSum (A : Set ℕ) (n : ℕ) : ℤ :=
    Finset.sum (Finset.range (n + 1))
      (fun i => (-1 : ℤ) ^ i * (compositionCount A i n : ℤ))
  ∀ B : Set ℕ, (∀ a ∈ B, Odd a) →
    ∃ b : ℕ, 0 < b ∧ Even b ∧
      ∀ n : ℕ, 0 ≤ (-1 : ℤ) ^ n * alternatingSum (B ∪ ({b} : Set ℕ)) n
