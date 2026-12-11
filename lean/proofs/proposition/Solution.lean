import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  obtain ⟨b, hb, hEven, hsign⟩ := h ∅ (by simp)
  specialize hsign b
  rw [Set.empty_union] at hsign
  let Parts (i : ℕ) :=
    { parts : Fin i → Fin (b + 1) //
      (∀ j : Fin i, 0 < (parts j).val ∧ (parts j).val ∈ ({b} : Set ℕ)) ∧
        Finset.sum Finset.univ (fun j : Fin i => (parts j).val) = b }
  have all_eq (i : ℕ) (p : Parts i) (j : Fin i) : (p.val j).val = b :=
    Set.mem_singleton_iff.mp (p.property.1 j).2
  have length_eq (i : ℕ) (p : Parts i) : i = 1 := by
    have hsum : i * b = b := by
      simpa [all_eq i p, nsmul_eq_mul] using p.property.2
    exact Nat.eq_of_mul_eq_mul_right hb (by simpa using hsum)
  have h_one : Nat.card (Parts 1) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    constructor
    · refine ⟨fun p q => Subtype.ext (funext fun j => Fin.ext ?_)⟩
      rw [all_eq 1 p j, all_eq 1 q j]
    · refine ⟨⟨fun _ => ⟨b, Nat.lt_succ_self b⟩, ?_, ?_⟩⟩
      · intro j
        exact ⟨hb, rfl⟩
      · simp
  have h_zero (i : ℕ) (hi : i ≠ 1) : Nat.card (Parts i) = 0 := by
    let : IsEmpty (Parts i) := ⟨fun p => hi (length_eq i p)⟩
    exact Nat.card_of_isEmpty
  change 0 ≤ (-1 : ℤ) ^ b * ∑ i ∈ Finset.range (b + 1),
    (-1 : ℤ) ^ i * (Nat.card (Parts i) : ℤ) at hsign
  have hsum : (∑ i ∈ Finset.range (b + 1),
      (-1 : ℤ) ^ i * (Nat.card (Parts i) : ℤ)) = -1 := by
    rw [Finset.sum_eq_single 1]
    · rw [h_one]
      norm_num
    · intro i _ hi
      rw [h_zero i hi]
      simp
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [hsum, hEven.neg_one_pow] at hsign
  norm_num at hsign
