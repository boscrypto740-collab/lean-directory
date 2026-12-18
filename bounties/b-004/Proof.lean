import LeanMultisig.Model.StateMachine

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  -- One step: lastReset never decreases; if it is unchanged, no period
  -- reset happened, so the use comes straight out of remainingAmount.
  have step : ∀ (a a' : SpendingLimit) (u now : Nat),
      spendingLimitUse a u now = .ok a' →
      a.lastReset ≤ a'.lastReset ∧
        (a'.lastReset = a.lastReset → u + a'.remainingAmount = a.remainingAmount) := by
    intro a a' u now ha
    unfold spendingLimitUse at ha
    dsimp only at ha
    by_cases hreset :
        (a.periodSeconds > 0 && now > a.lastReset &&
          now - a.lastReset > a.periodSeconds) = true
    · simp only [hreset, ↓reduceIte] at ha
      have hc : a.periodSeconds > 0 ∧ now > a.lastReset ∧
          now - a.lastReset > a.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
      by_cases hgt : u > a.amount
      · simp [hgt] at ha
      · simp [hgt] at ha
        cases ha
        simp only
        have hper : 0 < (now - a.lastReset) / a.periodSeconds :=
          Nat.div_pos (Nat.le_of_lt hc.2.2) hc.1
        have hpos : 0 < (now - a.lastReset) / a.periodSeconds * a.periodSeconds :=
          Nat.mul_pos hper hc.1
        constructor
        · omega
        · intro heq
          omega
    · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at ha
      by_cases hgt : u > a.remainingAmount
      · simp [hgt] at ha
      · simp [hgt] at ha
        cases ha
        simp only
        constructor
        · exact Nat.le_refl _
        · intro _
          omega
  -- Fold: final lastReset = initial forces every step to be reset-free.
  have aux : ∀ (uses : List (Nat × Nat)) (a a' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) a = .ok a' →
      a'.lastReset = a.lastReset →
      (uses.map Prod.fst).sum + a'.remainingAmount = a.remainingAmount := by
    intro uses
    induction uses with
    | nil =>
        intro a a' ha _
        simp at ha
        cases ha
        simp
    | cons u rest ih =>
        intro a a' ha hsame'
        simp only [List.foldlM_cons] at ha
        cases hstep : spendingLimitUse a u.1 u.2 with
        | error e =>
            simp only [hstep] at ha
            change Except.error e = Except.ok a' at ha
            cases ha
        | ok a₁ =>
            simp only [hstep] at ha
            -- lastReset of the tail result is a'.lastReset = a.lastReset,
            -- and the first step cannot have raised it, else the tail
            -- (which never lowers it) could not come back down.  The
            -- tail monotonicity is obtained from `ih`-style reasoning
            -- via a second induction-free bound: reuse `aux` shape by
            -- first proving the tail keeps lastReset ≥ a₁.lastReset.
            have hmono : ∀ (uses : List (Nat × Nat)) (a a' : SpendingLimit),
                uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) a = .ok a' →
                a.lastReset ≤ a'.lastReset := by
              intro uses
              induction uses with
              | nil =>
                  intro a a' ha
                  simp at ha
                  cases ha
                  exact Nat.le_refl _
              | cons u rest ih =>
                  intro a a' ha
                  simp only [List.foldlM_cons] at ha
                  cases hstep : spendingLimitUse a u.1 u.2 with
                  | error e =>
                      simp only [hstep] at ha
                      change Except.error e = Except.ok a' at ha
                      cases ha
                  | ok a₁ =>
                      simp only [hstep] at ha
                      exact Nat.le_trans (step a a₁ u.1 u.2 hstep).1 (ih a₁ a' ha)
            have h1 := (step a a₁ u.1 u.2 hstep).1
            have h2 := hmono rest a₁ a' ha
            have heq₁ : a₁.lastReset = a.lastReset := by omega
            have heq' : a'.lastReset = a₁.lastReset := by omega
            have htail := ih a₁ a' ha heq'
            have hfirst := (step a a₁ u.1 u.2 hstep).2 heq₁
            simp only [List.map_cons, List.sum_cons]
            omega
  have := aux uses sl sl' h hsame
  omega
