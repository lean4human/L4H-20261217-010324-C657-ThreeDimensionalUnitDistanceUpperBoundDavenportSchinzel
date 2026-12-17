import Mathlib

noncomputable def unitDistancePairs {d : ℕ} (points : Finset (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact ((points.powersetCard 2).filter fun pair =>
    ∃ x ∈ pair, ∃ y ∈ pair, dist x y = 1).card

noncomputable def maxUnitDistances (d n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin d)),
    points.card = n ∧ unitDistancePairs points = k}

noncomputable def davenportSchinzelSix (n : ℕ) : ℕ :=
  sSup {length : ℕ | ∃ word : Fin length → Fin n,
    (∀ i j : Fin length, i.val + 1 = j.val → word i ≠ word j) ∧
    ¬ ∃ (a b : Fin n) (positions : Fin 8 → Fin length),
      a ≠ b ∧ StrictMono positions ∧
      ∀ j : Fin 8, word (positions j) = if j.val % 2 = 0 then a else b}

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (maxUnitDistances 3 n : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) *
      ((davenportSchinzelSix n : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ)
