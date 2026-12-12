import Mathlib

/-- The coefficients in Theorem 5.5 are weakly unimodal exactly for the
moduli in the stated classification. When there is one distinct prime divisor,
the only family of types is the empty family, giving the polynomial 1. -/
def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n →
      let primes := n.primeFactors
      let types := (primes.powerset.erase ∅).erase primes
      let jacobsonRadicalSize := n / primes.prod (fun p => p)
      let weight := fun A : Finset ℕ =>
        jacobsonRadicalSize * ((primes \ A).prod fun p => p - 1)
      let intersecting := fun F : Finset (Finset ℕ) =>
        ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty
      let coeff := fun d : ℕ =>
        (types.powerset.filter fun F =>
          intersecting F ∧
            (∀ H ∈ types.powerset, F ⊆ H → intersecting H → F = H) ∧
            F.sum weight = d).card
      (∃ m : ℕ,
        (∀ d : ℕ, d < m → coeff d ≤ coeff (d + 1)) ∧
        (∀ d : ℕ, m ≤ d → coeff (d + 1) ≤ coeff d)) ↔
      ((∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ n = p ^ e) ∨ n = 6)
