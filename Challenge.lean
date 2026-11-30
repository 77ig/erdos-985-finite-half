module

public import Init

/-!
# Erdős Problem #985 — Certified Finite Half (Challenge Specification)

Erdős Problem #985 asks whether every odd prime `p` admits a prime primitive root
modulo `p` (necessarily `< p`, or equivalently `≤ p`; note `p = 2` is excluded since
its only primitive root mod 2 is `1`, which is not prime).

Under GRH, McGown–Treviño–Trudgian (2016, Theorem 1) proved that every prime
`p > 2791` has a prime primitive root `< √p - 2 < p`, reducing the problem to the
finite range `3 ≤ p ≤ 2791`.

This standalone specification defines primality and primitive roots using only
Lean's core `Init` arithmetic (`Nat.pow`, `%`, `∣`) and states `Erdos985UpTo B`.
-/

@[expose] public section

namespace Erdos985

/-- A natural number `p` is prime iff `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `q` is a primitive root modulo `p`: `q` is not divisible by `p`,
    `q ^ (p - 1) ≡ 1 (mod p)`, and no smaller positive exponent `d < p - 1`
    satisfies `q ^ d ≡ 1 (mod p)`. -/
def IsPrimitiveRoot (q p : Nat) : Prop :=
  q % p ≠ 0 ∧ q ^ (p - 1) % p = 1 ∧ ∀ d : Nat, 0 < d → d < p - 1 → q ^ d % p ≠ 1

/-- Erdős Problem #985 up to a finite bound `B`: every odd prime `p` with
    `3 ≤ p ≤ B` has a prime primitive root `q < p`. -/
def Erdos985UpTo (B : Nat) : Prop :=
  ∀ p : Nat, 3 ≤ p → p ≤ B → IsPrime p →
    ∃ q : Nat, IsPrime q ∧ q < p ∧ IsPrimitiveRoot q p


public theorem erdos_985_le_10000 : Erdos985UpTo 10000 := by
  sorry

public theorem erdos_985_le_2791 : Erdos985UpTo 2791 := by
  sorry

public theorem erdos_985_le_5000 : Erdos985UpTo 5000 := by
  sorry

end Erdos985
