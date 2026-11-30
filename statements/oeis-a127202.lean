import Mathlib

/-!
# OEIS A127202: the two asymptotic lines of the Quet permutation

Source: https://oeis.org/A127202 (N. J. A. Sloane, March 12, 2017).
The curves are equations (4) and (5) of https://oeis.org/A283312.
We quantify the unspecified local deviations by uniform little-o at second order.
-/

namespace OMA.S_oeis_a127202

def nextTerm (l : List ℕ) : ℕ :=
  match l with
  | p :: q :: _ =>
    ((List.range ((l.foldl max 0) * (l.length + 4) + 2)).find?
      fun m => decide (0 < m ∧ m ∉ l ∧ Nat.gcd m p ≠ Nat.gcd p q)).getD 0
  | _ => 0

def build : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => nextTerm (build k) :: build k

/-- A127202 with offset 1. -/
def a (n : ℕ) : ℕ := if n ≤ 1 then n else (build (n - 2)).headD 0

open Filter Asymptotics
open scoped Asymptotics

theorem main :
    (fun n : ℕ => (a n : ℝ) -
      (if a n % 2 = 0 ∧ Nat.Prime (a n / 2) then (2 : ℝ) else 1) *
        ((n : ℝ) - ((n : ℝ) / Real.log n) / 2)) =o[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log n) := by
  sorry

end OMA.S_oeis_a127202
