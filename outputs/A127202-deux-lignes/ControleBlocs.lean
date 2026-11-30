import Mathlib

/-!
Finite combinatorics of the persistent-hole argument for OEIS A127202.

In a block, N denotes a nonmultiple, and the optional marked positions
are the odd primes in the parity case. No asymptotic assertion is assumed.
-/

namespace QuetBlocks

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Number of true entries before time n. -/
def hits (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, bit (f i)

private theorem hits_succ (f : ℕ → Bool) (n : ℕ) :
    hits f (n + 1) = hits f n + bit (f n) := by
  simp [hits, Finset.sum_range_succ]

/-- The charging inequality with two boundary positions in reserve. -/
private theorem reserve (u marked : ℕ → Bool)
    (distance : ∀ i, u i = true → u (i+2) = false)
    (left : ∀ i, marked (i+1) = true → u i = false)
    (right : ∀ i, marked i = true → u (i+1) = false) (n : ℕ) :
    hits u (n+2) + hits marked (n+1) ≤ 2 + hits (fun i => !(u i)) n := by
  induction n with
  | zero =>
    have h := right 0
    rw [hits_succ u 1, hits_succ u 0, hits_succ marked 0]
    simp only [hits, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases hm : marked 0 <;> simp_all [bit]
  | succ n ih =>
    have step : bit (u (n+2)) + bit (marked (n+1)) ≤ bit (!(u n)) := by
      have hc := distance n
      have hl := left n
      have hr := right (n+1)
      cases h0 : u n <;> cases h2 : u (n+2) <;> cases hm : marked (n+1) <;>
        simp_all [bit, Nat.add_assoc]
    rw [show (n+1)+2 = (n+2)+1 by omega, hits_succ u, hits_succ marked (n+1),
        hits_succ (fun i => !(u i)) n]
    omega

/-- Finite version of (3). Only constraints within the specified block are needed.
The marked signal may be constantly false, giving the unweighted bound. -/
theorem count_block (u marked : ℕ → Bool) (n : ℕ)
    (distance : ∀ i, i+2 < n → u i = true → u (i+2) = false)
    (left : ∀ i, i+1 < n → marked (i+1) = true → u i = false)
    (right : ∀ i, i+1 < n → marked i = true → u (i+1) = false) :
    hits u n + hits marked n ≤ 2 + hits (fun i => !(u i)) n := by
  let cut (f : ℕ → Bool) (i : ℕ) := if i < n then f i else false
  have hd (i : ℕ) : cut u i = true → cut u (i+2) = false := by
    by_cases hi : i+2 < n
    · simpa [cut, hi, show i < n by omega] using distance i hi
    · simp [cut, hi]
  have hl (i : ℕ) : cut marked (i+1) = true → cut u i = false := by
    by_cases hi : i+1 < n
    · simpa [cut, hi, show i < n by omega] using left i hi
    · simp [cut, hi]
  have hr (i : ℕ) : cut marked i = true → cut u (i+1) = false := by
    by_cases hi : i+1 < n
    · simpa [cut, hi, show i < n by omega] using right i hi
    · simp [cut, hi]
  have same (f : ℕ → Bool) : hits (cut f) n = hits f n := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [cut, Finset.mem_range.mp hi]
  have comp : hits (fun i => !(cut u i)) n = hits (fun i => !(u i)) n := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [cut, Finset.mem_range.mp hi]
  have h := reserve (cut u) (cut marked) hd hl hr n
  rw [hits_succ (cut u) (n+1), hits_succ (cut u) n, hits_succ (cut marked) n,
      same, same, comp] at h
  omega

/-- If the greedy rule skipped all of a finite nonempty set, the gcd
with the gcd of that set is exactly the incoming gcd. -/
theorem skipped_set_gcd {S : Finset ℕ} {y g : ℕ} (hS : S.Nonempty)
    (reject : ∀ s ∈ S, Nat.gcd y s = g) : Nat.gcd y (S.gcd id) = g := by
  obtain ⟨s, hs⟩ := hS
  apply Nat.dvd_antisymm
  · rw [← reject s hs]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hs))
  · apply Nat.dvd_gcd
    · rw [← reject s hs]
      exact Nat.gcd_dvd_left _ _
    · apply Finset.dvd_gcd
      intro t ht
      rw [← reject t ht]
      exact Nat.gcd_dvd_right _ _

private theorem gcd_one {ell x : ℕ} (p : ell.Prime) (h : ¬ ell ∣ x) (e : ℕ) :
    Nat.gcd x (ell ^ e) = 1 :=
  (p.coprime_iff_not_dvd.mpr h).symm.pow_right e

/-- The balance (3) for an arbitrarily long block with a persistent
prime-power-gcd witness. The block entries are v(2),...,v(n+1).
The two earlier values supply history for the greedy update. The three
marker hypotheses are automatic with no markers; for parity they express
that the marked primes are odd, meet a coprime predecessor, and are
followed by an even term whenever the successor is inside the block. -/
theorem persistent_block_balance
    (v : ℕ → ℕ) (marked : ℕ → Bool) (n ell e : ℕ)
    (prime : ell.Prime) (positive_exp : e ≠ 0)
    (S : Finset ℕ) (nonempty : S.Nonempty) (power : S.gcd id = ell ^ e)
    (change : ∀ j, j < n → Nat.gcd (v (j+1)) (v (j+2)) ≠ Nat.gcd (v j) (v (j+1)))
    (skipped : ∀ j, j < n → ¬ ell ∣ v (j+2) →
      ∀ s ∈ S, Nat.gcd (v (j+1)) s = Nat.gcd (v j) (v (j+1)))
    (markN : ∀ j, j < n → marked j = true → ¬ ell ∣ v (j+2))
    (markCoprime : ∀ j, j < n → marked j = true → Nat.gcd (v (j+1)) (v (j+2)) = 1)
    (markNext : ∀ j, j+1 < n → marked j = true → ell ∣ v (j+3)) :
    hits (fun i => decide (¬ ell ∣ v (i+2))) n + hits marked n ≤
      2 + hits (fun i => decide (ell ∣ v (i+2))) n := by
  have guard (j : ℕ) (hj : j < n) (hz : ¬ ell ∣ v (j+2)) :
      Nat.gcd (v j) (v (j+1)) = Nat.gcd (v (j+1)) (ell ^ e) := by
    rw [← power]
    exact (skipped_set_gcd nonempty (skipped j hj hz)).symm
  let u := fun j => decide (¬ ell ∣ v (j+2))
  have dist (i : ℕ) (hi : i+2 < n) : u i = true → u (i+2) = false := by
    simp only [u, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
    intro first
    by_contra last
    have hlast := guard (i+2) hi last
    by_cases middle : ell ∣ v (i+3)
    · have hd := Nat.dvd_gcd middle (dvd_pow_self ell positive_exp)
      rw [← hlast] at hd
      exact first (dvd_trans hd (Nat.gcd_dvd_left _ _))
    · have hmiddle := guard (i+1) (by omega) middle
      rw [gcd_one prime first] at hmiddle
      rw [gcd_one prime middle] at hlast
      exact change (i+1) (by omega) (hlast.trans hmiddle.symm)
  have left (i : ℕ) (hi : i+1 < n) (hm : marked (i+1) = true) : u i = false := by
    simp only [u, decide_eq_false_iff_not, not_not]
    by_contra odd
    have h := guard (i+1) hi (markN _ hi hm)
    rw [gcd_one prime odd] at h
    exact change (i+1) hi ((markCoprime _ hi hm).trans h.symm)
  have right (i : ℕ) (hi : i+1 < n) (hm : marked i = true) : u (i+1) = false := by
    simpa [u] using markNext i hi hm
  simpa [u] using count_block u marked n dist left right

/-- A prime-power witness forces *every* hole at that checkpoint
to be a multiple of its prime base. -/
theorem holes_are_multiples
    {S holes : Finset ℕ} {ell e g : ℕ} (p : ell.Prime) (hg : g ≠ 1)
    (incl : S ⊆ holes) (power : S.gcd id = ell ^ e)
    (divides : ∀ x ∈ holes, g ∣ x) : ∀ x ∈ holes, ell ∣ x := by
  have hd : g ∣ S.gcd id := Finset.dvd_gcd (fun s hs => divides s (incl hs))
  rw [power] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow p).mp hd
  have pos : k ≠ 0 := by rintro rfl; simp_all
  intro x hx
  apply dvd_trans _ (divides x hx)
  rw [hk]
  exact dvd_pow_self _ pos

def weight (ell x : ℕ) : ℤ := 2 * (if ell ∣ x then 1 else 0) - 1

/-- The signed number of multiples minus nonmultiples in a finite set. -/
def balance (ell : ℕ) (U : Finset ℕ) : ℤ := ∑ x ∈ U, weight ell x

theorem balance_eq_card (ell : ℕ) (U : Finset ℕ) :
    balance ell U = 2 * ((U.filter (ell ∣ ·)).card : ℤ) - U.card := by
  simp only [balance, weight, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

theorem balance_error (ell : ℕ) (E : Finset ℕ) :
    |balance ell E| ≤ (E.card : ℤ) := by
  have h : (E.filter (ell ∣ ·)).card ≤ E.card := Finset.card_filter_le _ _
  rw [balance_eq_card, abs_le]
  omega

/-- Exact identity (5), including the sign of the missing terms.
Here U is the set already seen and doubles is the set of exceptional
prime doubles. The identity itself needs only their location. -/
theorem checkpoint_balance (ell r : ℕ) (U doubles : Finset ℕ)
    (whereD : doubles ⊆ U \ Finset.Ioc 0 r)
    (holes : ∀ x ∈ Finset.Ioc 0 r \ U, ell ∣ x) :
    balance ell U = 2 * ((r / ell : ℕ) : ℤ) - r -
      ((Finset.Ioc 0 r \ U).card : ℤ) +
      balance ell doubles + balance ell ((U \ Finset.Ioc 0 r) \ doubles) := by
  let I := Finset.Ioc 0 r
  have h1 := Finset.sum_inter_add_sum_sdiff U I (weight ell)
  have h2 := Finset.sum_inter_add_sum_sdiff I U (weight ell)
  have h3 := Finset.sum_sdiff (f := weight ell) whereD
  change balance ell (U ∩ I) + balance ell (U \ I) = balance ell U at h1
  change balance ell (I ∩ U) + balance ell (I \ U) = balance ell I at h2
  rw [Finset.inter_comm I U] at h2
  have hI : balance ell I = 2 * ((r/ell : ℕ) : ℤ) - r := by
    simp [I, balance_eq_card, Nat.Ioc_filter_dvd_card_eq_div]
  have hh : balance ell (I \ U) = ((I \ U).card : ℤ) := by
    rw [balance_eq_card]
    have hf : (I \ U).filter (ell ∣ ·) = I \ U := Finset.filter_true_of_mem holes
    rw [hf]
    ring
  change balance ell U = _ - _ - ((I \ U).card : ℤ) + _ + balance ell ((U \ I) \ doubles)
  change balance ell ((U \ I) \ doubles) + balance ell doubles = balance ell (U \ I) at h3
  omega

/-- For an odd prime ell, at most one member of a set of doubles of
primes contributes +1, namely 2*ell. -/
theorem odd_prime_double_error {ell : ℕ} (p : ell.Prime) (odd : ell ≠ 2)
    (D : Finset ℕ) (double : ∀ x ∈ D, ∃ q, q.Prime ∧ x = 2*q) :
    -(D.card : ℤ) ≤ balance ell D ∧ balance ell D ≤ -(D.card : ℤ) + 2 := by
  have incl : D.filter (ell ∣ ·) ⊆ {2*ell} := by
    intro x hx
    obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨q, hq, rfl⟩ := double x hx
    have hne : ¬ ell ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp h)
    have he := (Nat.prime_dvd_prime_iff_eq p hq).mp ((p.dvd_mul.mp hd).resolve_left hne)
    simp [he]
  have h : (D.filter (ell ∣ ·)).card ≤ 1 := by
    simpa using Finset.card_le_card incl
  rw [balance_eq_card]
  omega

/-- Data from the preliminary prime-order and prime-doubling theorems.
The bound on the number of ordinary excursions is not a field: the next
two results retain their actual finite counts. -/
structure Checkpoint (r : ℕ) where
  seen : Finset ℕ
  doubles : Finset ℕ
  location : doubles ⊆ seen \ Finset.Ioc 0 r
  twicePrime : ∀ x ∈ doubles, ∃ q, q.Prime ∧ x = 2*q
  doubleCount : doubles.card + (r/2).primeCounting + 1 = r.primeCounting

def Checkpoint.holes {r : ℕ} (A : Checkpoint r) := Finset.Ioc 0 r \ A.seen
def Checkpoint.extra {r : ℕ} (A : Checkpoint r) := (A.seen \ Finset.Ioc 0 r) \ A.doubles

private theorem Checkpoint.identity {r : ℕ} (A : Checkpoint r) (ell : ℕ)
    (h : ∀ x ∈ A.holes, ell ∣ x) :
    balance ell A.seen = 2 * ((r/ell : ℕ) : ℤ) - r - (A.holes.card : ℤ) +
      balance ell A.doubles + balance ell A.extra :=
  checkpoint_balance _ _ _ _ A.location h

private theorem Checkpoint.evenDoubles {r : ℕ} (A : Checkpoint r) :
    balance 2 A.doubles = (A.doubles.card : ℤ) := by
  have h : A.doubles.filter (2 ∣ ·) = A.doubles := by
    apply Finset.filter_true_of_mem
    intro x hx
    obtain ⟨q, _, rfl⟩ := A.twicePrime x hx
    exact dvd_mul_right _ _
  rw [balance_eq_card, h]
  ring

/-- Finite, explicit exclusion of a parity record. All prime counts
are Mathlib's prime-counting function. -/
theorem parity_record_excluded {Q P : ℕ} (A : Checkpoint Q) (B : Checkpoint P)
    (oddQ : Q % 2 = 1) (oddP : P % 2 = 1)
    (holesA : ∀ x ∈ A.holes, 2 ∣ x) (holesB : ∀ x ∈ B.holes, 2 ∣ x)
    (drift : (P.primeCounting : ℤ) - Q.primeCounting - 2 ≤
      balance 2 B.seen - balance 2 A.seen)
    (enoughPrimes : (Q/2).primeCounting + 2 + A.extra.card + B.extra.card <
      (P/2).primeCounting) : B.holes.card < A.holes.card := by
  have a := A.identity 2 holesA
  have b := B.identity 2 holesB
  rw [A.evenDoubles] at a
  rw [B.evenDoubles] at b
  have ha := abs_le.mp (balance_error 2 A.extra)
  have hb := abs_le.mp (balance_error 2 B.extra)
  have hQ := A.doubleCount
  have hP := B.doubleCount
  omega

/-- Finite exclusion for an odd prime base. The margin +7 explicitly
covers the integer floors, boundary N's, and the one possible double
that is a multiple of the odd prime. -/
theorem odd_record_excluded {Q P ell : ℕ} (A : Checkpoint Q) (B : Checkpoint P)
    (p : ell.Prime) (odd : ell ≠ 2) (hQP : Q ≤ P)
    (holesA : ∀ x ∈ A.holes, ell ∣ x) (holesB : ∀ x ∈ B.holes, ell ∣ x)
    (drift : (-2 : ℤ) ≤ balance ell B.seen - balance ell A.seen)
    (span : 3 * ((P/2).primeCounting - (Q/2).primeCounting +
      A.extra.card + B.extra.card + 7) < P-Q) : B.holes.card < A.holes.card := by
  have a := A.identity ell holesA
  have b := B.identity ell holesB
  have ha := abs_le.mp (balance_error ell A.extra)
  have hb := abs_le.mp (balance_error ell B.extra)
  have da := odd_prime_double_error p odd A.doubles A.twicePrime
  have db := odd_prime_double_error p odd B.doubles B.twicePrime
  have hQ := A.doubleCount
  have hP := B.doubleCount
  have countMono := Nat.monotone_primeCounting hQP
  have halfMono := Nat.monotone_primeCounting (Nat.div_le_div_right (c := 2) hQP)
  have base : 3 ≤ ell := by have := p.two_le; omega
  have divMono : (P-Q)/ell ≤ (P-Q)/3 := Nat.div_le_div_left base (by decide)
  have floor := Nat.add_div_le_div_add_div_add_one Q (P-Q) ell
  rw [show Q + (P-Q) = P by omega] at floor
  omega

#print axioms QuetBlocks.persistent_block_balance
#print axioms QuetBlocks.checkpoint_balance
#print axioms QuetBlocks.parity_record_excluded
#print axioms QuetBlocks.odd_record_excluded

end QuetBlocks
