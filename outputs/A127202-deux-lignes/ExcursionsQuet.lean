import PremiersQuet
import RangQuet

namespace Quet
open OMA.S_oeis_a127202 Finset

theorem prime_rank_strictMono {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    rank p < rank q := prime_index_order hp hq h (a_rank p) (a_rank q)

theorem rank_double_prime {q : ℕ} (hq : q.Prime) : rank (2*q) = rank q + 1 := by
  have h := prime_followed_by_double hq (a_rank q)
  simpa only [rank_a] using congrArg rank h.symm

theorem mem_seenThrough_iff_rank {x t : ℕ} :
    x ∈ seenThrough t ↔ 0 < x ∧ rank x ≤ t := by
  constructor
  · rintro h
    obtain ⟨i, hi, ht, rfl⟩ := mem_seenThrough.mp h
    exact ⟨OMA.supporting_positivity.1 _ hi, by simpa only [rank_a]⟩
  · rintro ⟨hx, ht⟩
    exact mem_seenThrough.mpr ⟨rank x, rank_pos hx, ht, a_rank _⟩

theorem mem_bigDoubles_iff {z p : ℕ} :
    z ∈ bigDoubles p ↔ ∃ q, q.Prime ∧ q < p ∧ p < 2*q ∧ 2*q = z := by
  simp only [bigDoubles, mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨q, ⟨⟨l,u⟩,hp⟩, e⟩
    have := hp.pos
    exact ⟨q, hp, by omega, by omega, e⟩
  · rintro ⟨q, hp, hq, hl, e⟩
    exact ⟨q, ⟨⟨by omega, by omega⟩, hp⟩, e⟩

theorem bigDoubles_subset {p : ℕ} (hp : p.Prime) :
    bigDoubles p ⊆ seenThrough (rank p) \ Ioc 0 p := by
  intro z hz
  obtain ⟨q,hq,small,large,rfl⟩ := mem_bigDoubles_iff.mp hz
  have lt := prime_rank_strictMono hq hp small
  exact mem_sdiff.mpr ⟨mem_seenThrough_iff_rank.mpr ⟨by omega,
    by rw [rank_double_prime hq]; omega⟩, fun h => by have := mem_Ioc.mp h; omega⟩

theorem prime_double_seen_above_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    2*q ∈ seenThrough (rank p) \ Ioc 0 p ↔ 2*q ∈ bigDoubles p := by
  constructor
  · intro h
    obtain ⟨seen, outside⟩ := mem_sdiff.mp h
    have hqpos := hq.pos
    have large : p < 2*q := by
      by_contra! hle
      exact outside (mem_Ioc.mpr ⟨by omega,hle⟩)
    have smallerRank := (mem_seenThrough_iff_rank.mp seen).2
    rw [rank_double_prime hq] at smallerRank
    have smaller : q < p := by
      rcases lt_trichotomy q p with h | eq | h
      · exact h
      · rw [eq] at smallerRank; omega
      · have := prime_rank_strictMono hp hq h; omega
    exact mem_bigDoubles_iff.mpr ⟨q,hq,smaller,large,rfl⟩
  · exact fun h => bigDoubles_subset hp h

private noncomputable abbrev predValue (x : ℕ) := a (rank x - 1)

private theorem extra_structure {p x : ℕ} (hp : p.Prime) (hx : x ∈ extraAt p) :
    3 ≤ rank x ∧ 2 ≤ predValue x ∧ predValue x < p ∧ ¬(predValue x).Prime ∧
    ∀ k r, rank x ≤ k → a k < p → 1 < r → r ∣ predValue x → ¬r ∣ a k := by
  obtain ⟨high, notDouble⟩ := mem_sdiff.mp hx
  obtain ⟨seen, outside⟩ := mem_sdiff.mp high
  obtain ⟨positive, leRank⟩ := mem_seenThrough_iff_rank.mp seen
  have bigger : p < x := by
    by_contra! hle
    exact outside (mem_Ioc.mpr ⟨positive,hle⟩)
  have before : rank x < rank p := by
    by_contra! ge
    have e : rank x = rank p := by omega
    have : x = p := by simpa only [a_rank] using congrArg a e
    omega
  have hb : 2 < p := by
    by_contra! hle
    have ep : p = 2 := le_antisymm hle hp.two_le
    subst p
    have two : rank 2 = 2 := rank_a 2
    rw [two] at before
    have nz := rank_pos positive
    have eq : rank x = 1 := by omega
    have v := a_rank x
    rw [eq] at v
    change 1 = x at v
    omega
  obtain ⟨hi, low, small, blocked⟩ :=
    escape_below_prime hp hb (a_rank p) before (by simpa only [a_rank] using bigger)
  refine ⟨hi, low, small, ?_, blocked⟩
  intro hy
  have hdouble := prime_followed_by_double (t := rank x-1) hy rfl
  rw [show rank x-1+1 = rank x by omega, a_rank] at hdouble
  exact notDouble (mem_bigDoubles_iff.mpr
    ⟨predValue x,hy,small,by rw [← hdouble]; exact bigger,hdouble.symm⟩)

/-- At a prime p, the number of already chosen ordinary terms greater than p
is bounded by the number of primes through the integer square root of p. -/
theorem extraAt_card_le {p : ℕ} (hp : p.Prime) :
    (extraAt p).card ≤ p.sqrt.primeCounting := by
  let f := fun x => (predValue x).minFac
  have fp (x : ℕ) (hx : x ∈ extraAt p) : (f x).Prime :=
    Nat.minFac_prime (by have := (extra_structure hp hx).2.1; omega)
  have small {x : ℕ} (hx : x ∈ extraAt p) : f x ≤ p.sqrt := by
    obtain ⟨_, low, lt, comp, _⟩ := extra_structure hp hx
    exact Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) comp).trans lt.le)
  have separated {x y : ℕ} (hx : x ∈ extraAt p) (hy : y ∈ extraAt p)
      (lt : rank x < rank y) : f x ≠ f y := by
    have block := (extra_structure hp hx).2.2.2.2 (rank y-1) (f x) (by omega)
      (extra_structure hp hy).2.2.1 (fp x hx).one_lt (Nat.minFac_dvd _)
    exact fun eq => block (eq ▸ Nat.minFac_dvd (predValue y))
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact Nat.mem_primesLE.mpr ⟨small hx,fp x hx⟩
  · intro x hx y hy eq
    rcases lt_trichotomy (rank x) (rank y) with h | h | h
    · exact (separated hx hy h eq).elim
    · simpa only [a_rank] using congrArg a h
    · exact (separated hy hx h eq.symm).elim

#print axioms bigDoubles_subset
#print axioms prime_double_seen_above_iff
#print axioms extraAt_card_le

theorem extra_factor {p z : ℕ} (hp : p.Prime) (hz : z ∈ extraAt p) :
    ∃ q, q.Prime ∧ q ∣ a (rank z-1) ∧ q ≤ p.sqrt := by
  obtain ⟨_, low, lt, composite, _⟩ := extra_structure hp hz
  exact ⟨(predValue z).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _,
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) composite).trans lt.le)⟩

/-- Every smaller multiple of any nontrivial divisor of the trigger was
already seen before the excursion. -/
theorem consumed_before_excursion {p z q w : ℕ} (hp : p.Prime) (hz : z ∈ extraAt p)
    (hq : 1 < q) (hy : q ∣ a (rank z-1)) (hw : q ∣ w) (hlt : w < z) :
    rank w < rank z := by
  by_contra! h
  obtain ⟨_, low, _, _, _⟩ := extra_structure hp hz
  have gone := mem_sdiff.mp (show _ from hz)
  have above := mem_sdiff.mp gone.1
  have seen := mem_seenThrough_iff_rank.mp above.1
  have pz : p < z := by
    by_contra! hle
    exact above.2 (mem_Ioc.mpr ⟨seen.1,hle⟩)
  have rlt : rank z < rank p := by
    by_contra! ge
    have e : rank z = rank p := by omega
    have : z = p := by simpa only [a_rank] using congrArg a e
    omega
  have hp2 : 2 < p := lt_of_le_of_lt low (extra_structure hp hz).2.2.1
  -- The stronger saturation fact allows any later value below z here.
  exact (saturation_below_chosen hp hp2 (a_rank p) rlt (by simpa only [a_rank] using pz)
    h (by simpa only [a_rank] using hlt) hq hy) (by simpa only [a_rank] using hw)

end Quet
