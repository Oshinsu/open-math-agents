import PositiviteQuet

namespace Quet

open OMA.S_oeis_a127202 Filter

theorem next_value (n : ℕ) : a (n+3) = nextTerm (build n) := by
  simp [a, build, show n+3-2 = n+1 by omega]

theorem shape (n : ℕ) : ∃ t, build n = a (n+2) :: a (n+1) :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨a (n+1) :: t, by rw [build, ← next_value, ht]⟩

theorem mem_history (n h : ℕ) :
    h ∈ build n ↔ ∃ j, 1 ≤ j ∧ j ≤ n+2 ∧ a j = h := by
  induction n with
  | zero =>
    constructor
    · intro hh
      rcases List.mem_cons.mp hh with he | ht
      · exact ⟨2, by decide, by decide, he.symm⟩
      · exact ⟨1, by decide, by decide, (List.mem_singleton.mp ht).symm⟩
    · rintro ⟨j, hj, hj', rfl⟩
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> decide
  | succ n ih =>
    rw [build, List.mem_cons, ← next_value, ih]
    constructor
    · rintro (he | ⟨j,hj,hj',he⟩)
      · exact ⟨n+3, by omega, by omega, he.symm⟩
      · exact ⟨j, hj, by omega, he⟩
    · rintro ⟨j,hj,hj',he⟩
      by_cases htop : j = n+3
      · exact Or.inl (htop ▸ he.symm)
      · exact Or.inr ⟨j,hj,by omega,he⟩

/-- The bounded search implements the global greedy rule, even for candidates
outside its search range. -/
theorem greedy (n : ℕ) :
    IsLeast {h : ℕ | 0 < h ∧ (∀ j, 1 ≤ j → j ≤ n+2 → a j ≠ h) ∧
      Nat.gcd h (a (n+2)) ≠ Nat.gcd (a (n+2)) (a (n+1))} (a (n+3)) := by
  obtain ⟨t, ht⟩ := shape n
  let ok := fun h => decide (0 < h ∧ h ∉ build n ∧
    Nat.gcd h (a (n+2)) ≠ Nat.gcd (a (n+2)) (a (n+1)))
  let bound := (build n).foldl max 0 * ((build n).length + 4) + 2
  have hv : a (n+3) = ((List.range bound).find? ok).getD 0 := by
    rw [next_value]; simp only [ok, bound, ht, nextTerm]
  have hm (h : ℕ) : h ∉ build n ↔ (∀ j, 1 ≤ j → j ≤ n+2 → a j ≠ h) := by
    simp [mem_history]
  have hok (h : ℕ) : ok h ↔ 0 < h ∧ (∀ j, 1 ≤ j → j ≤ n+2 → a j ≠ h) ∧
      Nat.gcd h (a (n+2)) ≠ Nat.gcd (a (n+2)) (a (n+1)) := by
    simp [ok, hm]
  cases he : (List.range bound).find? ok with
  | none =>
    have hp := OMA.supporting_positivity.1 (n+3) (by omega)
    simp [he] at hv
    omega
  | some v =>
    have hh := List.find?_range_eq_some.mp he
    simp [he] at hv
    rw [hv]
    refine ⟨(hok v).mp hh.1, ?_⟩
    intro h hh'
    by_contra! hlt
    have hf := hh.2.2 h hlt
    simp [(hok h).mpr hh'] at hf

theorem a_injective : Function.Injective a := by
  intro i j eq
  by_cases hi : i = 0
  · subst i
    by_contra! ne
    have hp := OMA.supporting_positivity.1 j (by omega)
    have : a 0 = 0 := rfl
    omega
  by_cases hj : j = 0
  · subst j
    have hp := OMA.supporting_positivity.1 i (by omega)
    have : a 0 = 0 := rfl
    omega
  exact OMA.supporting_positivity.2 (show 1 ≤ i by omega) (show 1 ≤ j by omega) eq

theorem a_surjective : Function.Surjective a := by
  intro h
  by_contra missing
  have hn (i : ℕ) : a i ≠ h := fun e => missing ⟨i,e⟩
  have hp : 0 < h := by
    have hz := hn 0
    have : a 0 = 0 := rfl
    omega
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp a_injective.nat_tendsto_atTop) (h+1)
  let edge := fun j => Nat.gcd (a (j+2)) (a (j+1))
  have blocked (j : ℕ) (hj : N ≤ j+3) : Nat.gcd h (a (j+2)) = edge j := by
    by_contra diff
    have le := (greedy j).2 (show h ∈ _ from ⟨hp, fun i _ _ => hn i, diff⟩)
    have gt := hN (j+3) hj
    omega
  have fall (j : ℕ) (hj : N ≤ j) : edge (j+1) < edge j := by
    have b₀ := blocked j (by omega)
    have b₁ := blocked (j+1) (by omega)
    have dvdH : edge (j+1) ∣ h := b₁ ▸ Nat.gcd_dvd_left h (a (j+3))
    have dvdY : edge (j+1) ∣ a (j+2) := Nat.gcd_dvd_right _ _
    have dvd : edge (j+1) ∣ edge j := b₀ ▸ Nat.dvd_gcd dvdH dvdY
    have positive : 0 < edge j := Nat.gcd_pos_of_pos_left _ (OMA.supporting_positivity.1 _ (by omega))
    have diff : edge (j+1) ≠ edge j := (greedy j).1.2.2
    exact lt_of_le_of_ne (Nat.le_of_dvd positive dvd) diff
  have budget (k : ℕ) : edge (N+k) + k ≤ edge N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := fall (N+k) (by omega)
      change edge (N+(k+1)) + (k+1) ≤ edge N
      rw [← Nat.add_assoc N k 1]
      omega
  have := budget (edge N+1)
  omega

theorem a_bijective : Function.Bijective a := ⟨a_injective,a_surjective⟩

#print axioms greedy
#print axioms a_bijective

end Quet
