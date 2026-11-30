import FenetresQuet
import CroissanceQuet
import LimitesPremiers
import PontRangs

namespace Quet
open Filter Asymptotics
open scoped Topology Asymptotics

/-- Uniform second-order asymptotics of the two branches of the Quet permutation. -/
theorem deux_lignes_A127202 : TwoLines := by
  have windows : PrimeWindows := prime_windows_concrete
  apply twoLines_of_prime_bounds prime_count_eps _ _ ordinary_excursions
  · intro ε hε
    filter_upwards [prime_delay_eps windows ε hε] with p h
    intro hp
    simpa only [Nat.cast_sub (mexAt_le_self hp.pos)] using h hp
  · exact following_gap_eps_of_bounds windows followingPrime (fun p => (following_spec p).1)
      (fun hq hgt => following_min hq hgt) (fun hp => following_le_twice hp)

open OMA.S_oeis_a127202

/-- Same certificate stated directly in terms of the registered sequence and the natural log,
without any auxiliary definitions used by the proof. -/
theorem asymptotique_explicite :
    (fun n : ℕ => (a n : ℝ) -
      (if a n % 2 = 0 ∧ Nat.Prime (a n / 2) then (2 : ℝ) else 1) *
        ((n : ℝ) - ((n : ℝ) / Real.log n) / 2)) =o[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log n) :=
  deux_lignes_A127202

theorem critere_branche_haute (n : ℕ) :
    (a n % 2 = 0 ∧ Nat.Prime (a n / 2)) ↔
      ∃ p : ℕ, p.Prime ∧ a n = 2 * p := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨a n / 2, hp, by omega⟩
  · rintro ⟨p,hp,e⟩
    simp [e,hp]

#print axioms deux_lignes_A127202
#print axioms asymptotique_explicite
#print axioms critere_branche_haute
end Quet

theorem OMA.solution : type_of% @OMA.S_oeis_a127202.main :=
  Quet.asymptotique_explicite
#print axioms OMA.solution
