import SuiteQuet

namespace Quet
open OMA.S_oeis_a127202

noncomputable def rank : ℕ → ℕ := Function.invFun a

@[simp] theorem rank_a (j : ℕ) : rank (a j) = j :=
  Function.leftInverse_invFun a_injective j

@[simp] theorem a_rank (x : ℕ) : a (rank x) = x :=
  Function.rightInverse_invFun a_surjective x

theorem rank_pos {x : ℕ} (hx : 0 < x) : 0 < rank x := by
  by_contra! h
  have hv := a_rank x
  rw [show rank x = 0 by omega] at hv
  change 0 = x at hv
  omega

/-- Values observed from index 1 up to and including t. -/
def seenThrough (t : ℕ) : Finset ℕ := (Finset.Ioc 0 t).image a

@[simp] theorem mem_seenThrough {x t : ℕ} :
    x ∈ seenThrough t ↔ ∃ j, 0 < j ∧ j ≤ t ∧ a j = x := by
  simp [seenThrough, and_assoc]

theorem seenThrough_mono {s t : ℕ} (h : s ≤ t) : seenThrough s ⊆ seenThrough t := by
  intro x hx
  obtain ⟨j, hj, hjs, rfl⟩ := mem_seenThrough.mp hx
  exact mem_seenThrough.mpr ⟨j, hj, le_trans hjs h, rfl⟩

noncomputable def holesAt (p : ℕ) : Finset ℕ := Finset.Ioc 0 p \ seenThrough (rank p)
def bigDoubles (p : ℕ) : Finset ℕ :=
  ((Finset.Ioc (p/2) (p-1)).filter Nat.Prime).image (fun q => 2*q)
noncomputable def extraAt (p : ℕ) : Finset ℕ :=
  (seenThrough (rank p) \ Finset.Ioc 0 p) \ bigDoubles p

end Quet
