import OMAStatements.S_oeis_a127202

-- Problem: oeis-a127202
-- Credit: @Oshinsu

section
open OMA.S_oeis_a127202

private theorem mem_bound {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max 0 := by
  have hn : l ≠ [] := by intro h; simp [h] at hx
  rw [List.foldl_max_eq_max hn]
  exact le_trans (List.le_max_of_mem hx) (le_max_right _ _)

/-- The next multiple of p above the old maximum M and its successor
have gcd p and 1 with p. Both lie inside the actual search window. -/
private theorem next_good (p q : ℕ) (t : List ℕ) (hp : 2 ≤ p) :
    0 < nextTerm (p :: q :: t) ∧ nextTerm (p :: q :: t) ∉ p :: q :: t := by
  let l := p :: q :: t
  let M := l.foldl max 0
  let u := (M / p + 1) * p
  have hp0 : 0 < p := by omega
  have hpm : p ≤ M := mem_bound (l := l) (by simp [l])
  have hd := Nat.mod_add_div M p
  have hr := Nat.mod_lt M hp0
  have hu : u = M / p * p + p := by simp [u, Nat.add_mul]
  have hd' : M % p + M / p * p = M := by simpa [Nat.mul_comm] using hd
  have hu1 : M < u := by omega
  have hu2 : u ≤ M + p := by omega
  have hw : 2 * M ≤ l.foldl max 0 * (l.length + 4) := by
    calc 2 * M = M * 2 := Nat.mul_comm _ _
         _ ≤ M * (l.length + 4) := Nat.mul_le_mul_left M (by omega)
  have houtside (z : ℕ) (hz : M < z) : z ∉ l :=
    fun h => (Nat.not_le_of_gt hz) (mem_bound h)
  let ok := fun m => decide (0 < m ∧ m ∉ l ∧ Nat.gcd m p ≠ Nat.gcd p q)
  let bound := l.foldl max 0 * (l.length + 4) + 2
  have cand : ∃ z ∈ List.range bound, ok z = true := by
    by_cases h : Nat.gcd p q = 1
    · refine ⟨u, List.mem_range.mpr (show u < bound by dsimp [bound]; omega), ?_⟩
      have hg : Nat.gcd u p = p := by simp [u]
      exact decide_eq_true ⟨by omega, houtside u hu1, by omega⟩
    · refine ⟨1 + u, List.mem_range.mpr (show 1 + u < bound by dsimp [bound]; omega), ?_⟩
      have hg : Nat.gcd (1 + u) p = 1 := by simp [u]
      exact decide_eq_true ⟨by omega, houtside _ (by omega), by omega⟩
  change 0 < ((List.range bound).find? ok).getD 0 ∧
    ((List.range bound).find? ok).getD 0 ∉ l
  cases h : (List.range bound).find? ok with
  | none =>
    obtain ⟨z, hz, hok⟩ := cand
    exact False.elim ((List.find?_eq_none.mp h z hz) hok)
  | some v =>
    have hv := of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1
    exact ⟨hv.1, hv.2.1⟩

private theorem history (n : ℕ) :
    ∃ p q t, build n = p :: q :: t ∧ 2 ≤ p ∧ 1 ∈ build n := by
  induction n with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨p, q, t, he, hp, hone⟩ := ih
    have h := next_good p q t hp
    rw [he] at hone
    have hne : nextTerm (p :: q :: t) ≠ 1 := fun eq => h.2 (eq ▸ hone)
    exact ⟨nextTerm (build n), p, q :: t, by simp [build, he],
      by rw [he]; omega, by simp [build, he, hone]⟩

private theorem fresh (n : ℕ) : 0 < nextTerm (build n) ∧ nextTerm (build n) ∉ build n := by
  obtain ⟨p, q, t, he, hp, _⟩ := history n
  rw [he]
  exact next_good p q t hp

private theorem at_next (n : ℕ) : a (n+3) = nextTerm (build n) := by
  simp [a, build, show n + 3 - 2 = n + 1 by omega]

private theorem earlier (n i : ℕ) (hi : 1 ≤ i) (hle : i ≤ n+2) : a i ∈ build n := by
  induction n with
  | zero =>
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> decide
  | succ n ih =>
    by_cases h : i = n+3
    · simp [h, at_next, build]
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
    rw [at_next]
    exact fun eq => (fresh n).2 (eq ▸ earlier n i hi (by omega))
  · have h1 : i = 1 := by omega
    have h2 : j = 2 := by omega
    subst i; subst j; decide

theorem OMA.supporting_positivity : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧ Set.InjOn a (Set.Ici 1) := by
  constructor
  · intro n hn
    by_cases h : 3 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
      rw [at_next]
      exact (fresh k).1
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun h => distinct hj h eq.symm)
      (le_of_not_gt fun h => distinct hi h eq)

end
