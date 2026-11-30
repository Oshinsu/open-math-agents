import Mathlib

/-! Finite counting for equation (8) of the manuscript.
We use powers of two directly, without introducing the arithmetic function Ω. -/

namespace Quet.Delay

open Finset

/-- If the next two choices both skip the same still available integer,
their incoming gcds decrease by a factor of at least two. -/
theorem double_gcd_le_of_two_rejections {y z h g : ℕ}
    (hy : Nat.gcd y h = g) (hz : Nat.gcd z h = Nat.gcd y z)
    (change : Nat.gcd y z ≠ g) (hg : 0 < g) :
    2 * Nat.gcd y z ≤ g := by
  have hd : Nat.gcd y z ∣ g := by
    rw [← hy]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (hz ▸ Nat.gcd_dvd_right z h)
  obtain ⟨c, hc⟩ := hd
  have h₂ : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all
  calc
    2 * Nat.gcd y z ≤ c * Nat.gcd y z := Nat.mul_le_mul_right _ h₂
    _ = g := by rw [Nat.mul_comm, ← hc]

/-- An incoming-gcd trajectory for a run of length n+1. At every intermediate
position a fixed available h is rejected. -/
theorem run_power_bound (n : ℕ) (v g : ℕ → ℕ) (h : ℕ)
    (incoming : ∀ j < n, g (j+1) = Nat.gcd (v j) (v (j+1)))
    (reject : ∀ j ≤ n, Nat.gcd (v j) h = g j)
    (change : ∀ j < n, g (j+1) ≠ g j)
    (positive : ∀ j ≤ n, 0 < g j) :
    2 ^ n ≤ g 0 := by
  induction n generalizing v g with
  | zero =>
    have hp := positive 0 (by omega)
    norm_num
    omega
  | succ n ih =>
    have tail := ih (fun j => v (j+1)) (fun j => g (j+1))
      (fun j hj => incoming (j+1) (by omega))
      (fun j hj => reject (j+1) (by omega))
      (fun j hj => change (j+1) (by omega))
      (fun j hj => positive (j+1) (by omega))
    have he := incoming 0 (by omega)
    have hg := double_gcd_le_of_two_rejections (reject 0 (by omega))
      ((reject 1 (by omega)).trans he) (he ▸ change 0 (by omega)) (positive 0 (by omega))
    rw [← he] at hg
    rw [pow_succ]
    omega

/-- Packing distinct positive multiples of d in the interval (0,W]. -/
theorem pack_multiples (I : Finset ℕ) (f : ℕ → ℕ) (d W : ℕ)
    (hd : 0 < d) (hinj : (↑I : Set ℕ).InjOn f)
    (bounds : ∀ i ∈ I, 0 < f i ∧ f i ≤ W ∧ d ∣ f i) :
    I.card * d ≤ W := by
  have hcard : I.card ≤ (Icc 1 (W / d)).card := by
    apply card_le_card_of_injOn (fun i => f i / d)
    · intro i hi
      obtain ⟨hp, hb, hv⟩ := bounds i hi
      have he := Nat.div_mul_cancel hv
      have h₁ : 1 ≤ f i / d :=
        (Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hp hv)
      exact mem_Icc.mpr ⟨h₁, Nat.div_le_div_right hb⟩
    · intro i hi j hj he
      apply hinj hi hj
      have ei := Nat.div_mul_cancel (bounds i hi).2.2
      have ej := Nat.div_mul_cancel (bounds j hj).2.2
      dsimp at he
      rw [he] at ei
      omega
  simp at hcard
  exact (Nat.le_div_iff_mul_le hd).mp hcard

private theorem geom_floors (W t : ℕ) :
    (∑ j ∈ range t, W / 2^(j+1)) ≤ W := by
  induction t generalizing W with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    have shift (j : ℕ) : W / 2^(j+1+1) = (W / 2) / 2^(j+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    simp_rw [shift]
    have hx := ih (W / 2)
    simp only [Nat.zero_add, pow_one]
    omega

private theorem truncate_levels (m T : ℕ) (hm : m ≤ T) :
    (∑ j ∈ range T, if j < m then 1 else 0) = m := by
  induction T with
  | zero => simp_all
  | succ T ih =>
    rw [sum_range_succ]
    by_cases h : m ≤ T
    · simp [ih h, Nat.not_lt.mpr h]
    · have he : m = T + 1 := by omega
      subst m
      have hor : ∀ j ∈ range T, (if j < T + 1 then 1 else 0 : ℕ) = 1 :=
        fun j hj => if_pos (by have := mem_range.mp hj; omega)
      rw [sum_congr rfl hor]
      simp

/-- If each run's extra length k_i satisfies 2^k_i (b-i) ≤ W then all b
runs together spend at most 2b+W/4 extra steps. -/
theorem dyadic_budget (k : ℕ → ℕ) (b W : ℕ)
    (bound : ∀ i < b, 2^(k i) * (b-i) ≤ W) :
    (∑ i ∈ range b, k i) ≤ 2*b + W/4 := by
  let T := ∑ i ∈ range b, k i
  let S := fun j => (range b).filter fun i => j + 2 < k i
  have layer (j : ℕ) : (S j).card ≤ W / 2^(j+3) := by
    have hc : (S j).card ≤ (range (W / 2^(j+3))).card := by
      apply card_le_card_of_injOn (fun i : ℕ => b - 1 - i)
      · intro i hi
        obtain ⟨hib, hij⟩ := mem_filter.mp hi
        have hi' := mem_range.mp hib
        have hp : (2:ℕ)^(j+3) ≤ 2^(k i) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul := (Nat.mul_le_mul_right (b-i) hp).trans (bound i hi')
        have hdiv := (Nat.le_div_iff_mul_le (show 0 < (2:ℕ)^(j+3) by positivity)).mpr
          (by simpa [Nat.mul_comm] using hmul : (b-i) * 2^(j+3) ≤ W)
        apply mem_range.mpr
        dsimp only
        omega
      · intro i hi j hj he
        have h₁ := mem_range.mp (mem_filter.mp hi).1
        have h₂ := mem_range.mp (mem_filter.mp hj).1
        dsimp at he
        omega
    simpa using hc
  have extra : (∑ i ∈ range b, (k i - 2)) = ∑ j ∈ range T, (S j).card := by
    calc
      _ = ∑ i ∈ range b, ∑ j ∈ range T, if j+2 < k i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        have hle : k i ≤ T := single_le_sum (fun x hx => Nat.zero_le (k x)) hi
        have he := truncate_levels (k i - 2) T (by omega)
        simpa only [show ∀ j, j < k i - 2 ↔ j+2 < k i from fun j => by omega] using he.symm
      _ = ∑ j ∈ range T, ∑ i ∈ range b, if j+2 < k i then 1 else 0 := sum_comm
      _ = _ := by simp [S, sum_boole]
  have tail : (∑ j ∈ range T, W / 2^(j+3)) ≤ W/4 := by
    have eqv (j : ℕ) : W / 2^(j+3) = (W / 4) / 2^(j+1) := by
      rw [Nat.div_div_eq_div_mul, show j+3 = 2 + (j+1) by omega, pow_add]
      norm_num
    simpa only [eqv] using geom_floors (W/4) T
  have hsum := (sum_le_sum fun j _ => layer j).trans tail
  rw [← extra] at hsum
  calc
    _ ≤ ∑ i ∈ range b, (2 + (k i - 2)) := sum_le_sum fun _ _ => by omega
    _ = 2*b + ∑ i ∈ range b, (k i - 2) := by simp [sum_add_distrib, Nat.mul_comm]
    _ ≤ _ := by omega

/-- A suffix of the pending small values occupies that many distinct
nonzero multiples between 1 and W after reflection at the pending endpoint h. -/
theorem suffix_packing (s : ℕ → ℕ) {i b h W d : ℕ}
    (hd : 0 < d) (endpt : d ∣ h)
    (hdvd : ∀ j, i ≤ j → j < b → d ∣ s j)
    (unique : (↑(range b) : Set ℕ).InjOn s)
    (small : ∀ j < b, s j < h ∧ h - s j ≤ W) :
    (b - i) * d ≤ W := by
  have hx := pack_multiples (Ico i b) (fun j => h - s j) d W hd
  simp only [Nat.card_Ico] at hx
  apply hx
  · intro j hj k hk he
    obtain ⟨_, hj'⟩ := mem_Ico.mp hj
    obtain ⟨_, hk'⟩ := mem_Ico.mp hk
    apply unique (mem_range.mpr hj') (mem_range.mpr hk')
    have := (small j hj').1
    have := (small k hk').1
    dsimp at he
    omega
  · intro j hj
    obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    obtain ⟨h₁, h₂⟩ := small j hi
    exact ⟨by omega, h₂, Nat.dvd_sub endpt (hdvd j lo hi)⟩

/-- Finite upper bound (8). The rows begin at the b successive distinct low
terms s i; run i counts the high choices following s i. The array v records
the values during these rows and g their incoming gcds. The rejection
hypotheses say which still unused small candidates were passed over.
They are local properties of the input, not numerical bounds on the output. -/
theorem block_upper_bound (b h W : ℕ) (s run : ℕ → ℕ) (v g : ℕ → ℕ → ℕ)
    (unique : (↑(range b) : Set ℕ).InjOn s)
    (small : ∀ j < b, s j < h ∧ h - s j ≤ W)
    (start : ∀ i < b, v i 0 = s i)
    (incoming : ∀ i < b, ∀ j, j+1 < run i →
      g i (j+1) = Nat.gcd (v i j) (v i (j+1)))
    (rejectEnd : ∀ i < b, ∀ j < run i, Nat.gcd (v i j) h = g i j)
    (rejectSuffix : ∀ i < b, 0 < run i → ∀ j, i < j → j < b →
      Nat.gcd (v i 0) (s j) = g i 0)
    (change : ∀ i < b, ∀ j, j+1 < run i → g i (j+1) ≠ g i j)
    (positive : ∀ i < b, ∀ j < run i, 0 < g i j) :
    1 + ∑ i ∈ range b, run i ≤ 1 + 3*b + W/4 := by
  have weight (i : ℕ) (hi : i < b) :
      2^(run i - 1) * (b-i) ≤ W := by
    cases he : run i with
    | zero =>
      have hh := suffix_packing s (i := i) (d := 1) (by decide)
        (one_dvd h) (fun j _ _ => one_dvd (s j)) unique small
      simpa [he] using hh
    | succ n =>
      have hg : 2^n ≤ g i 0 := run_power_bound n (v i) (g i) h
        (fun j hj => incoming i hi j (by omega))
        (fun j hj => rejectEnd i hi j (by omega))
        (fun j hj => change i hi j (by omega))
        (fun j hj => positive i hi j (by omega))
      have first := rejectEnd i hi 0 (by omega)
      have hd : g i 0 ∣ h := first ▸ Nat.gcd_dvd_right (v i 0) h
      have allSmall (j : ℕ) (lo : i ≤ j) (up : j < b) : g i 0 ∣ s j := by
        rcases lo.eq_or_lt with hij | hij
        · subst j
          rw [← start i hi, ← first]
          exact Nat.gcd_dvd_left .. 
        · rw [← rejectSuffix i hi (by omega) j hij up]
          exact Nat.gcd_dvd_right ..
      have pack := suffix_packing s (positive i hi 0 (by omega)) hd allSmall unique small
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left (b-i) hg).trans pack
  have hh := dyadic_budget (fun i => run i - 1) b W weight
  have hr : (∑ i ∈ range b, run i) ≤ b + ∑ i ∈ range b, (run i - 1) := by
    calc
      _ ≤ ∑ i ∈ range b, (1 + (run i - 1)) := sum_le_sum fun _ _ => by omega
      _ = _ := by simp [sum_add_distrib]
  omega

/-- Splitting the time interval at just its low values counts each high time
once, including the last possibly incomplete run. -/
theorem count_window (a t : ℕ → ℕ) (b h : ℕ) (order : StrictMono t)
    (low : ∀ i < b, a (t i) < h)
    (high : ∀ i < b, ∀ m, t i < m → m < t (i+1) → h < a m) :
    ((Ico (t 0) (t b)).filter (fun m => h < a m)).card =
      ∑ i ∈ range b, (t (i+1) - t i - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ := order.monotone (Nat.zero_le b)
    have h₂ := order (Nat.lt_succ_self b)
    rw [← Ico_union_Ico_eq_Ico h₁ h₂.le, filter_union, card_union_of_disjoint,
      ih (fun i hi => low i (by omega)) (fun i hi => high i (by omega)), sum_range_succ]
    · have H : ((Ico (t b) (t (b+1))).filter fun m => h < a m) =
          Ico (t b + 1) (t (b+1)) := by
        ext m
        simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨⟨hm, hm'⟩, ha⟩
          have hne : m ≠ t b := fun he => by
            subst m
            have := low b (by omega)
            omega
          exact ⟨by omega, hm'⟩
        · rintro ⟨hm, hm'⟩
          exact ⟨⟨by omega, hm'⟩, high b (by omega) m (by omega) hm'⟩
      rw [H, Nat.card_Ico]
      omega
    · exact (Ico_disjoint_Ico_consecutive ..).mono (filter_subset ..) (filter_subset ..)

/-- Sequence-level form of the bridge. The assumptions on a are positivity,
injectivity, and the two elementary consequences of the greedy selection rule.
The other hypotheses describe a finite window, its low terms and its missing
positive endpoint h. No gcd arrays, run counts or packing estimates are assumed. -/
theorem greedy_window_upper (a t : ℕ → ℕ) (b h W : ℕ)
    (positive : ∀ n, 1 ≤ n → 0 < a n)
    (unique : Set.InjOn a (Set.Ici 1))
    (rejected : ∀ n, 2 ≤ n → ∀ s, 0 < s → s < a (n+1) →
      (∀ j, 1 ≤ j → j ≤ n → a j ≠ s) → Nat.gcd (a n) s = Nat.gcd (a (n-1)) (a n))
    (changed : ∀ n, 2 ≤ n →
      Nat.gcd (a n) (a (n+1)) ≠ Nat.gcd (a (n-1)) (a n))
    (order : StrictMono t) (start : 2 ≤ t 0)
    (low : ∀ i < b, a (t i) < h ∧ h - a (t i) ≤ W)
    (high : ∀ i < b, ∀ m, t i < m → m < t (i+1) → h < a m)
    (hp : 0 < h) (pending : ∀ j, 1 ≤ j → j < t b → a j ≠ h) :
    ((Ico (t 0) (t b)).filter fun m => h < a m).card ≤ 3*b + W/4 := by
  let run := fun i => t (i+1) - t i - 1
  let v := fun i j => a (t i+j)
  let g := fun i j => Nat.gcd (a (t i+j-1)) (a (t i+j))
  have base (i : ℕ) : 2 ≤ t i := start.trans (order.monotone (Nat.zero_le _))
  have endTime {i j : ℕ} (hj : j < run i) : t i + j + 1 < t (i+1) := by
    dsimp [run] at hj
    omega
  have bounded := block_upper_bound b h W (fun i => a (t i)) run v g
    (by
      intro i _ j _ he
      exact order.injective (unique (by exact le_trans (by decide : 1 ≤ 2) (base i))
        (by exact le_trans (by decide : 1 ≤ 2) (base j)) he))
    low (fun i _ => by simp [v])
    (by
      intro i _ j _
      simp [g, v, ← Nat.add_assoc])
    (by
      intro i hi j hj
      have hnext := endTime hj
      have hlast := order.monotone (show i+1 ≤ b by omega)
      have hn := base i
      exact rejected (t i+j) (by omega) h hp
        (high i hi _ (by omega) hnext) (fun k hk hk' => pending k hk (by omega)))
    (by
      intro i hi hr j hij hj
      have hn := base i
      have hn' := base j
      have hnext := endTime hr
      have hv := high i hi (t i + 1) (by omega) (by simpa using hnext)
      simpa [v, g] using rejected (t i) hn (a (t j)) (positive _ (by omega))
        ((low j hj).1.trans hv) (fun m hm hm' he => by
          have hmj : m = t j := unique hm (by exact le_trans (by decide : 1 ≤ 2) hn') he
          have := order hij
          omega))
    (by
      intro i _ j _
      have hn := base i
      simpa [g, ← Nat.add_assoc] using changed (t i+j) (by omega))
    (by
      intro i _ j _
      have hn := base i
      exact Nat.gcd_pos_of_pos_right _ (positive _ (by omega)))
  rw [count_window a t b h order (fun i hi => (low i hi).1) high]
  dsimp [run] at bounded
  omega

#print axioms block_upper_bound
#print axioms greedy_window_upper

/-- Canonical cuts: enumerate the low ranks in increasing order, then extend
the enumeration by the stop rank and successive integers. -/
private theorem exists_cuts (A : Finset ℕ) (l u : ℕ) (hl : l ∈ A)
    (inside : ∀ j ∈ A, l ≤ j ∧ j < u) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ t 0 = l ∧ t A.card = u ∧
      (∀ i < A.card, t i ∈ A) ∧
      (∀ i < A.card, ∀ m, t i < m → m < t (i+1) → m ∉ A) := by
  let f : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl
  let t := fun i => if hi : i < A.card then f ⟨i,hi⟩ else u + (i-A.card)
  have hmem (i : Fin A.card) : f i ∈ A := A.orderEmbOfFin_mem rfl i
  have repr {m : ℕ} (hm : m ∈ A) : ∃ i : Fin A.card, t i.val = m := by
    obtain ⟨i, he⟩ : ∃ i : Fin A.card, f i = m :=
      (A.range_orderEmbOfFin rfl).ge hm
    exact ⟨i, by simpa [t, i.isLt] using he⟩
  have hmono : StrictMono t := by
    intro i j hij
    by_cases hj : j < A.card
    · have hi : i < A.card := by omega
      simpa [t, hi, hj] using f.strictMono (show (⟨i,hi⟩ : Fin A.card) < ⟨j,hj⟩ from hij)
    · by_cases hi : i < A.card
      · have hb := (inside _ (hmem ⟨i,hi⟩)).2
        simp [t, hi, hj]
        omega
      · simp [t, hi, hj]
        omega
  have cardpos := card_pos.mpr ⟨l,hl⟩
  have hm (i : ℕ) (hi : i < A.card) : t i ∈ A := by
    simpa [t, hi] using hmem ⟨i,hi⟩
  refine ⟨t, hmono, ?_, by simp [t], hm, ?_⟩
  · obtain ⟨i, hi⟩ := repr hl
    have := hmono.monotone (Nat.zero_le i.val)
    have := (inside _ (hm 0 cardpos)).1
    omega
  · intro i _ m h₁ h₂ ha
    obtain ⟨j, hj⟩ := repr ha
    rw [← hj] at h₁ h₂
    have := hmono.lt_iff_lt.mp h₁
    have := hmono.lt_iff_lt.mp h₂
    omega

/-- Equation (8) on an actual finite time interval starting at a low rank.
Here b is computed by filtering the interval itself. -/
theorem interval_upper (a : ℕ → ℕ) (l u h W : ℕ)
    (positive : ∀ n, 1 ≤ n → 0 < a n)
    (unique : Set.InjOn a (Set.Ici 1))
    (rejected : ∀ n, 2 ≤ n → ∀ s, 0 < s → s < a (n+1) →
      (∀ j, 1 ≤ j → j ≤ n → a j ≠ s) → Nat.gcd (a n) s = Nat.gcd (a (n-1)) (a n))
    (changed : ∀ n, 2 ≤ n →
      Nat.gcd (a n) (a (n+1)) ≠ Nat.gcd (a (n-1)) (a n))
    (hl : 2 ≤ l) (hlu : l < u) (first : a l < h)
    (width : ∀ j ∈ Ico l u, a j < h → h - a j ≤ W)
    (hp : 0 < h) (pending : ∀ j, 1 ≤ j → j < u → a j ≠ h) :
    ((Ico l u).filter fun m => h < a m).card ≤
      3 * ((Ico l u).filter fun m => a m < h).card + W/4 := by
  let A := (Ico l u).filter fun m => a m < h
  have hlA : l ∈ A := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hlu⟩,first⟩
  obtain ⟨t,order,ts,te,tmem,gap⟩ := exists_cuts A l u hlA
    (fun _ hj => mem_Ico.mp (mem_filter.mp hj).1)
  have low (i : ℕ) (hi : i < A.card) : a (t i) < h ∧ h-a (t i) ≤ W := by
    obtain ⟨hm,hv⟩ := mem_filter.mp (tmem i hi)
    exact ⟨hv, width _ hm hv⟩
  have high (i : ℕ) (hi : i < A.card) (m : ℕ) (h₁ : t i < m)
      (h₂ : m < t (i+1)) : h < a m := by
    have lower := order.monotone (Nat.zero_le i)
    have upper := order.monotone (show i+1 ≤ A.card by omega)
    rw [ts] at lower
    rw [te] at upper
    have neq := pending m (by omega) (by omega)
    by_contra! hle
    exact gap i hi m h₁ h₂ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩)
  have hh := greedy_window_upper a t A.card h W positive unique rejected changed order
    (by omega) low high hp (by simpa [te] using pending)
  simpa [ts,te,A] using hh

#print axioms interval_upper

end Quet.Delay
