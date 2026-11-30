import SuiteQuet

namespace Quet
open OMA.S_oeis_a127202

private abbrev edge (j : ℕ) := Nat.gcd (a j) (a (j-1))

private theorem rule_at {j : ℕ} (hj : 3 ≤ j) :
    edge j ≠ edge (j-1) ∧
    ∀ x, 0 < x → (∀ i, 0 < i → i < j → a i ≠ x) →
      Nat.gcd x (a (j-1)) ≠ edge (j-1) → a j ≤ x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
  exact ⟨(greedy n).1.2.2, fun x hx fresh diff =>
    (greedy n).2 ⟨hx, fun i hi hi' => fresh i hi (by omega), diff⟩⟩

private theorem positive {j : ℕ} (h : 0 < j) : 0 < a j := OMA.supporting_positivity.1 _ h

private theorem first_two (j : ℕ) (h : j ≤ 2) : a j = j := by
  interval_cases j <;> rfl

/-- No earlier positive term is a multiple of p. -/
def BeforeMultiple (p t : ℕ) := ∀ i, 0 < i → i < t → ¬ p ∣ a i

private theorem unused_prime {p t j : ℕ} (before : BeforeMultiple p t) (hj : j ≤ t) :
    ∀ i, 0 < i → i < j → a i ≠ p :=
  fun i hi hi' eq => before i hi (by omega) (eq ▸ dvd_rfl)

private theorem large_forces_one {p t j : ℕ} (hp : p.Prime) (before : BeforeMultiple p t)
    (hj : 3 ≤ j) (ht : j ≤ t) (large : p < a j) : edge (j-1) = 1 := by
  have cop : Nat.gcd p (a (j-1)) = 1 :=
    hp.coprime_iff_not_dvd.mpr (before _ (by omega) (by omega))
  by_contra ne
  have := (rule_at hj).2 p hp.pos (unused_prime before ht) (by rw [cop]; exact Ne.symm ne)
  omega

private theorem escape {p t j : ℕ} (hp : p.Prime) (hbig : 2 < p)
    (before : BeforeMultiple p t) (ht : j ≤ t) (large : p < a j) :
    3 ≤ j ∧ edge (j-1) = 1 ∧ 2 ≤ a (j-1) ∧ a (j-1) < p := by
  have hj : 3 ≤ j := by
    by_contra! h
    rw [first_two j (by omega)] at large
    omega
  have one := large_forces_one hp before hj ht large
  have ap := positive (j := j-1) (by omega)
  have an : a (j-1) ≠ 1 := by
    intro eq
    have same : a (j-1) = a 1 := eq
    have := a_injective same
    omega
  refine ⟨hj, one, by omega, ?_⟩
  have ne : a (j-1) ≠ p := unused_prime before ht _ (by omega) (by omega)
  by_contra! notLt
  have hlarge : p < a (j-1) := by omega
  have hj' : 3 ≤ j-1 := by
    by_contra! h
    rw [first_two _ (by omega)] at hlarge
    omega
  have oldOne := large_forces_one hp before hj' (by omega) hlarge
  exact (rule_at hj').1 (one.trans oldOne.symm)

private theorem saturation {j k r : ℕ} (hj : 3 ≤ j) (hk : j ≤ k)
    (one : edge (j-1) = 1) (hr : 1 < r) (hrY : r ∣ a (j-1))
    (hlt : a k < a j) : ¬ r ∣ a k := by
  intro hrK
  have diff : Nat.gcd (a k) (a (j-1)) ≠ edge (j-1) := by
    rw [one]
    intro eq
    have hd := Nat.dvd_gcd hrK hrY
    rw [eq, Nat.dvd_one] at hd
    omega
  have le := (rule_at hj).2 (a k) (positive (by omega))
    (fun i _ hi eq => (by have := a_injective eq; omega)) diff
  omega

private def primeCode (r : ℕ) := if r = 2 then 0 else r / 2

private theorem primeCode_inj {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (eq : primeCode r = primeCode s) : r = s := by
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  by_cases er : r = 2
  · by_contra ne
    have es : s ≠ 2 := by omega
    simp [primeCode, er, es] at eq
    omega
  by_cases es : s = 2
  · simp [primeCode, er, es] at eq
    omega
  obtain ⟨i, hi⟩ := hr.odd_of_ne_two er
  obtain ⟨j, hj⟩ := hs.odd_of_ne_two es
  simp only [primeCode, if_neg er, if_neg es] at eq
  omega

private theorem no_prime_injection {p : ℕ} (hp : p.Prime) (hbig : 11 ≤ p)
    (r : Fin (p/2) → ℕ) (pr : ∀ i, (r i).Prime) (small : ∀ i, r i < p)
    (hinj : Function.Injective r) : False := by
  obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
  have bound (i : Fin (p/2)) : primeCode (r i) < p/2 := by
    have h := small i
    by_cases er : r i = 2
    · simp only [primeCode, if_pos er]; omega
    obtain ⟨v, hv⟩ := (pr i).odd_of_ne_two er
    simp only [primeCode, if_neg er]
    omega
  let f (i : Fin (p/2)) : Fin (p/2) := ⟨primeCode (r i), bound i⟩
  have fi : Function.Injective f :=
    fun i j eq => hinj (primeCode_inj (pr i) (pr j) (congrArg Fin.val eq))
  obtain ⟨i, ei⟩ := Finite.surjective_of_injective fi (⟨4, by omega⟩ : Fin (p/2))
  have ev : primeCode (r i) = 4 := congrArg Fin.val ei
  have er : r i ≠ 2 := by intro e; simp [primeCode, e] at ev
  rw [primeCode, if_neg er] at ev
  have prime := pr i
  have : r i = 8 ∨ r i = 9 := by omega
  rcases this with h | h <;> rw [h] at prime <;> norm_num at prime

private theorem before_first_large {p t : ℕ} (hp : p.Prime) (hbig : 11 ≤ p)
    (before : BeforeMultiple p t) (ht : 0 < t) (hd : p ∣ a t) : a t = p := by
  classical
  have pos := positive ht
  have ge := Nat.le_of_dvd pos hd
  by_contra ne
  have large : p < a t := by omega
  obtain ⟨ht3, one, _, ylt⟩ := escape hp (by omega) before le_rfl large
  have diff := (rule_at ht3).1
  rw [one] at diff
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd diff
  have qy : q ∣ a (t-1) := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have qx : q ∣ a t := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have qlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (positive (by omega)) qy) ylt
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h
    have ek : k = 0 := by omega
    rw [ek, Nat.mul_zero] at hk
    omega
  have qk : q ∣ k := by
    rw [hk] at qx
    rcases hqp.dvd_mul.mp qx with qp | qk
    · rcases (Nat.dvd_prime hp).mp qp with eq | eq
      · have := hqp.two_le; omega
      · omega
    · exact qk
  have qle := Nat.le_of_dvd hkpos qk
  let w (i : Fin (p/2)) := q * (p-1-i.val)
  have wbig (i : Fin (p/2)) : p < w i := by
    have hh := i.isLt
    have q2 := hqp.two_le
    obtain ⟨v, hv⟩ := hp.odd_of_ne_two (by omega)
    dsimp [w]
    calc p < 2 * (p-1-i.val) := by omega
         _ ≤ q * (p-1-i.val) := Nat.mul_le_mul_right _ q2
  have wsmall (i : Fin (p/2)) : w i < a t := by
    calc w i < q*p := Nat.mul_lt_mul_of_pos_left (by omega) hqp.pos
         _ ≤ a t := by rw [hk, Nat.mul_comm q p]; exact Nat.mul_le_mul_left _ qle
  have exists_index (i : Fin (p/2)) : ∃ j, 0 < j ∧ j < t ∧ a j = w i := by
    by_contra! ha
    have wd : q ∣ w i := ⟨_, rfl⟩
    have diff' : Nat.gcd (w i) (a (t-1)) ≠ edge (t-1) := by
      rw [one]
      intro eq
      have dvd1 := Nat.dvd_gcd wd qy
      rw [eq, Nat.dvd_one] at dvd1
      have := hqp.two_le
      omega
    have le := (rule_at ht3).2 _ (by have := wbig i; omega) ha diff'
    exact (wsmall i).not_ge le
  choose idx ipos ilt ival using exists_index
  have info (i : Fin (p/2)) := escape hp (by omega) before (Nat.le_of_lt (ilt i))
    (show p < a (idx i) by rw [ival]; exact wbig i)
  let factor (i : Fin (p/2)) := (a (idx i-1)).minFac
  have facp (i : Fin (p/2)) : (factor i).Prime :=
    Nat.minFac_prime (by have := (info i).2.2.1; omega)
  have facd (i : Fin (p/2)) : factor i ∣ a (idx i-1) := Nat.minFac_dvd _
  have faclt (i : Fin (p/2)) : factor i < p :=
    lt_of_le_of_lt (Nat.le_of_dvd (by have := (info i).2.2.1; omega) (facd i)) (info i).2.2.2
  have distinct {i j : Fin (p/2)} (h : idx i < idx j) : factor i ≠ factor j := by
    have less : a (idx j-1) < a (idx i) :=
      lt_trans (info j).2.2.2 (by rw [ival]; exact wbig i)
    have ns := saturation (info i).1 (show idx i ≤ idx j-1 by omega) (info i).2.1
      (facp i).one_lt (facd i) less
    exact fun eq => ns (eq ▸ facd j)
  apply no_prime_injection hp hbig factor facp faclt
  intro i j eq
  have same : idx i = idx j := by
    rcases lt_trichotomy (idx i) (idx j) with h | h | h
    · exact (distinct h eq).elim
    · exact h
    · exact (distinct h eq.symm).elim
  have ew := (ival i).symm.trans ((congrArg a same).trans (ival j))
  have ea : p-1-i.val = p-1-j.val := Nat.eq_of_mul_eq_mul_left hqp.pos ew
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem small_table : ∀ p : Fin 11, p.val.Prime →
    ∃ v : Fin 9, 0 < v.val ∧ a v.val = p.val ∧
      ∀ j : Fin 9, 0 < j.val → j.val < v.val → ¬p.val ∣ a j.val := by decide

/-- If this term is the first positive-index multiple of p, it equals p. -/
theorem first_multiple_is_prime {p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (before : BeforeMultiple p t) (hd : p ∣ a t) : a t = p := by
  by_cases hbig : 11 ≤ p
  · exact before_first_large hp hbig before ht hd
  obtain ⟨v, vp, ev, earlier⟩ := small_table (⟨p, by omega⟩ : Fin 11) hp
  have le : t ≤ v.val := by
    by_contra! h
    exact before v.val vp h (ev ▸ dvd_rfl)
  have vl := v.isLt
  by_cases et : t = v.val
  · exact et ▸ ev
  exact (earlier (⟨t, by omega⟩ : Fin 9) ht (by change t < v.val; omega) hd).elim

theorem no_multiple_before_prime {p t : ℕ} (hp : p.Prime) (et : a t = p) :
    BeforeMultiple p t := by
  have ht : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    rw [this] at et
    change 0 = p at et
    have := hp.pos
    omega
  have ex : ∃ j, 0 < j ∧ p ∣ a j := ⟨t, ht, et ▸ dvd_rfl⟩
  have hm : BeforeMultiple p (Nat.find ex) := by
    intro j hj hj' hd
    exact (Nat.find_min ex hj') ⟨hj,hd⟩
  have same := first_multiple_is_prime hp (Nat.find_spec ex).1 hm (Nat.find_spec ex).2
  exact a_injective (same.trans et.symm) ▸ hm

/-- Every occurrence of a prime in the actual Quet sequence is immediately
followed by its double. -/
theorem prime_followed_by_double {p t : ℕ} (hp : p.Prime) (et : a t = p) :
    a (t+1) = 2*p := by
  have ht : 2 ≤ t := by
    by_contra! h
    have eq := first_two t (by omega)
    have := hp.two_le
    omega
  have first := no_multiple_before_prime hp et
  have one : edge t = 1 := by
    change Nat.gcd (a t) (a (t-1)) = 1
    rw [et]
    exact hp.coprime_iff_not_dvd.mpr (first _ (by omega) (by omega))
  have rule := rule_at (j := t+1) (by omega)
  have diff : Nat.gcd (a (t+1)) p ≠ 1 := by
    simpa only [edge, Nat.add_sub_cancel, et] using
      (show edge (t+1) ≠ 1 from (by simpa only [Nat.add_sub_cancel, one] using rule.1))
  have dvd : p ∣ a (t+1) := by
    by_contra h
    exact diff (Nat.gcd_comm _ _ ▸ hp.coprime_iff_not_dvd.mpr h)
  have fresh (i : ℕ) (hi : 0 < i) (h : i < t+1) : a i ≠ 2*p := by
    intro eq
    by_cases hit : i = t
    · rw [hit, et] at eq
      have := hp.pos
      omega
    · exact first i hi (by omega) (eq ▸ dvd_mul_left _ _)
  have eligible : Nat.gcd (2*p) (a (t+1-1)) ≠ edge (t+1-1) := by
    simp only [Nat.add_sub_cancel, one, et, Nat.gcd_mul_left_left]
    exact hp.ne_one
  have upper := rule.2 _ (by have := hp.pos; omega) fresh eligible
  have neq : a (t+1) ≠ p := fun eq =>
    (show t+1 ≠ t by omega) (a_injective (eq.trans et.symm))
  have post := positive (j := t+1) (by omega)
  obtain ⟨k,hk⟩ := dvd
  have k2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have lower : p * 2 ≤ p*k := Nat.mul_le_mul_left _ k2
  rw [Nat.mul_comm p 2, ← hk] at lower
  exact le_antisymm upper lower

theorem prime_index_order {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hi : a i = p) (hj : a j = q) : i < j := by
  by_contra! hji
  have hj3 : 3 ≤ j := by
    by_contra! h
    have eq := first_two j (by omega)
    have := hp.two_le
    omega
  have beforeP := no_multiple_before_prime hp hi
  have beforeQ := no_multiple_before_prime hq hj
  have copP : Nat.gcd p (a (j-1)) = 1 :=
    hp.coprime_iff_not_dvd.mpr (beforeP _ (by omega) (by omega))
  have copQ : edge j = 1 := by
    change Nat.gcd (a j) (a (j-1)) = 1
    rw [hj]
    exact hq.coprime_iff_not_dvd.mpr (beforeQ _ (by omega) (by omega))
  have diff := (rule_at hj3).1
  rw [copQ] at diff
  have upper := (rule_at hj3).2 p hp.pos (unused_prime beforeP hji) (by rw [copP]; exact diff)
  omega

/-- An index escaping above p before its appearance follows a small term,
and no later value below p has a prime factor in common with that predecessor. -/
theorem escape_below_prime {p t j : ℕ} (hp : p.Prime) (hb : 2 < p)
    (atPrime : a t = p) (prior : j < t) (overshoot : p < a j) :
    3 ≤ j ∧ 2 ≤ a (j-1) ∧ a (j-1) < p ∧
    ∀ k r, j ≤ k → a k < p → 1 < r → r ∣ a (j-1) → ¬r ∣ a k := by
  obtain ⟨hj, one, low, top⟩ :=
    escape hp hb (no_multiple_before_prime hp atPrime) prior.le overshoot
  exact ⟨hj, low, top, fun k r hk hl hr hd =>
    saturation hj hk one hr hd (lt_trans hl overshoot)⟩

#print axioms prime_index_order
theorem saturation_below_chosen {p t j k r : ℕ} (hp : p.Prime) (hb : 2 < p)
    (atPrime : a t = p) (prior : j < t) (overshoot : p < a j) (hk : j ≤ k)
    (hlt : a k < a j) (hr : 1 < r) (hd : r ∣ a (j-1)) : ¬r ∣ a k := by
  obtain ⟨hj, one, _, _⟩ :=
    escape hp hb (no_multiple_before_prime hp atPrime) prior.le overshoot
  exact saturation hj hk one hr hd hlt

theorem shared_factor_at_escape {p t j : ℕ} (hp : p.Prime) (hb : 2 < p)
    (atPrime : a t = p) (prior : j < t) (overshoot : p < a j) :
    ∃ r, r.Prime ∧ r ∣ a (j-1) ∧ r ∣ a j := by
  obtain ⟨hj, one, _, _⟩ :=
    escape hp hb (no_multiple_before_prime hp atPrime) prior.le overshoot
  have diff := (rule_at hj).1
  rw [one] at diff
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd diff
  exact ⟨r,hr,dvd_trans hd (Nat.gcd_dvd_right ..),dvd_trans hd (Nat.gcd_dvd_left ..)⟩

#print axioms first_multiple_is_prime
#print axioms no_multiple_before_prime
#print axioms prime_followed_by_double

end Quet
