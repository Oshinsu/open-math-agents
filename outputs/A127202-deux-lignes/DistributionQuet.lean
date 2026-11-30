import PublishedPNT

open Filter Asymptotics
open scoped Topology

namespace Quet

/-- Quantitative prime counts for arbitrary moving natural endpoints. The
hypotheses constrain the size of the interval in logarithmic coordinates. -/
theorem moving_prime_count (lo hi : ℕ → ℕ)
    (hhi : Tendsto (fun n => (hi n : ℝ)) atTop atTop)
    (hl : ∀ᶠ n in atTop, 0 < lo n ∧ lo n ≤ hi n)
    (hsize : ∀ᶠ n in atTop, let u := Real.log (hi n : ℝ)
      let d := u - Real.log (lo n : ℝ)
      u⁻¹ ^ 2 ≤ d ∧ d ≤ 1) :
    Tendsto (fun n => ((hi n).primeCounting - (lo n).primeCounting : ℝ) /
      (((hi n : ℝ) - lo n) / Real.log (hi n : ℝ))) atTop (𝓝 1) := by
  let u := fun n => Real.log (hi n : ℝ)
  let d := fun n => u n - Real.log (lo n : ℝ)
  have main := Erdos768.primes_in_log_interval_proof u d
    (Real.tendsto_log_atTop.comp hhi) hsize
  refine main.congr' ?_
  filter_upwards [hl] with n hh
  have ha : 0 < (lo n : ℝ) := by exact_mod_cast hh.1
  have hab : (lo n : ℝ) ≤ hi n := by exact_mod_cast hh.2
  have hb := ha.trans_le hab
  have hd : 0 ≤ d n := sub_nonneg.mpr (Real.log_le_log ha hab)
  rw [Erdos768.count_eq_primeCounting_diff _ _ hd]
  have e₁ : Real.exp (u n) = hi n := Real.exp_log hb
  have e₂ : Real.exp (u n - d n) = lo n := by
    dsimp [d]; rw [sub_sub_cancel,Real.exp_log ha]
  rw [e₁,e₂,Nat.floor_natCast,Nat.floor_natCast]
  have e₃ : Real.exp (-(d n)) = (lo n : ℝ) / hi n := by
    rw [show -(d n) = Real.log (lo n : ℝ) - u n by dsimp [d]; ring,
      Real.exp_sub, e₁,Real.exp_log ha]
  rw [e₃]
  congr 2
  field_simp

def dyadicPrimes (t : ℕ) := (Finset.Ioc t (2*t)).filter Nat.Prime

theorem dyadicPrimeCount (t : ℕ) :
    (dyadicPrimes t).card + t.primeCounting = (2*t).primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : x.Prime
    · simp [dyadicPrimes,Nat.mem_primesLE,hx]; omega
    · simp [dyadicPrimes,Nat.mem_primesLE,hx]
  · rw [Finset.disjoint_left]; intro x hx hy
    have hx' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    have hy' := Nat.mem_primesLE.mp hy
    omega

theorem dyadic_ratio :
    Tendsto (fun t : ℕ => ((dyadicPrimes t).card : ℝ) /
      ((t : ℝ)/Real.log (2*(t : ℝ)))) atTop (𝓝 1) := by
  have hhi : Tendsto (fun n : ℕ => ((2*n : ℕ) : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have ht : Tendsto (fun n : ℕ => (Real.log ((2*n:ℕ):ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hhi)).pow 2)
  have := moving_prime_count id (fun n => 2*n) hhi
    (by filter_upwards [eventually_ge_atTop 1] with n hn; simp; omega)
    (by
      filter_upwards [eventually_ge_atTop 1,
        ht.eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ)<2))] with n hn hh
      dsimp at hh ⊢
      push_cast at *
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega)),
        add_sub_cancel_right]
      constructor
      · simpa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
          (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℝ) ≠ 0)] using hh.le
      · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have card : ((dyadicPrimes n).card : ℝ) + n.primeCounting = (2*n).primeCounting := by
    exact_mod_cast dyadicPrimeCount n
  dsimp; push_cast
  rw [show (2:ℝ)*n-n=n by ring]
  congr 1; linarith

theorem dyadic_sieve_density : ∀ᶠ t : ℕ in atTop,
    2*t < t.sqrt * (dyadicPrimes t).card := by
  have hhi : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp_tendsto hhi
  filter_upwards [eventually_ge_atTop 4, dyadic_ratio.eventually_const_lt (by norm_num : (1/2:ℝ)<1),
    isLittleO_iff.mp small (by norm_num : (0:ℝ)<1/32)] with t ht hc hs
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have poslog : 0 < Real.log (2*(t:ℝ)) := Real.log_pos (by linarith)
  change |Real.log (2*(t:ℝ))| ≤ (1/32)*|(2*(t:ℝ)) ^ (1/2:ℝ)| at hs
  rw [← Real.sqrt_eq_rpow,abs_of_pos poslog,abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have hroot : (t:ℝ) < ((t.sqrt:ℝ)+1)*((t.sqrt:ℝ)+1) := by exact_mod_cast Nat.lt_succ_sqrt t
  have h2 : (2:ℝ) ≤ t.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr ht : 2 ≤ t.sqrt)
  have hr : Real.sqrt (2*(t:ℝ)) ≤ 2*((t.sqrt:ℝ)+1) := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [sq_nonneg ((t.sqrt:ℝ)+1)]
  have hbound : 4*Real.log (2*(t:ℝ)) ≤ t.sqrt := by linarith
  have hcard := (lt_div_iff₀ (div_pos (by linarith) poslog)).mp hc
  have hleft : (t:ℝ)/2 < ((dyadicPrimes t).card : ℝ)*Real.log (2*(t:ℝ)) := by
    calc (t:ℝ)/2 = (1/2)*((t:ℝ)/Real.log (2*(t:ℝ)))*Real.log (2*(t:ℝ)) := by
           rw [mul_assoc,div_mul_cancel₀ _ poslog.ne']; ring
         _ < _ := mul_lt_mul_of_pos_right hcard poslog
  exact_mod_cast (show 2*(t:ℝ) < t.sqrt*((dyadicPrimes t).card:ℝ) by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (Nat.cast_nonneg (dyadicPrimes t).card)])

#print axioms moving_prime_count
#print axioms dyadic_sieve_density
end Quet
