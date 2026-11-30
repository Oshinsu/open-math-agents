import CribleQuet
import DeuxLignes
import DistributionQuet

namespace Quet
open OMA.S_oeis_a127202 Filter Asymptotics Finset

private theorem eighth_power_bound {p q T B : ℕ} (qsmall : q ≤ p.sqrt)
    (block : q*T^2 ≤ 4*p) (square : B^2 ≤ T) : (q*T*B)^8 ≤ 4096*p^7 := by
  have f : (q*T*B)^4 ≤ q*(4*p)^3 := by
    calc (q*T*B)^4 = (q*T)^4*(B^2)^2 := by ring
         _ ≤ (q*T)^4*T^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left square 2)
         _ = q*(q*T^2)^3 := by ring
         _ ≤ q*(4*p)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left block 3)
  calc (q*T*B)^8 = ((q*T*B)^4)^2 := by ring
       _ ≤ (q*(4*p)^3)^2 := Nat.pow_le_pow_left f 2
       _ = 4096*p^6*q^2 := by ring
       _ ≤ 4096*p^6*p := Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp qsmall)
       _ = 4096*p^7 := by ring

private theorem fractional_bound {p q T B : ℕ} (e : (q*T*B)^8 ≤ 4096*p^7) :
    (q:ℝ)*T*B ≤ 4*(p:ℝ)^(7/8:ℝ) := by
  have hp : (0 : ℝ) ≤ p := by positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  calc ((q:ℝ)*T*B)^8 ≤ 4096*(p:ℝ)^7 := by exact_mod_cast e
       _ ≤ (4*(p:ℝ)^(7/8:ℝ))^8 := by
         rw [mul_pow, ← Real.rpow_mul_natCast hp _ 8]
         norm_num
         nlinarith [pow_nonneg hp 7]

/-- Choosing an integer scale and its square root converts the finite
sieve into a uniform second-order bound for the actual sequence. -/
theorem ordinary_excursions_of_density
    (density : ∀ᶠ t : ℕ in atTop, 2*t < t.sqrt * ((Ioc t (2*t)).filter Nat.Prime).card)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ extraAt p, (z:ℝ) ≤ p + ε * scale (p:ℝ) := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp density
  have logevent : ∀ᶠ p : ℕ in atTop,
      ‖Real.log (p:ℝ)‖ ≤ (ε/32) * ‖(p:ℝ)^(1/8:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound
        (show 0 < ε/32 by positivity))
  filter_upwards [logevent, eventually_ge_atTop ((max D 4)^4)] with p lognat large
  intro hp z hz
  obtain ⟨q,hq,hqd,qsmall⟩ := extra_factor hp hz
  let U := (p/q).sqrt
  let T := U+1
  let B := T.sqrt
  have qpos := hq.pos
  have qle := qsmall.trans (Nat.sqrt_le_self p)
  have uPos : 0 < U := Nat.sqrt_pos.mpr (Nat.div_pos qle qpos)
  have sdiv : p.sqrt ≤ p/q := (Nat.le_div_iff_mul_le qpos).mpr
    ((Nat.mul_le_mul_left p.sqrt qsmall).trans (Nat.sqrt_le p))
  have nsmall : (max D 4)^2 ≤ p.sqrt := Nat.le_sqrt'.mpr
    (by simpa only [← pow_mul] using large)
  have boundT : max D 4 ≤ T := by
    have := Nat.le_sqrt'.mpr (nsmall.trans sdiv)
    dsimp [T,U]; omega
  have t4 : 4 ≤ T := (Nat.le_max_right ..).trans boundT
  have cover' : p ≤ q*T^2 := by
    have lo := Nat.lt_mul_div_succ p qpos
    have hi : p/q + 1 ≤ T^2 := by
      simpa only [T,U,pow_two] using Nat.succ_le_of_lt (Nat.lt_succ_sqrt (p/q))
    exact lo.le.trans (Nat.mul_le_mul_left _ hi)
  have cover : p ≤ 2*q*T*T := by
    calc p ≤ q*T^2 := cover'
         _ ≤ 2*q*T*T := by rw [pow_two]; nlinarith
  have b2 : 2 ≤ B := Nat.le_sqrt'.mpr (by simpa using t4)
  have square : B^2 ≤ T := Nat.le_sqrt'.mp le_rfl
  have width : 2*B ≤ T := (by
    calc 2*B ≤ B*B := Nat.mul_le_mul_right _ b2
         _ ≤ T := by simpa only [pow_two] using square)
  have raw := ordinary_sieve_bound hp hz hq.one_lt hqd (by omega) cover width
    (hD T ((Nat.le_max_left ..).trans boundT))
  have t2u : T ≤ 2*U := by dsimp [T]; omega
  have block : q*T^2 ≤ 4*p := by
    calc q*T^2 ≤ q*(2*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t2u 2)
         _ = 4*(q*U^2) := by ring
         _ ≤ 4*(q*(p/q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp le_rfl))
         _ ≤ 4*p := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have power := fractional_bound (eighth_power_bound qsmall block square)
  have pgt : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have logpos := Real.log_pos pgt
  rw [Real.norm_eq_abs, abs_of_pos logpos, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at lognat
  have main : (8:ℝ)*q*T*B ≤ ε * scale p := by
    rw [scale, ← mul_div_assoc]
    apply (le_div_iff₀ logpos).mpr
    calc (8:ℝ)*q*T*B * Real.log p ≤
          (32*(p:ℝ)^(7/8:ℝ)) * (ε/32*(p:ℝ)^(1/8:ℝ)) :=
            mul_le_mul (by linarith) lognat logpos.le (by positivity)
         _ = ε*((p:ℝ)^(7/8:ℝ)*(p:ℝ)^(1/8:ℝ)) := by ring
         _ = ε*p := by
           rw [← Real.rpow_add (by positivity), show (7/8:ℝ)+1/8=1 by norm_num, Real.rpow_one]
  have realRaw : (z:ℝ) ≤ p + 8*(q:ℝ)*T*B := by exact_mod_cast raw
  linarith

/-- The uniform upper estimate for ordinary terms is unconditional and
applies to all elements of the concrete excursion finset. -/
theorem ordinary_excursions (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ extraAt p, (z:ℝ) ≤ p + ε * scale (p:ℝ) :=
  ordinary_excursions_of_density dyadic_sieve_density ε hε

#print axioms ordinary_excursions
end Quet
