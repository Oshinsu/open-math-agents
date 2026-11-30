import SuiteQuet

namespace Quet
open OMA.S_oeis_a127202 Filter Asymptotics
open scoped Topology Asymptotics

noncomputable def scale (x : ℝ) := x / Real.log x
noncomputable def curve (x : ℝ) := x - scale x / 2
def multiplier (n : ℕ) : ℝ :=
  if a n % 2 = 0 ∧ Nat.Prime (a n / 2) then 2 else 1
noncomputable def folded (n : ℕ) : ℝ := (a n : ℝ) / multiplier n
def front (n : ℕ) : ℕ :=
  (((Finset.range (n+1)).image a).filter Nat.Prime).sup id
noncomputable def primeCoordinate (n : ℕ) : ℝ := (front n : ℝ)
noncomputable def index (n : ℕ) : ℝ := n

/-- Exact target on the official sequence. Both branches are required,
uniformly at second order, as n tends to infinity. -/
def TwoLines : Prop :=
  (fun n : ℕ => (a n : ℝ) - multiplier n * curve (index n)) =o[atTop]
    (fun n => scale (index n))

theorem front_tends : Tendsto primeCoordinate atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes b
  obtain ⟨i,hi⟩ := a_surjective p
  refine ⟨i, fun n hn => hp.trans ?_⟩
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),hi⟩,hprime⟩

private theorem scale_small {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    (fun n => scale (p n)) =o[atTop] p := by
  apply isLittleO_of_tendsto' (by filter_upwards [hp.eventually_ne_atTop 0] with n hn; simp [hn])
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hp)
  refine hi.congr' ?_
  filter_upwards [hp.eventually_ne_atTop 0] with n hn
  simp [Function.comp_def,scale,div_eq_mul_inv,hn,mul_comm]

/-- Invert the second-order prime rank expansion, including the change
of logarithmic scale. This is an implication, not the rank estimate itself. -/
theorem invert_rank {p t : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hr : (fun n => t n - p n - scale (p n) / 2) =o[atTop] (fun n => scale (p n))) :
    (fun n => p n - curve (t n)) =o[atTop] (fun n => scale (t n)) := by
  have hs := scale_small hp
  have ht : t ~[atTop] p :=
    ((hr.trans hs).add (hs.const_mul_left (1/2))).congr_left (by intro n; simp; ring)
  have hτ : (fun n => scale (t n)) ~[atTop] (fun n => scale (p n)) :=
    ht.div (ht.log hp)
  have hcombined := (hτ.isLittleO.const_mul_left (1/2)).sub hr
  exact (hcombined.trans_isBigO hτ.isBigO_symm).congr_left (by intro n; simp [curve]; ring)

/-- Inputs are the two remaining uniform estimates on a concrete prime
frontier, not user-selectable subsequences or adjustable branches. -/
theorem twoLines_of_frontier_estimates
    (rankEstimate : (fun n => index n - primeCoordinate n - scale (primeCoordinate n) / 2)
      =o[atTop] (fun n => scale (primeCoordinate n)))
    (valueEstimate : (fun n => folded n - primeCoordinate n)
      =o[atTop] (fun n => scale (primeCoordinate n))) : TwoLines := by
  have hi := invert_rank front_tends rankEstimate
  have hs := scale_small front_tends
  have ht : index ~[atTop] primeCoordinate :=
    ((rankEstimate.trans hs).add (hs.const_mul_left (1/2))).congr_left (by intro n; simp; ring)
  have hτ : (fun n => scale (index n)) ~[atTop] (fun n => scale (primeCoordinate n)) :=
    ht.div (ht.log front_tends)
  have h := (valueEstimate.trans_isBigO hτ.isBigO_symm).add hi
  rw [TwoLines, isLittleO_iff]
  intro c hc
  filter_upwards [(isLittleO_iff.mp h) (show 0 < c/2 by positivity)] with n hn
  simp only [Real.norm_eq_abs, sub_add_sub_cancel] at hn
  by_cases hd : a n % 2 = 0 ∧ Nat.Prime (a n / 2)
  · simp only [folded,multiplier,if_pos hd] at hn
    have he : (a n : ℝ) - 2 * curve (index n) = 2 * ((a n : ℝ)/2 - curve (index n)) := by ring
    simp only [multiplier,if_pos hd,Real.norm_eq_abs,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · simp only [folded,multiplier,if_neg hd,div_one] at hn
    simp only [multiplier,if_neg hd,one_mul,Real.norm_eq_abs]
    nlinarith [abs_nonneg (scale (index n))]

/-- Uniform elimination of the three counting inequalities after errors
have been bounded explicitly. The arithmetical inequalities are inputs. -/
theorem delay_bigO_of_counts {D K N L : ℕ → ℝ} {c₁ c₂ c₃ : ℝ}
    (hpos : ∀ᶠ x in atTop, 0 ≤ D x ∧ 0 ≤ L x)
    (hholes : ∀ᶠ x in atTop, K x ≤ D x / 6 + c₁ * L x)
    (hlo : ∀ᶠ x in atTop, D x - K x - D x / 24 - c₂ * L x ≤ N x)
    (hhi : ∀ᶠ x in atTop, N x ≤ 3 * K x + D x / 4 + c₃ * L x) :
    D =O[atTop] L := by
  rw [isBigO_iff]
  refine ⟨24 * (4*c₁+c₂+c₃), ?_⟩
  filter_upwards [hpos,hholes,hlo,hhi] with x h hk hl hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg h.2]
  linarith

#print axioms front_tends
#print axioms invert_rank
#print axioms twoLines_of_frontier_estimates
#print axioms delay_bigO_of_counts

end Quet
