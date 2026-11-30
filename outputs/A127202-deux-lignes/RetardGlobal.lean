import IntervalleQuet
import PontBlocs
import DeuxLignes

namespace Quet
open Finset Filter Asymptotics
open scoped Topology Asymptotics

def PrimeWindows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∃ Q : ℕ,
    Q.Prime ∧ 2 < Q ∧ Q < P ∧
    ((P-Q : ℕ) : ℝ) ≤ C * ((P : ℝ) / (Real.log (P : ℝ))^2) ∧
    2 * P.sqrt + 10 < (P/2).primeCounting - (Q/2).primeCounting ∧
    3 * (((P/2).primeCounting - (Q/2).primeCounting) + 2 * P.sqrt + 7) < P-Q

noncomputable def delayMax (X : ℕ) : ℕ := X.primesLE.sup fun p => p - mexAt p
noncomputable def holeMax (X : ℕ) : ℕ := X.primesLE.sup fun p => (holesAt p).card

theorem prime_delay_le_max {p : ℕ} (hp : p.Prime) : p - mexAt p ≤ delayMax p :=
  Finset.le_sup (f := fun p => p-mexAt p) (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)

private theorem pi_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  have hh := card_le_card (filter_subset Nat.Prime (Icc 1 n))
  simpa using hh

private theorem holes_le_self (p : ℕ) : (holesAt p).card ≤ p := by
  have hh := card_le_card (sdiff_subset (s := Ioc 0 p) (t := seenThrough (rank p)))
  simpa [holesAt] using hh

/-- Purely finite rule for all primes below X, with a common window width J.
The finite initial segment up to J is unrestricted. -/
def WindowsUpTo (X J : ℕ) : Prop :=
  ∀ P ≤ X, P.Prime → J < P → ∃ Q : ℕ, Q.Prime ∧ 2 < Q ∧ Q < P ∧ P-Q ≤ J ∧
    2 * P.sqrt + 10 < (P/2).primeCounting - (Q/2).primeCounting ∧
    3 * (((P/2).primeCounting - (Q/2).primeCounting) + 2 * P.sqrt + 7) < P-Q

theorem finite_global_delay {X J : ℕ} (hx : 2 ≤ X) (win : WindowsUpTo X J) :
    delayMax X ≤ 4918*J + 1000*X.sqrt + 259588239085 := by
  have nonempty : X.primesLE.Nonempty := ⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩
  obtain ⟨P,hP,recP⟩ := exists_mem_eq_sup X.primesLE nonempty fun p => (holesAt p).card
  obtain ⟨hPX,PP⟩ := Nat.mem_primesLE.mp hP
  change holeMax X = (holesAt P).card at recP
  have maxH {p : ℕ} (pp : p.Prime) (hh : p ≤ X) : (holesAt p).card ≤ holeMax X :=
    Finset.le_sup (f := fun p => (holesAt p).card) (Nat.mem_primesLE.mpr ⟨hh,pp⟩)
  have maxD {p : ℕ} (pp : p.Prime) (hh : p ≤ X) : p-mexAt p ≤ delayMax X :=
    Finset.le_sup (f := fun p => p-mexAt p) (Nat.mem_primesLE.mpr ⟨hh,pp⟩)
  have holes : holeMax X ≤ delayMax X / 6 + (J+2) := by
    rw [recP]
    by_cases early : P ≤ J
    · have := holes_le_self P
      omega
    · obtain ⟨Q,PQ,twoQ,QP,gap,primegap,wide⟩ := win P hPX PP (by omega)
      have hmaximum := maxH PQ (by omega)
      have ps := pi_le_self P.sqrt
      have least (x : ℕ) (hx : x ∈ holesAt P) : mexAt P ≤ x := by
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
        exact mexAt_le_missing (mem_Ioc.mp hi).1 (fun h => hn (seenThrough_mono (Nat.sub_le _ _) h))
      have hh := actual_record_card_bound (X := P) PQ PP twoQ QP le_rfl
        (by omega) (by omega) (by omega) least
      have := maxD PP hPX
      omega
  obtain ⟨p,hpM,recD⟩ := exists_mem_eq_sup X.primesLE nonempty fun p => p-mexAt p
  obtain ⟨hpX,pp⟩ := Nat.mem_primesLE.mp hpM
  change delayMax X = p-mexAt p at recD
  by_cases small : delayMax X ≤ J+3
  · omega
  have hpbig : max 2 (mexAt p) < p := by omega
  have ef : ∃ q : ℕ, q.Prime ∧ max 2 (mexAt p) < q := ⟨p,pp,hpbig⟩
  let q := Nat.find ef
  have hq := Nat.find_spec ef
  change q.Prime ∧ max 2 (mexAt p) < q at hq
  have qp : q ≤ p := Nat.find_min' ef ⟨pp,hpbig⟩
  have qgap : q-mexAt p ≤ J := by
    by_cases early : q ≤ J
    · omega
    obtain ⟨r,pr,rt,rq,g,_,_⟩ := win q (by omega) hq.1 (by omega)
    have prior : ¬(r.Prime ∧ max 2 (mexAt p) < r) := Nat.find_min ef rq
    have hlr : r ≤ max 2 (mexAt p) := le_of_not_gt (fun h => prior ⟨pr,h⟩)
    omega
  have qlt : q < p := by omega
  have pref := maxD hq.1 (by omega)
  have top := record_bridge hq.1 pp (by omega) (by omega) qlt
    (prime_index_order hq.1 pp qlt (a_rank q) (a_rank p)) recD pref
    ((maxH hq.1 (by omega)).trans holes) ((maxH pp hpX).trans holes)
  have hs := Nat.sqrt_le_sqrt (show q ≤ X by omega)
  have := pi_le_self q.sqrt
  omega

#print axioms finite_global_delay

private noncomputable def windowScale (x : ℝ) : ℝ := x / (Real.log x)^2

private theorem windowScale_mono : MonotoneOn windowScale (Set.Ici (Real.exp 2)) := by
  have info {x : ℝ} (hx : x ∈ Set.Ici (Real.exp 2)) : 0 < x ∧ 2 ≤ Real.log x := by
    have hl : Real.exp 2 ≤ x := hx
    have hp := (Real.exp_pos 2).trans_le hl
    exact ⟨hp, (Real.le_log_iff_exp_le hp).mpr hl⟩
  have deriv {x : ℝ} (hx : x ∈ Set.Ici (Real.exp 2)) :
      HasDerivAt windowScale
        ((1 * (Real.log x)^2 - x * (2 * (Real.log x)^1 * x⁻¹)) / ((Real.log x)^2)^2) x := by
    obtain ⟨hp,hlog⟩ := info hx
    have hlog' : Real.log x ≠ 0 := by linarith
    exact (hasDerivAt_id x).div ((Real.hasDerivAt_log hp.ne').pow 2) (pow_ne_zero _ hlog')
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun _ hx => (deriv hx).continuousAt.continuousWithinAt)
    (fun _ hx => (deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hh := interior_subset hx
  obtain ⟨hp,hlog⟩ := info hh
  rw [(deriv hh).deriv]
  apply div_nonneg _ (by positivity)
  have hm : x * (2 * Real.log x ^ 1 * x⁻¹) = 2 * Real.log x := by
    field_simp
  rw [hm, one_mul]
  nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log x) (by linarith : 0 ≤ Real.log x-2)]

private theorem sqrt_le_windowScale :
    ∀ᶠ n : ℕ in atTop, (n.sqrt : ℝ) ≤ windowScale n := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0 < (1/2:ℝ) by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,
    eventually_ge_atTop (2:ℕ)] with n hn hlarge
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos hp
  have hpow : Real.log (n:ℝ)^2 ≤ Real.sqrt n := by
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg,
      hlog.le] using hn
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul Real.nat_sqrt_le_real_sqrt hpow (sq_nonneg _)
      (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

/-- The actual maximal lag has the asserted order, given the quantitative
prime-window theorem. No record estimates or combinatorial hypotheses remain. -/
theorem delayMax_isBigO (windows : PrimeWindows) :
    (fun n : ℕ => (delayMax n : ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ)/(Real.log (n:ℝ))^2) := by
  obtain ⟨C,hC,hwin⟩ := windows
  obtain ⟨A,hA⟩ := eventually_atTop.1 hwin
  obtain ⟨B,hB⟩ := exists_nat_ge (Real.exp 2)
  let K := A+B+2
  rw [isBigO_iff]
  refine ⟨4918*((K:ℝ)+C+1)+1000+259588239085, ?_⟩
  filter_upwards [sqrt_le_windowScale,eventually_ge_atTop (2:ℕ)] with X hs hx
  have hpos : 0 ≤ windowScale X := div_nonneg (by positivity) (sq_nonneg _)
  have hone : 1 ≤ windowScale X := by
    have hroot := Nat.sqrt_le_sqrt hx
    have : 1 ≤ X.sqrt := by simpa using hroot
    exact le_trans (by exact_mod_cast this) hs
  let J := K + ⌈C*windowScale X⌉₊
  have w : WindowsUpTo X J := by
    intro P hPX hp hJP
    have hAP : A ≤ P := by dsimp [J,K] at hJP; omega
    have hBP : B ≤ P := by dsimp [J,K] at hJP; omega
    obtain ⟨Q,qp,h₂,hlt,width,hpop,hwide⟩ := hA P hAP
    refine ⟨Q,qp,h₂,hlt,?_,hpop,hwide⟩
    have hmin : Real.exp 2 ≤ (P:ℝ) := hB.trans (by exact_mod_cast hBP)
    have hPX' : (P:ℝ) ≤ X := by exact_mod_cast hPX
    have scal := windowScale_mono hmin (hmin.trans hPX') hPX'
    have hw : ((P-Q:ℕ):ℝ) ≤ C * windowScale X :=
      width.trans (mul_le_mul_of_nonneg_left scal hC.le)
    have hj : P-Q ≤ ⌈C*windowScale X⌉₊ := by
      exact_mod_cast hw.trans (Nat.le_ceil _)
    dsimp [J]
    omega
  have hmain := finite_global_delay hx w
  have hm : (delayMax X:ℝ) ≤ 4918*(J:ℝ)+1000*(X.sqrt:ℝ)+259588239085 := by
    exact_mod_cast hmain
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hC.le hpos)
  have hj : (J:ℝ) ≤ ((K:ℝ)+C+1)*windowScale X := by
    dsimp [J]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (K:ℝ) by positivity)
      (show 0 ≤ windowScale X-1 by linarith)]
  change ‖(delayMax X : ℝ)‖ ≤ _ * ‖windowScale X‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos]
  nlinarith

#print axioms delayMax_isBigO

theorem prime_delay_eps (windows : PrimeWindows) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ((p-mexAt p : ℕ) : ℝ) ≤ ε * scale (p : ℝ) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp (delayMax_isBigO windows)
  have hlog : Tendsto (fun p : ℕ => Real.log (p:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC,hlog.eventually_ge_atTop (C/ε), hlog.eventually_gt_atTop 0]
    with p hbound hsize hpos
  intro hp
  change ‖(delayMax p:ℝ)‖ ≤ C * ‖(p:ℝ)/(Real.log p)^2‖ at hbound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  have hl : C ≤ ε * Real.log p := by
    simpa [mul_comm] using (div_le_iff₀ he).mp hsize
  calc
    _ ≤ (delayMax p:ℝ) := by exact_mod_cast prime_delay_le_max hp
    _ ≤ C * ((p:ℝ)/(Real.log p)^2) := hbound
    _ ≤ (ε * Real.log p) * ((p:ℝ)/(Real.log p)^2) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      unfold scale
      field_simp [(show Real.log (p:ℝ) ≠ 0 from ne_of_gt hpos)]

#print axioms prime_delay_eps

end Quet
