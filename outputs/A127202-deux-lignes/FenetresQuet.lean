import PublishedPNT
import IntervalleQuet

open Filter Asymptotics
open scoped Topology
namespace Quet

private noncomputable def windowSet (v d : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp v⌋₊).filter fun p => p.Prime ∧ Real.exp (v-d) < (p:ℝ)

private theorem gain {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) :
    d / 2 ≤ 1 - Real.exp (-d) := by
  rw [Real.exp_neg]
  have hu := Real.add_one_le_exp d
  have hinv := one_div_le_one_div_of_le (show 0 < d+1 by linarith) hu
  rw [one_div,one_div] at hinv
  have hr : (d+1)⁻¹ ≤ 1-d/2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr h1)]
  linarith

private theorem window_lower (v d : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hd : ∀ᶠ n in atTop, (v n)⁻¹ ^ 2 ≤ d n ∧ d n ≤ 1) :
    ∀ᶠ n in atTop, d n * Real.exp (v n) ≤
      4 * v n * ((windowSet (v n) (d n)).card : ℝ) := by
  have main := Erdos768.primes_in_log_interval_proof v d hv hd
  filter_upwards [hv.eventually_gt_atTop 0,hd,
    main.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with n hn hh hm
  have hdp : 0 < d n := lt_of_lt_of_le (by positivity) hh.1
  have he : 0 < 1-Real.exp (-(d n)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc := (lt_div_iff₀ (div_pos (mul_pos he (Real.exp_pos _)) hn)).mp hm
  change (1/2:ℝ) * ((1-Real.exp (-(d n))) * Real.exp (v n) / v n) <
    ((windowSet (v n) (d n)).card : ℝ) at hc
  have hc' : (1/2:ℝ)*((1-Real.exp (-(d n)))*Real.exp (v n)) <
      ((windowSet (v n) (d n)).card:ℝ)*v n := by
    apply (div_lt_iff₀ hn).mp
    simpa [mul_div_assoc] using hc
  have hl := mul_le_mul_of_nonneg_right (gain hdp.le hh.2) (Real.exp_pos (v n)).le
  linarith

private theorem shifted_size {u v : ℝ} (hu : 8 ≤ u) (hv : u/2 ≤ v) :
    v⁻¹ ^ 2 ≤ 4/u^2 ∧ 4/u^2 ≤ 1 := by
  have : 0 < v := by linarith
  have hu' : 0 < u := by linarith
  constructor
  · rw [inv_pow,← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 2*v-u by linarith) (show 0 ≤ 2*v+u by linarith)]
  · rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (u-1)]

private theorem large_resource :
    ∀ᶠ p : ℕ in atTop, 1000000000000 * (Real.log (p:ℝ))^3 ≤ Real.sqrt (p:ℝ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1/2)
    (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/1000000000000),
    eventually_ge_atTop 2] with p h hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have e : Real.exp (-(1/2:ℝ) * Real.log p) = (Real.sqrt p)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp', ← Real.exp_neg]
    congr 1; ring
  change (Real.log (p:ℝ)) ^ (3:ℝ) * Real.exp (-(1/2:ℝ) * Real.log p) < _ at h
  rw [e,show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv] at h
  have := (div_lt_iff₀ (Real.sqrt_pos.mpr hp')).mp h
  linarith

set_option maxHeartbeats 1600000 in
theorem prime_windows_concrete :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∃ Q : ℕ, Q.Prime ∧ 2<Q ∧ Q<P ∧
      ((P-Q : ℕ):ℝ) ≤ C * ((P:ℝ)/(Real.log (P:ℝ))^2) ∧
      2 * P.sqrt + 10 < (P/2).primeCounting - (Q/2).primeCounting ∧
      3 * (((P/2).primeCounting - (Q/2).primeCounting) + 2 * P.sqrt + 7) < P-Q := by
  refine ⟨8,by norm_num,?_⟩
  let u := fun p : ℕ => Real.log (p:ℝ)
  let d := fun p : ℕ => 4/(u p)^2
  let va := fun p => u p - d p
  let vb := fun p => u p - Real.log 2
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have basic : ∀ᶠ p in atTop, 8 ≤ u p ∧ 0 < d p ∧ d p ≤ 1/2 := by
    filter_upwards [hu.eventually_ge_atTop 8] with p hp
    refine ⟨hp,div_pos (by norm_num) (sq_pos_of_pos (by linarith)),?_⟩
    dsimp [d]; apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    nlinarith [sq_nonneg (u p-1)]
  have va_top : Tendsto va atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [basic, hu.eventually_ge_atTop (b+1)] with p hp hu'
    dsimp [va]; linarith [hp.2.2]
  have vb_top : Tendsto vb atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [hu.eventually_ge_atTop (b+Real.log 2)] with p hp
    dsimp [vb]; linarith
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ha := window_lower va d va_top (by
    filter_upwards [basic] with p h; apply shifted_size h.1; dsimp [va]; linarith [h.1,h.2.2])
  have hb := window_lower vb d vb_top (by
    filter_upwards [basic] with p h; apply shifted_size h.1; dsimp [vb]; linarith [h.1])
  filter_upwards [ha,hb,basic,large_resource,eventually_ge_atTop 100] with P hA hB hb hr hP
  have u8 := hb.1
  have dpos := hb.2.1
  have dh := hb.2.2
  have Pov : 0 < (P:ℝ) := by exact_mod_cast (show 0<P by omega)
  have eu : Real.exp (u P) = P := Real.exp_log Pov
  have eA : Real.exp (va P) = (P:ℝ) * Real.exp (-(d P)) := by
    dsimp only [va]; rw [sub_eq_add_neg,Real.exp_add,eu]
  have eB : Real.exp (vb P) = (P:ℝ)/2 := by dsimp only [vb]; rw [Real.exp_sub,eu,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have eAlo : Real.exp (va P - d P) = (P:ℝ)*Real.exp (-(2*d P)) := by
    rw [sub_eq_add_neg,Real.exp_add,eA,mul_assoc,←Real.exp_add]; congr 2; ring
  have eHlo : Real.exp (vb P - d P) = Real.exp (va P)/2 := by
    rw [sub_eq_add_neg,Real.exp_add,eB,eA]; ring
  have apos : 0 < ((windowSet (va P) (d P)).card:ℝ) := by
    by_contra! hc
    have hav : 0 ≤ va P := by dsimp [va]; linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ)≤4) hav) hc,
      mul_pos dpos (Real.exp_pos (va P))]
  obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (show 0 < (windowSet (va P) (d P)).card by exact_mod_cast apos)
  obtain ⟨hI,hprime,hlo⟩ := Finset.mem_filter.mp hQ
  have hhigh := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hI).2
  have lo3 : (2:ℝ)<Real.exp (va P-d P) := by
    have : Real.log 2 < va P-d P := by dsimp [va]; linarith
    exact (Real.exp_log (by norm_num : (0:ℝ)<2)) ▸ (Real.exp_lt_exp.mpr this)
  have htwo : 2<Q := by exact_mod_cast (lo3.trans hlo)
  have hQP : Q<P := by
    have : Real.exp (va P) < P := by
      rw [←eu]; apply Real.exp_lt_exp.mpr; dsimp [va]; linarith
    exact_mod_cast (hhigh.trans_lt this)
  have hwidth : ((P-Q:ℕ):ℝ) ≤ 8*((P:ℝ)/(u P)^2) := by
    rw [Nat.cast_sub hQP.le]
    rw [eAlo] at hlo
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*d P))) Pov.le
    dsimp [d] at hlo h
    linarith [show (P:ℝ)*(2*(4/(u P)^2)) = 8*((P:ℝ)/(u P)^2) by ring]
  have hcount : ((windowSet (vb P) (d P)).card:ℝ) ≤
      (((P/2).primeCounting - (Q/2).primeCounting : ℕ):ℝ) := by
    rw [windowSet,Erdos768.count_eq_primeCounting_diff _ _ dpos.le,eB,eHlo]
    have hf : ⌊(P:ℝ)/2⌋₊ = P/2 := by rw [Nat.floor_div_ofNat, Nat.floor_natCast]
    rw [hf,Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_div_right hQP.le))]
    have hqf : Q/2 ≤ ⌊Real.exp (va P)/2⌋₊ := by
      have ht : ((Q/2:ℕ):ℝ) ≤ (Q:ℝ)/2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self Q 2
      exact Nat.le_floor (ht.trans (by linarith))
    have hm := Nat.monotone_primeCounting hqf
    exact sub_le_sub_left (by exact_mod_cast hm) _
  have hnum := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 4*vb P by dsimp [vb]; linarith)
  rw [eB] at hB
  let A := (P/2).primeCounting - (Q/2).primeCounting
  have hu0 : 0 < u P := by linarith
  have hB' : d P * ((P:ℝ)/2) ≤ 4*u P*(A:ℝ) := by
    calc _ ≤ _ := hB
         _ ≤ 4*(vb P)*(A:ℝ) := hnum
         _ ≤ _ := by dsimp [vb]; nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg A)]
  have hR : (P.sqrt:ℝ) ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' P)
  have hbig : (1000000000000:ℝ)*(u P)^3 ≤ Real.sqrt P := hr
  have cube : (1:ℝ) ≤ (u P)^3 := by
    calc _ ≤ (8:ℝ)^3 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) u8 _
  have high_resource : (2*(P.sqrt:ℝ)+1000000000000)*(u P)^3 < (P:ℝ)/1000 := by
    have hT : 1000000000000 ≤ Real.sqrt (P:ℝ) := by linarith only [hbig,cube]
    calc _ ≤ (3*Real.sqrt (P:ℝ))*(Real.sqrt (P:ℝ)/1000000000000) :=
           mul_le_mul (by linarith only [hT,hR]) (by linarith only [hbig]) (by positivity) (by positivity)
         _ < _ := by nlinarith only [Real.sq_sqrt Pov.le, Pov]
  have gaplow : (P:ℝ)*(d P/2) ≤ (P:ℝ)-Q := by
    rw [eA] at hhigh
    nlinarith [mul_le_mul_of_nonneg_left (gain dpos.le (by linarith)) Pov.le]
  have hclear : d P * (u P)^2 = 4 := by
    dsimp only [d]
    field_simp [hu0.ne']
  have Abig : 2*P.sqrt+10 < A := by
    by_contra! h
    have hc : (A:ℝ) ≤ 2*(P.sqrt:ℝ)+1000000000000 := by
      have h' : (A:ℝ) ≤ 2*(P.sqrt:ℝ)+10 := by exact_mod_cast h
      linarith only [h']
    have hm := mul_le_mul_of_nonneg_right hB' (sq_nonneg (u P))
    have he := congrArg (fun x : ℝ => x * ((P:ℝ)/2)) hclear
    have ht := mul_le_mul_of_nonneg_right hc (show 0 ≤ (u P)^3 by positivity)
    nlinarith only [hm,he,ht,high_resource,Pov]
  have gapbig : 100*(2*P.sqrt + 10000000000) < P-Q := by
    by_contra! h
    have hc : (P:ℝ)-Q ≤ 100*(2*(P.sqrt:ℝ)+1000000000000) := by
      have hh : ((P-Q:ℕ):ℝ) ≤ 100*(2*(P.sqrt:ℝ)+10000000000) := by exact_mod_cast h
      rw [Nat.cast_sub hQP.le] at hh
      linarith only [hh]
    have hm := mul_le_mul_of_nonneg_right gaplow (sq_nonneg (u P))
    have he := congrArg (fun x : ℝ => x * (P:ℝ)) hclear
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (u P))
    have h2 := mul_nonneg (show 0 ≤ (2*(P.sqrt:ℝ)+1000000000000) by positivity)
        (mul_nonneg (sq_nonneg (u P)) (show 0 ≤ u P-1 by linarith only [u8]))
    nlinarith only [hm,he,h1,h2,high_resource,Pov]
  refine ⟨Q,hprime,htwo,hQP,hwidth,Abig,?_⟩
  have hs := sieve_half_interval hQP.le
  dsimp [A] at Abig
  omega

#print axioms prime_windows_concrete
end Quet
