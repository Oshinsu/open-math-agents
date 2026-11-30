import DeuxLignes
import PontBlocs
import IntervalleQuet

namespace Quet
open OMA.S_oeis_a127202 Filter Asymptotics
open scoped Topology Asymptotics

theorem exact_prime_rank {p : ℕ} (hp : p.Prime) :
    rank p + (holesAt p).card + (p/2).primeCounting + 1 =
      p + p.primeCounting + (extraAt p).card := by
  let I := Finset.Ioc 0 p
  let U := seenThrough (rank p)
  have hi := Finset.card_sdiff_add_card_inter I U
  have hu := Finset.card_sdiff_add_card_inter U I
  rw [Finset.inter_comm U I] at hu
  have hex := Finset.card_sdiff_of_subset (bigDoubles_subset hp)
  have hle := Finset.card_le_card (bigDoubles_subset hp)
  change (extraAt p).card = (U \ I).card - (bigDoubles p).card at hex
  change (bigDoubles p).card ≤ (U \ I).card at hle
  have ci : I.card = p := by simp [I]
  have cu : U.card = rank p := by
    simp [U,seenThrough,Finset.card_image_of_injective _ a_injective]
  have hd := card_bigDoubles hp
  change (holesAt p).card + (I ∩ U).card = I.card at hi
  omega

theorem holes_le_delay {p : ℕ} (hp : p.Prime) : (holesAt p).card ≤ p-mexAt p := by
  have sub : holesAt p ⊆ Finset.Ico (mexAt p) p := by
    intro x hx
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xp,le⟩ := Finset.mem_Ioc.mp hi
    have m := mexAt_le_missing (x:=p) xp (fun h => hu (seenThrough_mono (Nat.sub_le _ _) h))
    refine Finset.mem_Ico.mpr ⟨m,lt_of_le_of_ne le ?_⟩
    rintro rfl
    exact hu (mem_seenThrough.mpr ⟨_,rank_pos hp.pos,le_rfl,a_rank _⟩)
  simpa using Finset.card_le_card sub

private theorem bigger_prime (p : ℕ) : ∃ q, p < q ∧ q.Prime := by
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨q,hq,pr⟩

noncomputable def followingPrime (p : ℕ) : ℕ := Nat.find (bigger_prime p)

theorem following_spec (p : ℕ) : p < followingPrime p ∧ (followingPrime p).Prime :=
  Nat.find_spec (bigger_prime p)

theorem following_min {q p : ℕ} (hq : q.Prime) (gt : p < q) : followingPrime p ≤ q :=
  Nat.find_min' (bigger_prime p) ⟨gt,hq⟩

theorem following_le_twice {p : ℕ} (hp : 0 < p) : followingPrime p ≤ 2*p := by
  obtain ⟨q,hq,gt,le⟩ := Nat.bertrand p hp.ne'
  exact (following_min hq gt).trans le

private theorem prime_le_front {x n : ℕ} (pr : x.Prime) (hr : rank x ≤ n) : x ≤ front n :=
  Finset.le_sup (f:=id) (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨rank x,Finset.mem_range.mpr (by omega),a_rank x⟩,pr⟩)

theorem front_spec {n : ℕ} (hn : 2 ≤ n) :
    (front n).Prime ∧ rank (front n) ≤ n ∧ n < rank (followingPrime (front n)) := by
  let s := ((Finset.range (n+1)).image a).filter Nat.Prime
  have nonempty : s.Nonempty := ⟨2,Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨2,Finset.mem_range.mpr (by omega),rfl⟩,Nat.prime_two⟩⟩
  obtain ⟨p,hp,he⟩ := Finset.sup_mem_of_nonempty (f:=id) nonempty
  change p = front n at he
  subst p
  obtain ⟨hv,pr⟩ := Finset.mem_filter.mp hp
  obtain ⟨j,hj,ev⟩ := Finset.mem_image.mp hv
  have hindex := (congrArg rank ev)
  rw [rank_a] at hindex
  have lt := Finset.mem_range.mp hj
  refine ⟨pr,by omega,?_⟩
  by_contra! le
  exact (following_spec (front n)).1.not_ge (prime_le_front (following_spec _).2 le)

theorem folded_double {n : ℕ} (hn : 2 ≤ n) (hd : a n % 2 = 0 ∧ Nat.Prime (a n / 2)) :
    folded n = primeCoordinate n := by
  let q := a n / 2
  have qpr : q.Prime := hd.2
  have value : a n = 2*q := by dsimp [q]; omega
  have doubleRank := rank_double_prime qpr
  rw [← value,rank_a] at doubleRank
  obtain ⟨pr,le,_⟩ := front_spec hn
  have qle : q ≤ front n := prime_le_front qpr (by omega)
  have eq : q = front n := by
    apply le_antisymm qle
    by_contra! gt
    have a := prime_rank_strictMono qpr pr gt
    have same : rank (front n) = n := by omega
    have ev := a_rank (front n)
    rw [same,value] at ev
    have dvd : q ∣ front n := ev ▸ dvd_mul_left _ _
    exact gt.ne ((Nat.prime_dvd_prime_iff_eq qpr pr).mp dvd)
  have hm : multiplier n = 2 := if_pos hd
  simp only [folded,hm,primeCoordinate,← eq,value,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem ordinary_front_bounds {n : ℕ} (hn : 2 ≤ n) (ordinary : ¬(a n % 2 = 0 ∧ Nat.Prime (a n/2))) :
    mexAt (front n) ≤ a n ∧
    (a n ≤ followingPrime (front n) ∨ a n ∈ extraAt (followingPrime (front n))) := by
  obtain ⟨pr,le,lt⟩ := front_spec hn
  have pos := OMA.supporting_positivity.1 n (by omega)
  constructor
  · apply mexAt_le_missing pos
    intro seen
    obtain ⟨j,_,h,eq⟩ := mem_seenThrough.mp seen
    have := rank_pos pr.pos
    have := a_injective eq
    omega
  · by_cases h : a n ≤ followingPrime (front n)
    · exact Or.inl h
    · apply Or.inr
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_sdiff.mpr ⟨mem_seenThrough.mpr ⟨n,by omega,lt.le,rfl⟩,
          fun hh => h (Finset.mem_Ioc.mp hh).2⟩
      · intro hb
        obtain ⟨q,hq,ev⟩ := Finset.mem_image.mp hb
        apply ordinary
        rw [← ev]
        exact ⟨by omega,by simpa using (Finset.mem_filter.mp hq).2⟩

def AtPrimesSmall (err : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → err p ≤ ε*scale p

private theorem tendsto_front_nat : Tendsto front atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes b
  exact ⟨rank p,fun n hn => hp.trans (prime_le_front pr hn)⟩

theorem tendsto_following : Tendsto followingPrime atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b,fun n hn => hn.trans (following_spec n).1.le⟩

theorem sqrt_plus_one_small : AtPrimesSmall (fun p => (p.sqrt : ℝ)+1) := by
  intro ε he
  have hh := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop)
  filter_upwards [isLittleO_iff.mp hh (show 0 < ε/2 by linarith),eventually_ge_atTop 2]
    with p h hp
  intro _
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have lpos : 0 < Real.log (p:ℝ) := Real.log_pos (by linarith)
  change |Real.log (p:ℝ)| ≤ ε/2*|(p:ℝ) ^ (1/2:ℝ)| at h
  rw [← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos lpos] at h
  have ns : (p.sqrt:ℝ)^2 ≤ (p:ℝ) := by exact_mod_cast Nat.sqrt_le' p
  have rs := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have s0 := Real.sqrt_nonneg (p:ℝ)
  have e : (p.sqrt:ℝ)+1 ≤ 2*Real.sqrt (p:ℝ) := by nlinarith [sq_nonneg ((p.sqrt:ℝ)-Real.sqrt (p:ℝ))]
  rw [scale,←mul_div_assoc,le_div_iff₀ lpos]
  calc ((p.sqrt:ℝ)+1)*Real.log p ≤ (2*Real.sqrt p)*(ε/2*Real.sqrt p) :=
          mul_le_mul e h lpos.le (by positivity)
       _ = ε*p := by nlinarith [congrArg (ε* ·) rs]

theorem rank_error_small
    (primeCounts : AtPrimesSmall (fun p => |(p.primeCounting:ℝ)-(p/2).primeCounting-scale p/2|))
    (delay : AtPrimesSmall (fun p => (p:ℝ)-mexAt p)) :
    AtPrimesSmall (fun p => |(rank p:ℝ)-p-scale p/2|) := by
  intro ε he
  have e3 : 0 < ε/3 := by positivity
  filter_upwards [primeCounts (ε/3) e3,delay (ε/3) e3,sqrt_plus_one_small (ε/3) e3]
    with p h₁ h₂ h₃
  intro hp
  obtain ⟨a,b⟩ := abs_le.mp (h₁ hp)
  have d := h₂ hp
  have s := h₃ hp
  have r : (rank p : ℝ) + (holesAt p).card + (p/2).primeCounting + 1 =
    p + (p.primeCounting : ℝ) + (extraAt p).card := by exact_mod_cast exact_prime_rank hp
  have hd : ((holesAt p).card : ℝ) ≤ (p:ℝ) - mexAt p := by
    have hh := holes_le_delay hp
    have hm := mexAt_le_self hp.pos
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show (holesAt p).card + mexAt p ≤ p by omega)
  have hs : ((extraAt p).card : ℝ) ≤ p.sqrt := by
    have count : p.sqrt.primeCounting ≤ p.sqrt := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
      simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 p.sqrt))
    exact_mod_cast (extraAt_card_le hp).trans count
  have pos : 0 ≤ scale (p:ℝ) := div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (holesAt p).card (α:=ℝ),
    Nat.cast_nonneg (extraAt p).card (α:=ℝ),mul_nonneg he.le pos]

private theorem scale_upper_pair {p P : ℕ} (hlog : 1 ≤ Real.log (p:ℝ))
    (hp : 0 < p) (hP : p ≤ P) (twice : P ≤ 2*p) :
    scale (P:ℝ) ≤ 2*scale (p:ℝ) ∧ scale (P:ℝ)-scale (p:ℝ) ≤ (P:ℝ)-p := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have le : (p:ℝ) ≤ P := by exact_mod_cast hP
  have two : (P:ℝ) ≤ 2*p := by exact_mod_cast twice
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have logs := Real.log_le_log hpr le
  have obs : scale (P:ℝ) ≤ (P:ℝ) / Real.log (p:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) lp logs
  constructor
  · change scale (P:ℝ) ≤ 2*((p:ℝ)/Real.log p)
    rw [←mul_div_assoc]
    exact obs.trans (div_le_div_of_nonneg_right two lp.le)
  · have h := (le_div_iff₀ lp).mp (le_refl ((P:ℝ)/Real.log p))
    have m := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr le)
    unfold scale at *
    have ep := div_mul_cancel₀ (p:ℝ) lp.ne'
    apply (mul_le_mul_iff_left₀ lp).mp
    nlinarith [mul_le_mul_of_nonneg_right obs lp.le]

private theorem front_scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale (primeCoordinate n) := by
  have h := (front_spec hn).1.one_lt
  unfold primeCoordinate
  exact div_pos (by exact_mod_cast Nat.zero_lt_of_lt h) (Real.log_pos (by exact_mod_cast h))

/-- A single uniform little-o estimate for each of the two exact
observables at the front, derived by sandwiching between consecutive
prime ranks. The inputs concern numbers and prime endpoints. -/
theorem twoLines_of_prime_bounds
    (primeCounts : AtPrimesSmall (fun p => |(p.primeCounting:ℝ)-(p/2).primeCounting-scale p/2|))
    (delay : AtPrimesSmall (fun p => (p:ℝ)-mexAt p))
    (gap : AtPrimesSmall (fun p => (followingPrime p:ℝ)-p))
    (sieve : ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ z ∈ extraAt p, (z:ℝ) ≤ p + ε*scale p) : TwoLines := by
  have ranks := rank_error_small primeCounts delay
  have common (ε : ℝ) (he : 0<ε) :
      ∀ᶠ n : ℕ in atTop, |index n-primeCoordinate n-scale (primeCoordinate n)/2| ≤
        ε*scale (primeCoordinate n) ∧ |folded n-primeCoordinate n| ≤ ε*scale (primeCoordinate n) := by
    let c := ε/5
    have hc : 0<c := by dsimp [c]; positivity
    have t := tendsto_front_nat
    have t' := tendsto_following.comp t
    have hlog := (Real.tendsto_log_atTop.comp front_tends).eventually_ge_atTop 1
    filter_upwards [eventually_ge_atTop 2,t.eventually (delay c hc),t.eventually (ranks c hc),
      t'.eventually (ranks c hc),t'.eventually (sieve c hc),t.eventually (gap c hc),hlog]
      with n hn hd hlow hhi hbig hgap logp
    let p := front n
    let P := followingPrime p
    obtain ⟨hp,lb,ub⟩ := front_spec hn
    have hP := (following_spec p).2
    have H₀ := abs_le.mp (hlow hp)
    have H₁ := abs_le.mp (hhi hP)
    have H₂ := hgap hp
    have H₃ := hd hp
    have cs := scale_upper_pair (p:=p) (P:=P) logp hp.pos (following_spec p).1.le
      (following_le_twice hp.pos)
    have E := mul_le_mul_of_nonneg_left cs.1 hc.le
    have le : ((rank p):ℝ) ≤ n := by exact_mod_cast lb
    have lt : (n:ℝ) ≤ rank P := by exact_mod_cast ub.le
    have H₄ : 0 ≤ c*scale (p:ℝ) := mul_nonneg hc.le (front_scale_pos hn).le
    change - (c * scale (p:ℝ)) ≤ (rank p:ℝ)-p-scale p/2 ∧ _ at H₀
    change _ ∧ (rank P:ℝ)-P-scale P/2 ≤ c*scale (P:ℝ) at H₁
    change (P:ℝ)-p ≤ c * scale (p:ℝ) at H₂
    change (p:ℝ)-mexAt p ≤ c * scale (p:ℝ) at H₃
    have eps : ε*scale (p:ℝ) = 5*(c*scale (p:ℝ)) := by dsimp [c]; ring
    change |(n:ℝ)-p-scale p/2| ≤ ε*scale (p:ℝ) ∧ |folded n-p| ≤ ε*scale (p:ℝ)
    rw [eps,abs_le,abs_le]
    refine ⟨⟨by linarith [H₀.1],by linarith [H₁.2,cs.2]⟩,?_⟩
    by_cases double : a n % 2 = 0 ∧ (a n/2).Prime
    · have eq : folded n = (p:ℝ) := folded_double hn double
      rw [eq]
      constructor <;> linarith
    · have obs := ordinary_front_bounds hn double
      have low : (mexAt p:ℝ) ≤ a n := by exact_mod_cast obs.1
      have high : (a n:ℝ) ≤ P + c*scale (P:ℝ) := by
        rcases obs.2 with h | h
        · have h' : (a n:ℝ) ≤ P := by exact_mod_cast h
          have posP : 0 < scale (P:ℝ) := div_pos (by exact_mod_cast hP.pos)
            (Real.log_pos (by exact_mod_cast hP.one_lt))
          linarith [mul_nonneg hc.le posP.le]
        · exact hbig hP _ h
      have eq : folded n = (a n:ℝ) := by simp [folded,multiplier,double]
      rw [eq]
      constructor <;> linarith
  apply twoLines_of_frontier_estimates <;> rw [isLittleO_iff] <;> intro ε he
  · filter_upwards [common ε he,eventually_ge_atTop 2] with n h hn
    simpa [Real.norm_eq_abs,abs_of_pos (front_scale_pos hn)] using h.1
  · filter_upwards [common ε he,eventually_ge_atTop 2] with n h hn
    simpa [Real.norm_eq_abs,abs_of_pos (front_scale_pos hn)] using h.2

#print axioms exact_prime_rank
#print axioms ordinary_front_bounds
#print axioms twoLines_of_prime_bounds

end Quet
