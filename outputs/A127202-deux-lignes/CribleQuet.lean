import ExcursionsQuet

namespace Quet

open OMA.S_oeis_a127202 Finset

/-- Saturation injects candidate multiples into small prime factors. A prime
dividing the current trigger cannot be reused by any earlier overshoot. -/
theorem sieve_card_le {p z q K : ℕ} (hp : p.Prime) (hz : z ∈ extraAt p)
    (hq : 1 < q) (trigger : q ∣ a (rank z-1)) (C : Finset ℕ)
    (cand : ∀ w ∈ C, p < w ∧ w < z ∧ q ∣ w)
    (small : ∀ w ∈ C, ∀ r, r.Prime → r ∣ w → ¬r ∣ q → r ≤ K) : C.card ≤ K := by
  classical
  obtain ⟨high, _⟩ := mem_sdiff.mp hz
  obtain ⟨seen, outside⟩ := mem_sdiff.mp high
  obtain ⟨zp, rle⟩ := mem_seenThrough_iff_rank.mp seen
  have pz : p < z := by
    by_contra! hle
    exact outside (mem_Ioc.mpr ⟨zp,hle⟩)
  have zlt : rank z < rank p := by
    by_contra! hle
    have e : rank z = rank p := by omega
    have : z = p := by simpa only [a_rank] using congrArg a e
    omega
  have hp2 : 2 < p := by
    by_contra! h
    have ep := le_antisymm h hp.two_le
    subst p
    have two : rank 2 = 2 := rank_a 2
    have rz := rank_pos zp
    have ez : rank z = 1 := by omega
    have val := a_rank z
    rw [ez] at val
    change 1 = z at val
    omega
  have below (w : ℕ) (hw : w ∈ C) : rank w < rank z :=
    consumed_before_excursion hp hz hq trigger (cand w hw).2.2 (cand w hw).2.1
  have escZ := escape_below_prime hp hp2 (a_rank p) zlt
    (show p < a (rank z) by simpa only [a_rank] using pz)
  have rankHigh (w : ℕ) (hw : w ∈ C) : p < a (rank w) := by
    simpa only [a_rank] using (cand w hw).1
  have label (w : ℕ) : ∃ r, w ∈ C → r.Prime ∧ r ≤ K ∧ r ∣ a (rank w-1) := by
    by_cases hw : w ∈ C
    · have wt := (below w hw).trans zlt
      obtain ⟨r,hr,ry,rw'⟩ := shared_factor_at_escape hp hp2 (a_rank p) wt (rankHigh w hw)
      have banned := saturation_below_chosen hp hp2 (a_rank p) wt (rankHigh w hw)
        (show rank w ≤ rank z-1 by have := below w hw; omega)
        (lt_trans escZ.2.2.1 (rankHigh w hw)) hr.one_lt ry
      refine ⟨r, fun _ => ⟨hr,small w hw r hr (by simpa only [a_rank] using rw')
        (fun divisor => banned (dvd_trans divisor trigger)),ry⟩⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose f hf using label
  have sep {u v : ℕ} (hu : u ∈ C) (hv : v ∈ C) (h : rank u < rank v) : f u ≠ f v := by
    have ev := escape_below_prime hp hp2 (a_rank p) ((below v hv).trans zlt) (rankHigh v hv)
    have ban := saturation_below_chosen hp hp2 (a_rank p) ((below u hu).trans zlt)
      (rankHigh u hu) (show rank u ≤ rank v - 1 by omega)
      (lt_trans ev.2.2.1 (rankHigh u hu)) (hf u hu).1.one_lt (hf u hu).2.2
    exact fun eq => ban (eq ▸ (hf v hv).2.2)
  have hc : C.card ≤ (Icc 1 K).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact mem_Icc.mpr ⟨(hf x hx).1.pos,(hf x hx).2.1⟩
    · intro x hx y hy eq
      rcases lt_trichotomy (rank x) (rank y) with h | h | h
      · exact (sep hx hy h eq).elim
      · simpa only [a_rank] using congrArg a h
      · exact (sep hy hx h eq.symm).elim
  simpa using hc

/-- A finite prime supply in (T,2T] bounds the largest excursion before p.
The candidates use one large prime and a complementary factor at most T.
No asymptotic prime distribution is assumed in the combinatorial proof. -/
theorem ordinary_sieve_bound {p z q T B : ℕ} (hp : p.Prime) (hz : z ∈ extraAt p)
    (hq : 1 < q) (hqd : q ∣ a (rank z-1)) (hT : 2 ≤ T)
    (cover : p ≤ 2*q*T*T) (width : 2*B ≤ T)
    (dense : 2*T < B * ((Ioc T (2*T)).filter Nat.Prime).card) :
    z ≤ p + 8*q*T*B := by
  classical
  by_contra! tooHigh
  let band := (Ioc T (2*T)).filter Nat.Prime
  let I := band ×ˢ range B
  let m := fun r => 4*q*r
  let s := fun i : ℕ × ℕ => p / m i.1 + (i.2+1)
  let w := fun i : ℕ × ℕ => m i.1 * s i
  let C := I.image w
  have member (i : ℕ × ℕ) (hi : i ∈ I) :
      T < i.1 ∧ i.1 ≤ 2*T ∧ i.1.Prime ∧ i.2 < B := by
    obtain ⟨prime, bj⟩ := mem_product.mp hi
    obtain ⟨rr,rp⟩ := mem_filter.mp prime
    exact ⟨(mem_Ioc.mp rr).1,(mem_Ioc.mp rr).2,rp,mem_range.mp bj⟩
  have mpos (i : ℕ × ℕ) (hi : i ∈ I) : 0 < m i.1 := by
    have h := (member i hi).1
    have hiPos : 0 < i.1 := by omega
    have hqPos : 0 < q := by omega
    dsimp [m]; positivity
  have sbounds (i : ℕ × ℕ) (hi : i ∈ I) : 0 < s i ∧ s i ≤ T := by
    obtain ⟨left, _, _, bj⟩ := member i hi
    have pd : 2*p ≤ m i.1*T := by
      calc 2*p ≤ 2*(2*q*T*T) := Nat.mul_le_mul_left _ cover
           _ = 4*q*T*T := by ring
           _ ≤ m i.1*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ left.le)
    have hd : 2*(p / m i.1) ≤ T := by
      apply Nat.le_of_mul_le_mul_left _ (mpos i hi)
      calc m i.1 * (2*(p / m i.1)) = 2*(m i.1*(p/m i.1)) := by ring
           _ ≤ 2*p := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
           _ ≤ m i.1*T := pd
    dsimp [s]
    omega
  have wbounds (i : ℕ × ℕ) (hi : i ∈ I) : p < w i ∧ w i ≤ p+8*q*T*B := by
    obtain ⟨_, right, _, bj⟩ := member i hi
    constructor
    · apply lt_of_lt_of_le (Nat.lt_mul_div_succ p (mpos i hi))
      exact Nat.mul_le_mul_left _ (by dsimp [s]; omega)
    · calc w i = m i.1*(p/m i.1) + m i.1*(i.2+1) := Nat.mul_add .. 
           _ ≤ p + (4*q*(2*T))*B := Nat.add_le_add (Nat.mul_div_le _ _)
             (Nat.mul_le_mul (Nat.mul_le_mul_left _ right) (by omega))
           _ = p+8*q*T*B := by ring
  have inj : (I : Set (ℕ × ℕ)).InjOn w := by
    intro i hi j hj eq
    have e : i.1 * s i = j.1 * s j := Nat.eq_of_mul_eq_mul_left
      (show 0 < 4*q by positivity) (by simpa only [w,m,Nat.mul_assoc] using eq)
    have dvd : i.1 ∣ j.1 * s j := e ▸ dvd_mul_right _ _
    have er : i.1 = j.1 := by
      rcases (member i hi).2.2.1.dvd_mul.mp dvd with dj | ds
      · exact ((Nat.dvd_prime (member j hj).2.2.1).mp dj).resolve_left
          (member i hi).2.2.1.ne_one
      · have le := Nat.le_of_dvd (sbounds j hj).1 ds
        have := (sbounds j hj).2
        have := (member i hi).1
        omega
    have es : s i = s j := Nat.eq_of_mul_eq_mul_left (member j hj).2.2.1.pos (er ▸ e)
    dsimp [s] at es
    rw [er] at es
    exact Prod.ext er (by omega)
  have ct : C.card ≤ 2*T := by
    apply sieve_card_le hp hz hq hqd
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      refine ⟨(wbounds i hi).1,lt_of_le_of_lt (wbounds i hi).2 tooHigh,?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    · intro v hv l hl dl nq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      rcases hl.dvd_mul.mp dl with dm | ds
      · rcases hl.dvd_mul.mp dm with d4q | dr
        · rcases hl.dvd_mul.mp d4q with d4 | dq
          · have := Nat.le_of_dvd (show 0 < 4 by decide) d4; omega
          · exact (nq dq).elim
        · exact le_trans (Nat.le_of_dvd (member i hi).2.2.1.pos dr) (member i hi).2.1
      · exact le_trans (Nat.le_of_dvd (sbounds i hi).1 ds) (by have := (sbounds i hi).2; omega)
  have card : C.card = band.card * B := by
    change (I.image w).card = band.card * B
    rw [card_image_of_injOn inj]
    simp [I]
  rw [card, Nat.mul_comm] at ct
  exact dense.not_ge ct

#print axioms ordinary_sieve_bound

end Quet
