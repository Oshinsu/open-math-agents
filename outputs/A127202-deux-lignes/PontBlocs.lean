import ControleBlocs
import RangQuet
import PremiersQuet
import ExcursionsQuet

namespace Quet
open OMA.S_oeis_a127202 QuetBlocks

theorem card_bigDoubles {p : ℕ} (hp : p.Prime) :
    (bigDoubles p).card + (p/2).primeCounting + 1 = p.primeCounting := by
  have p2 := hp.two_le
  have ids : ((Finset.Ioc (p/2) (p-1)).filter Nat.Prime) =
      p.primesBelow \ (p/2).primesLE := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE,
      Nat.mem_primesBelow]
    by_cases hs : s.Prime <;> simp [hs]
    omega
  have sub : (p/2).primesLE ⊆ p.primesBelow := by
    intro s hs
    exact Nat.mem_primesBelow.mpr ⟨by have := (Nat.mem_primesLE.mp hs).1; omega,
      (Nat.mem_primesLE.mp hs).2⟩
  have one : p.primesLE.card = p.primesBelow.card + 1 := by
    rw [Nat.primesLE, Nat.primesBelow_succ, if_pos hp,
        Finset.card_insert_of_notMem (Nat.notMem_primesBelow _)]
  rw [bigDoubles, Finset.card_image_of_injective _ (by intro x y h; change 2*x=2*y at h; omega), ids,
      ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Finset.card_sdiff_of_subset sub]
  have := Finset.card_le_card sub
  omega

/-- All finite checkpoint fields apart from the location of the prime
doubles follow directly from their explicit value set. -/
noncomputable def quetCheckpoint {p : ℕ} (hp : p.Prime)
    (location : bigDoubles p ⊆ seenThrough (rank p) \ Finset.Ioc 0 p) :
    Checkpoint p where
  seen := seenThrough (rank p)
  doubles := bigDoubles p
  location := location
  twicePrime := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨q,(Finset.mem_filter.mp hq).2,rfl⟩
  doubleCount := card_bigDoubles hp

theorem reject_before_greater (k h : ℕ) (positive : 0 < h)
    (absent : ∀ j, 1 ≤ j → j ≤ k+2 → a j ≠ h) (smaller : h < a (k+3)) :
    Nat.gcd (a (k+2)) h = Nat.gcd (a (k+1)) (a (k+2)) := by
  rw [Nat.gcd_comm (a (k+2)) h, Nat.gcd_comm (a (k+1)) (a (k+2))]
  by_contra ne
  exact smaller.not_ge ((greedy k).2 ⟨positive, absent, ne⟩)

private theorem rank_large {r : ℕ} (hr : 2 < r) : 3 ≤ rank r := by
  by_contra! small
  have e := a_rank r
  have hz : a 0 = 0 := rfl
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 2 := rfl
  interval_cases h : rank r <;> omega

theorem common_factor_holes {p : ℕ} (hp : p.Prime) (gt : 2 < p) :
    ∃ g : ℕ, 1 < g ∧ ∀ s ∈ holesAt p, g ∣ s := by
  obtain ⟨k, hk⟩ : ∃ k, rank p = k+3 := ⟨rank p-3, by have := rank_large gt; omega⟩
  have v : a (k+3) = p := hk ▸ a_rank p
  have cop : Nat.gcd (a (k+3)) (a (k+2)) = 1 := by
    rw [v]
    exact hp.coprime_iff_not_dvd.mpr (no_multiple_before_prime hp v (k+2) (by omega) (by omega))
  have different := (greedy k).1.2.2
  rw [cop] at different
  have pos := Nat.gcd_pos_of_pos_left (a (k+1)) (OMA.supporting_positivity.1 (k+2) (by omega))
  refine ⟨Nat.gcd (a (k+2)) (a (k+1)), by omega, ?_⟩
  intro s hs
  obtain ⟨hsI, hsu⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hs0, hsp⟩ := Finset.mem_Ioc.mp hsI
  have reject := reject_before_greater k s hs0 (by
    intro j hj hj' e
    exact hsu (mem_seenThrough.mpr ⟨j,hj,by omega,e⟩)) (by
    rw [v]
    by_contra! h
    have : s = p := by omega
    exact hsu (mem_seenThrough.mpr ⟨rank p,rank_pos hp.pos,le_rfl,this ▸ a_rank p⟩))
  rw [Nat.gcd_comm (a (k+2)) (a (k+1)), ← reject]
  exact Nat.gcd_dvd_right _ _

noncomputable def persistentHoles (Q P : ℕ) := (holesAt P).filter (· ≤ Q)

theorem shared_holes_at_both {Q P ell e : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P) (ranks : rank Q < rank P)
    (lp : ell.Prime) (power : (persistentHoles Q P).gcd id = ell^e) :
    (∀ x ∈ holesAt Q, ell ∣ x) ∧ (∀ x ∈ holesAt P, ell ∣ x) := by
  obtain ⟨gQ, hgQ, hdQ⟩ := common_factor_holes hQ oddQ
  obtain ⟨gP, hgP, hdP⟩ := common_factor_holes hP (by omega)
  constructor
  · apply holes_are_multiples lp (by omega : gQ ≠ 1) _ power hdQ
    intro s hs
    obtain ⟨hold, hsQ⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsI, hsu⟩ := Finset.mem_sdiff.mp hold
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hsI).1, hsQ⟩,
      fun seen => hsu (seenThrough_mono ranks.le seen)⟩
  · exact holes_are_multiples lp (by omega : gP ≠ 1) (Finset.filter_subset _ _) power hdP

private theorem actual_block_count_aux {Q P ell e k n : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P) (lp : ell.Prime) (he : e ≠ 0)
    (qrank : rank Q = k+2) (prank : rank P = (k+2)+n)
    (hS : (persistentHoles Q P).Nonempty) (power : (persistentHoles Q P).gcd id = ell^e) :
    hits (fun i => decide (¬ ell ∣ a (k+i+3))) n +
      hits (fun i => decide (ell = 2 ∧ (a (k+i+3)).Prime)) n ≤
      2 + hits (fun i => decide (ell ∣ a (k+i+3))) n := by
  have order : rank Q < rank P := by
    have neq : rank Q ≠ rank P := fun h =>
      hQP.ne (by simpa using congrArg a h)
    omega
  have allQ := (shared_holes_at_both hQ hP oddQ hQP order lp power).1
  let v := fun j => a (k+j+1)
  let marked := fun j => decide (ell = 2 ∧ (v (j+2)).Prime)
  have ha (i j : ℕ) : v (i+j) = a (k+i+(j+1)) := by
    unfold v
    congr 1
    omega
  have result := persistent_block_balance v marked n ell e lp he (persistentHoles Q P) hS power
  have changeG (j : ℕ) (_ : j < n) :
      Nat.gcd (v (j+1)) (v (j+2)) ≠ Nat.gcd (v j) (v (j+1)) := by
    rw [ha,ha,Nat.gcd_comm (a (k+j+2)) (a (k+j+3)), Nat.gcd_comm (v j) _]
    exact (greedy (k+j)).1.2.2
  have skip (j : ℕ) (hj : j < n) (nd : ¬ell ∣ v (j+2)) (s : ℕ)
      (hs : s ∈ persistentHoles Q P) :
      Nat.gcd (v (j+1)) s = Nat.gcd (v j) (v (j+1)) := by
    obtain ⟨old, hsQ⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsI, unseen⟩ := Finset.mem_sdiff.mp old
    have large : Q < v (j+2) := by
      by_contra! low
      apply nd
      apply allQ (v (j+2))
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨OMA.supporting_positivity.1 _ (by omega),low⟩,?_⟩
      intro mem
      obtain ⟨m, _, hm, eq⟩ := mem_seenThrough.mp mem
      have same := a_injective eq
      omega
    change Q < a (k+(j+2)+1) at large
    rw [show k+(j+2)+1=k+j+3 by omega] at large
    rw [ha]
    apply reject_before_greater (k+j) _ (Finset.mem_Ioc.mp hsI).1 _ (by omega)
    intro i hi hi' eq
    exact unseen (mem_seenThrough.mpr ⟨i,hi,by omega,eq⟩)
  have markN (j : ℕ) (hj : j < n) (hm : marked j = true) : ¬ell ∣ v (j+2) := by
    obtain ⟨rfl, prime⟩ := of_decide_eq_true hm
    intro dvd
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp dvd
    have aa : a 2 = 2 := rfl
    have bad := a_injective (aa.trans eq)
    change 2 = k+(j+2)+1 at bad
    omega
  have cop (j : ℕ) (_ : j < n) (hm : marked j = true) :
      Nat.gcd (v (j+1)) (v (j+2)) = 1 := by
    have prime := (of_decide_eq_true hm).2
    rw [Nat.gcd_comm]
    exact prime.coprime_iff_not_dvd.mpr
      (no_multiple_before_prime prime (show a (k+(j+2)+1) = _ from rfl) _ (by omega) (by omega))
  have next (j : ℕ) (_ : j+1 < n) (hm : marked j = true) : ell ∣ v (j+3) := by
    obtain ⟨rfl, hp⟩ := of_decide_eq_true hm
    have eq := prime_followed_by_double hp (show a (k+(j+2)+1) = _ from rfl)
    have re : v (j+3) = 2*v (j+2) := by simpa [v, Nat.add_assoc] using eq
    rw [re]
    exact dvd_mul_right _ _
  simpa only [marked, ha] using result changeG skip markN cop next

/-- Numerical drift in a genuine interval of Quet ranks. -/
theorem actual_block_count {Q P ell e : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P) (ranks : rank Q < rank P)
    (lp : ell.Prime) (he : e ≠ 0)
    (hS : (persistentHoles Q P).Nonempty) (power : (persistentHoles Q P).gcd id = ell^e) :
    let x := fun i => a (rank Q+i+1)
    let n := rank P-rank Q
    hits (fun i => decide (¬ell ∣ x i)) n +
      hits (fun i => decide (ell=2 ∧ (x i).Prime)) n ≤
      2 + hits (fun i => decide (ell ∣ x i)) n := by
  obtain ⟨k,hk⟩ : ∃ k, rank Q = k+2 := ⟨rank Q-2,by have := rank_large oddQ; omega⟩
  have ht := actual_block_count_aux (n := rank P-rank Q) hQ hP oddQ hQP lp he hk
    (by omega) hS power
  dsimp only
  have idx (i : ℕ) : rank Q + i + 1 = k+i+3 := by omega
  simpa only [idx] using ht

theorem seenThrough_image (t : ℕ) :
    seenThrough t = (Finset.range t).image (fun i => a (i+1)) := by
  ext x
  rw [mem_seenThrough, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,hjt,e⟩
    exact ⟨j-1,Finset.mem_range.mpr (by omega),by simpa [show j-1+1=j by omega] using e⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i+1,by omega, Finset.mem_range.mp hi,e⟩

private theorem sums_seen (ell t : ℕ) :
    balance ell (seenThrough t) = ∑ i ∈ Finset.range t, weight ell (a (i+1)) := by
  rw [seenThrough_image, balance, Finset.sum_image]
  intro x _ y _ eq
  exact Nat.add_right_cancel (a_injective eq)

private theorem hitsZ (f : ℕ → Bool) (t : ℕ) :
    (hits f t : ℤ) = ∑ i ∈ Finset.range t, ((bit (f i) : ℕ) : ℤ) := by
  simp [hits]

theorem balance_growth (ell k n : ℕ) :
    balance ell (seenThrough (k+n)) - balance ell (seenThrough k) =
      (hits (fun i => decide (ell ∣ a (k+i+1))) n : ℤ) -
      (hits (fun i => decide (¬ell ∣ a (k+i+1))) n : ℤ) := by
  rw [sums_seen,sums_seen,Finset.sum_range_add,add_sub_cancel_left,hitsZ,hitsZ,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases d : ell ∣ a (k+i+1) <;> simp [weight,bit,d]

private theorem prime_through {p : ℕ} (pp : p.Prime)
    (order : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → rank u < rank v) :
    (seenThrough (rank p)).filter Nat.Prime = p.primesLE := by
  ext s
  simp only [Finset.mem_filter,Nat.mem_primesLE,mem_seenThrough]
  constructor
  · rintro ⟨⟨j,_,hj,rfl⟩, ps⟩
    refine ⟨?_,ps⟩
    by_contra! large
    have h := order pp ps large
    rw [rank_a] at h
    omega
  · rintro ⟨le,pr⟩
    refine ⟨⟨rank s,rank_pos pr.pos,?_,a_rank s⟩,pr⟩
    rcases lt_or_eq_of_le le with lt | eq
    · exact (order pr pp lt).le
    · rw [eq]

private theorem hits_primes (p : ℕ) (pp : p.Prime)
    (order : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → rank u < rank v) :
    hits (fun i => decide (a (i+1)).Prime) (rank p) = p.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← prime_through pp order, seenThrough_image,
      Finset.filter_image, Finset.card_image_of_injective]
  · simp [hits,bit,Finset.sum_boole]
  · intro i j eq
    exact Nat.add_right_cancel (a_injective eq)

/-- Both inequalities in (3) on the actual finite sets, rather than on
an abstract word. The single order argument is the natural order of
prime appearances. -/
theorem actual_signed_drift {Q P ell e : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P)
    (order : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → rank u < rank v)
    (lp : ell.Prime) (he : e ≠ 0)
    (hS : (persistentHoles Q P).Nonempty) (power : (persistentHoles Q P).gcd id = ell^e) :
    (if ell=2 then (P.primeCounting : ℤ)-Q.primeCounting else 0) - 2 ≤
      balance ell (seenThrough (rank P)) - balance ell (seenThrough (rank Q)) := by
  have ranks := order hQ hP hQP
  let k := rank Q
  let n := rank P - rank Q
  have kn : k+n = rank P := by dsimp [k,n]; omega
  let x := fun i => a (k+i+1)
  have drift := actual_block_count hQ hP oddQ hQP ranks lp he hS power
  change hits (fun i => decide (¬ell ∣ x i)) n + hits (fun i => decide (ell=2 ∧ (x i).Prime)) n
     ≤ 2 + hits (fun i => decide (ell ∣ x i)) n at drift
  have diff := balance_growth ell k n
  rw [kn] at diff
  change balance ell (seenThrough (rank P)) - balance ell (seenThrough (rank Q)) =
      (hits (fun i => decide (ell ∣ x i)) n : ℤ) - (hits (fun i => decide (¬ell ∣ x i)) n : ℤ) at diff
  by_cases two : ell=2
  · simp only [two, ↓reduceIte, true_and] at drift ⊢
    have H : hits (fun i => decide (a (i+1)).Prime) k +
      hits (fun i => decide (x i).Prime) n = hits (fun i => decide (a (i+1)).Prime) (k+n) := by
      simp [hits, Finset.sum_range_add, x]
    rw [kn,hits_primes P hP order] at H
    change hits (fun i => decide (a (i+1)).Prime) (rank Q) + _ = _ at H
    rw [hits_primes Q hQ order] at H
    subst ell
    omega
  · simp only [two, ↓reduceIte] at drift ⊢
    omega

/-- Section 2 up to the choice of Q by a short-interval prime theorem.
The two explicit inequalities are the only analytic window assumptions. -/
theorem record_persistent_gcd {X Q P : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P) (hPX : P ≤ X)
    (record : (holesAt Q).card ≤ (holesAt P).card)
    (halfPrimes : (Q/2).primeCounting + 2 + 2 * X.sqrt.primeCounting < (P/2).primeCounting)
    (width : 3 * ((P/2).primeCounting - (Q/2).primeCounting + 2 * X.sqrt.primeCounting + 7) < P-Q)
    (hS : (persistentHoles Q P).Nonempty) : 6 ≤ (persistentHoles Q P).gcd id := by
  let S := persistentHoles Q P
  obtain ⟨g,hg,hd⟩ := common_factor_holes hP (by omega : 2 < P)
  have dvd : g ∣ S.gcd id := Finset.dvd_gcd (fun x hx => hd x (Finset.mem_filter.mp hx).1)
  obtain ⟨s,hs⟩ := hS
  have sp : 0 < s :=
    (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1).1
  have dg : 0 < S.gcd id := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hs) sp
  have ge := Nat.le_of_dvd dg dvd
  change 6 ≤ S.gcd id
  by_contra! small
  have pp : ∃ ell e : ℕ, ell.Prime ∧ e ≠ 0 ∧ S.gcd id = ell^e := by
    have vals : S.gcd id = 2 ∨ S.gcd id = 3 ∨ S.gcd id = 4 ∨ S.gcd id = 5 := by omega
    rcases vals with h | h | h | h
    · exact ⟨2,1,by decide,by decide,by simpa using h⟩
    · exact ⟨3,1,by decide,by decide,by simpa using h⟩
    · exact ⟨2,2,by decide,by decide,h⟩
    · exact ⟨5,1,by decide,by decide,by simpa using h⟩
  obtain ⟨ell,e,lp,ep,power⟩ := pp
  have ranks := prime_rank_strictMono hQ hP hQP
  have drift := actual_signed_drift hQ hP oddQ hQP prime_rank_strictMono lp ep ⟨s,hs⟩ power
  obtain ⟨hq,hp⟩ := shared_holes_at_both hQ hP oddQ hQP ranks lp power
  let A := quetCheckpoint hQ (bigDoubles_subset hQ)
  let B := quetCheckpoint hP (bigDoubles_subset hP)
  have ea : A.extra.card ≤ X.sqrt.primeCounting :=
    (extraAt_card_le hQ).trans (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (by omega)))
  have eb : B.extra.card ≤ X.sqrt.primeCounting :=
    (extraAt_card_le hP).trans (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hPX))
  change A.holes.card ≤ B.holes.card at record
  apply record.not_gt
  by_cases two : ell = 2
  · subst ell
    apply parity_record_excluded A B _ _ hq hp _ (by omega)
    · exact hQ.eq_two_or_odd.resolve_left (by omega)
    · exact hP.eq_two_or_odd.resolve_left (by omega)
    · simpa [A,B,quetCheckpoint] using drift
  · apply odd_record_excluded A B lp two hQP.le hq hp _ (by omega)
    simpa [two,A,B,quetCheckpoint] using drift

private theorem sparse_range_bound {S : Finset ℕ} {m P d : ℕ} (hd : 6 ≤ d)
    (bounds : ∀ x ∈ S, m ≤ x ∧ x ≤ P ∧ d ∣ x) : S.card ≤ (P-m)/6+2 := by
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have le := (bounds w hw).1.trans (bounds w hw).2.1
  have dpos : 0 < d := by omega
  have inj : Set.InjOn (fun x => x/d) (↑S : Set ℕ) := by
    intro x hx y hy eq
    have ex := Nat.div_mul_cancel (bounds x hx).2.2
    have ey := Nat.div_mul_cancel (bounds y hy).2.2
    dsimp at eq
    rw [eq,ey] at ex
    exact ex.symm
  have incl : S.image (fun x => x/d) ⊆ Finset.Icc (m/d) (P/d) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (bounds x hx).1,
      Nat.div_le_div_right (bounds x hx).2.1⟩
  have card := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,Nat.card_Icc] at card
  have div := Nat.add_div_le_div_add_div_add_one m (P-m) d
  rw [show m+(P-m)=P by omega] at div
  have hm : (P-m)/d ≤ (P-m)/6 := Nat.div_le_div_left hd (by decide)
  omega

/-- Finite H ≤ D/6 + O(L) on the actual Quet holes, whenever Q meets
the two numerically stated window conditions. m is any lower bound for
the holes at P, including the mex before P. -/
theorem actual_record_card_bound {X Q P m : ℕ} (hQ : Q.Prime) (hP : P.Prime)
    (oddQ : 2 < Q) (hQP : Q < P) (hPX : P ≤ X)
    (record : (holesAt Q).card ≤ (holesAt P).card)
    (halfPrimes : (Q/2).primeCounting + 2 + 2 * X.sqrt.primeCounting < (P/2).primeCounting)
    (width : 3 * ((P/2).primeCounting - (Q/2).primeCounting + 2 * X.sqrt.primeCounting + 7) < P-Q)
    (least : ∀ x ∈ holesAt P, m ≤ x) :
    (holesAt P).card ≤ (P-m)/6 + 2 + (P-Q) := by
  let S := persistentHoles Q P
  have hb : S.card ≤ (P-m)/6 + 2 := by
    by_cases nonempty : S.Nonempty
    · apply sparse_range_bound (record_persistent_gcd hQ hP oddQ hQP hPX record halfPrimes width nonempty)
      intro s hs
      have h := (Finset.mem_filter.mp hs).1
      exact ⟨least _ h,(Finset.mem_Ioc.mp (Finset.mem_sdiff.mp h).1).2,Finset.gcd_dvd hs⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  have incl : holesAt P \ S ⊆ Finset.Ioc Q P := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    have hgt : Q < x := by
      by_contra! le
      exact hn (Finset.mem_filter.mpr ⟨hx,le⟩)
    exact Finset.mem_Ioc.mpr ⟨hgt,(Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hx).1).2⟩
  have H := Finset.card_le_card incl
  have sub : S ⊆ holesAt P := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub,Nat.card_Ioc] at H
  omega

#print axioms actual_signed_drift
#print axioms actual_record_card_bound

end Quet
