import SuiteQuet
import ControleRetard
import PremiersQuet
import RangQuet
import ExcursionsQuet

namespace Quet.Delay
open Finset
open OMA.S_oeis_a127202

/-- Instantiation on the official recursive A127202. Only the size/shape
of the observed window remains as input. This theorem applies to every
finite window, regardless of whether its endpoints involve primes. -/
theorem official_interval_upper (l u h W : ℕ) (hl : 2 ≤ l) (hlu : l < u)
    (first : a l < h)
    (width : ∀ j ∈ Ico l u, a j < h → h - a j ≤ W)
    (pending : ∀ j, 1 ≤ j → j < u → a j ≠ h) :
    ((Ico l u).filter fun m => h < a m).card ≤
      3 * ((Ico l u).filter fun m => a m < h).card + W/4 := by
  apply interval_upper a l u h W OMA.supporting_positivity.1 Quet.a_injective.injOn
    _ _ hl hlu first width (by omega) pending
  · intro n hn s hs hlt hfree
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    dsimp
    by_contra hne
    have eligible : 0 < s ∧ (∀ j, 1 ≤ j → j ≤ k+2 → a j ≠ s) ∧
        Nat.gcd s (a (k+2)) ≠ Nat.gcd (a (k+2)) (a (k+1)) := by
      refine ⟨hs, hfree, ?_⟩
      simpa [Nat.gcd_comm, show k+2-1=k+1 by omega] using hne
    have := (Quet.greedy k).2 eligible
    exact (Nat.not_le_of_gt hlt) this
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have hc := (Quet.greedy k).1.2.2
    simpa [show k+2-1=k+1 by omega, Nat.gcd_comm] using hc

#print axioms official_interval_upper

end Quet.Delay

namespace Quet
open Finset OMA.S_oeis_a127202

private theorem available (t : ℕ) : ∃ x : ℕ, 0 < x ∧ x ∉ seenThrough t := by
  use (seenThrough t).sup id + 1
  refine ⟨by omega, ?_⟩
  intro hm
  have hh := Finset.le_sup (f := id) hm
  dsimp only [id_eq] at hh
  omega

/-- Smallest positive integer still missing immediately before x appears. -/
noncomputable def mexAt (x : ℕ) : ℕ := Nat.find (available (rank x - 1))

theorem mexAt_spec (x : ℕ) : 0 < mexAt x ∧ mexAt x ∉ seenThrough (rank x - 1) :=
  Nat.find_spec (available (rank x - 1))

theorem mexAt_le_missing {x y : ℕ} (hy : 0 < y) (hm : y ∉ seenThrough (rank x - 1)) :
    mexAt x ≤ y := Nat.find_min' _ ⟨hy,hm⟩

theorem mexAt_le_self {x : ℕ} (hx : 0 < x) : mexAt x ≤ x := by
  apply mexAt_le_missing hx
  intro hm
  obtain ⟨j, _, hj, hval⟩ := mem_seenThrough.mp hm
  have he := a_injective (hval.trans (a_rank x).symm)
  have := rank_pos hx
  omega

noncomputable def highCount (q p : ℕ) : ℕ :=
  ((Ioc (rank q) (rank p)).filter fun n => mexAt p < a n).card

/-- The upper count for the actual two-prime window, with both endpoints
and the width expressed using the actual inverse, mex and observed values. -/
theorem prime_window_upper {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h₃ : 2 < q) (hmq : mexAt p < q) (hqp : q < p)
    (order : rank q < rank p) :
    highCount q p ≤ 1 + 3 * (holesAt q).card + (mexAt p - mexAt q) / 4 := by
  let r := rank q
  let t := rank p
  let h := mexAt p
  have rq : a r = q := a_rank q
  have tp : a t = p := a_rank p
  have hr : 2 ≤ r := by
    have := rank_pos hq.pos
    by_contra! hl
    have er : r = 1 := by dsimp [r] at *; omega
    rw [er] at rq
    change 1 = q at rq
    omega
  have hrt : r < t := order
  have hpos : 0 < h := (mexAt_spec p).1
  have pending (j : ℕ) (hj : 1 ≤ j) (hjt : j < t+1) : a j ≠ h := by
    intro he
    by_cases ht : j = t
    · subst j
      rw [tp] at he
      change p = mexAt p at he
      omega
    · apply (mexAt_spec p).2
      exact mem_seenThrough.mpr ⟨j,hj,by change j ≤ t-1; omega,he⟩
  have dbl : a (r+1) = 2*q := prime_followed_by_double hq rq
  have second : r+2 ≤ t := by
    by_contra! hlt
    have he : t = r+1 := by omega
    rw [he,dbl] at tp
    have hdiv : q ∣ p := tp ▸ dvd_mul_left q 2
    rcases (Nat.dvd_prime hp).mp hdiv with bad | bad <;> omega
  have before (j : ℕ) (hj : r+2 ≤ j) : a j ∉ seenThrough r := by
    intro ha
    obtain ⟨k,_,hk,he⟩ := mem_seenThrough.mp ha
    have := a_injective he
    omega
  have width (j : ℕ) (hj : j ∈ Ico (r+2) (t+1)) (_ : a j < h) :
      h - a j ≤ h - mexAt q := by
    have hn := (mem_Ico.mp hj).1
    have fresh := before j hn
    have lb := mexAt_le_missing (x := q) (OMA.supporting_positivity.1 j (by omega))
      (fun hm => fresh (seenThrough_mono (Nat.sub_le _ _) hm))
    omega
  have next : a (r+2) ≤ h := by
    let k := r-1
    have ek : k+2 = r+1 := by dsimp [k]; omega
    have ef : k+1 = r := by dsimp [k]; omega
    have en : k+3 = r+2 := by dsimp [k]; omega
    have rule := greedy k
    rw [ek, ef, en, dbl, rq] at rule
    apply rule.2
    refine ⟨hpos, fun j hj hu => pending j hj (by omega), ?_⟩
    rw [Nat.gcd_mul_left_left]
    have hg := Nat.gcd_le_left (2*q) hpos
    change mexAt p < q at hmq
    change Nat.gcd h (2*q) ≠ q
    change h < q at hmq
    omega
  have first : a (r+2) < h := lt_of_le_of_ne next (pending (r+2) (by omega) (by omega))
  have hi := Delay.official_interval_upper (r+2) (t+1) h (h-mexAt q)
    (by omega) (by omega) first width pending
  have loCount : ((Ico (r+2) (t+1)).filter fun j => a j < h).card ≤ (holesAt q).card := by
    apply card_le_card_of_injOn a
    · intro j hj
      obtain ⟨htime,hsmall⟩ := mem_filter.mp hj
      have lowtime := (mem_Ico.mp htime).1
      have pos := OMA.supporting_positivity.1 j (by omega)
      change a j < h at hsmall
      change h < q at hmq
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pos,by omega⟩,before j lowtime⟩
    · exact a_injective.injOn
  have cover : Ioc r t ⊆ {r+1} ∪ Ico (r+2) (t+1) := by
    intro j hj
    have hj' := mem_Ioc.mp hj
    simp only [mem_union,mem_singleton,mem_Ico]
    omega
  have card := card_le_card (Finset.filter_subset_filter (p := fun j => h < a j) cover)
  rw [filter_union] at card
  have hr' := card_union_le (({r+1} : Finset ℕ).filter fun j => h < a j)
    ((Ico (r+2) (t+1)).filter fun j => h < a j)
  have one := card_le_card (filter_subset (fun j => h < a j) ({r+1} : Finset ℕ))
  simp only [card_singleton] at one
  change ((Ioc r t).filter fun j => h < a j).card ≤ _
  change _ ≤ 1 + 3 * (holesAt q).card + (h-mexAt q)/4
  omega

theorem prime_interval_card {q p : ℕ} (hqp : q ≤ p) :
    ((Ioc q p).filter Nat.Prime).card = p.primeCounting - q.primeCounting := by
  have eqv : (Ioc q p).filter Nat.Prime = p.primesLE \ q.primesLE := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases h : k.Prime
    · simp [h]
      omega
    · simp [h]
  rw [eqv, card_sdiff_of_subset (Nat.primesLE_mono hqp)]
  simp

/-- Lower count (7), before substitution of the numerical estimates on the
holes and ordinary excursions. This is an exact finite inequality. -/
theorem prime_window_lower {p q : ℕ} (hmq : mexAt p ≤ q) (hqp : q ≤ p) :
    p - q ≤ highCount q p + (holesAt p).card + (extraAt q).card +
      ((p/2).primeCounting - (q/2).primeCounting) := by
  let A := (Ioc (rank q) (rank p)).filter fun n => mexAt p < a n
  let B := (Ioc (q/2) (p/2)).filter Nat.Prime
  let C := B.image fun s => 2*s
  have cover : Ioc q p ⊆ ((A.image a ∪ holesAt p) ∪ extraAt q) ∪ C := by
    intro x hx
    obtain ⟨hqx,hxp⟩ := mem_Ioc.mp hx
    by_cases hp : x ∈ seenThrough (rank p)
    · by_cases hq : x ∈ seenThrough (rank q)
      · by_cases hd : x ∈ bigDoubles q
        · obtain ⟨j,hj,he⟩ := mem_image.mp hd
          obtain ⟨hI,hprime⟩ := mem_filter.mp hj
          obtain ⟨hl,_⟩ := mem_Ioc.mp hI
          apply mem_union_right
          apply mem_image.mpr
          refine ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,?_⟩,hprime⟩,he⟩
          omega
        · apply mem_union_left
          apply mem_union_right
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq,fun hw => (by
            obtain ⟨_,h₁⟩ := mem_Ioc.mp hw
            omega)⟩,hd⟩
      · obtain ⟨j,hj,ht,he⟩ := mem_seenThrough.mp hp
        have hl : rank q < j := by
          by_contra! hh
          exact hq (mem_seenThrough.mpr ⟨j,hj,hh,he⟩)
        apply mem_union_left
        apply mem_union_left
        apply mem_union_left
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,ht⟩,he ▸ hmq.trans_lt hqx⟩,he⟩
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,hxp⟩,hp⟩
  have h₁ := card_le_card cover
  have h₂ := card_union_le ((A.image a ∪ holesAt p) ∪ extraAt q) C
  have h₃ := card_union_le (A.image a ∪ holesAt p) (extraAt q)
  have h₄ := card_union_le (A.image a) (holesAt p)
  have ha : (A.image a).card ≤ A.card := card_image_le
  have hb : C.card ≤ B.card := card_image_le
  have hc : B.card = (p/2).primeCounting - (q/2).primeCounting :=
    prime_interval_card (Nat.div_le_div_right hqp)
  rw [Nat.card_Ioc] at h₁
  change _ ≤ A.card + _ + _ + _
  omega

#print axioms prime_window_upper
#print axioms prime_window_lower

private theorem sieve_totient :
    Nat.totient 223092870 = 36495360 := by
  change (23*(19*(17*(13*(11*(7*(5*(3*2)))))))).totient = _
  repeat rw [Nat.totient_mul_of_prime_of_not_dvd (by decide) (by decide)]
  decide

/-- An elementary fixed-modulus sieve with slope 0.082, strictly less than
the 1/12 slack in the contradiction. Its additive constant is uniform. -/
theorem sieve_half_interval {p q : ℕ} (hqp : q ≤ p) :
    1000 * ((p/2).primeCounting - (q/2).primeCounting) ≤
      82 * (p-q) + 259588230082 := by
  let x := q/2
  let n := p/2 - x
  let M := 223092870
  have hin : x+n = p/2 := by dsimp [x,n]; omega
  have hs := Nat.primeCounting_add_le (a := M) (k := x+M) (by decide)
    (Nat.le_add_left M x) n
  have hshift : (x+M).primeCounting - x.primeCounting ≤ M := by
    rw [← prime_interval_card (Nat.le_add_right x M)]
    have hh := card_le_card (filter_subset Nat.Prime (Ioc x (x+M)))
    simpa using hh
  have hmono := Nat.monotone_primeCounting (show x+n ≤ x+M+n by omega)
  have hbase := Nat.monotone_primeCounting (Nat.le_add_right x M)
  have hdiv := Nat.div_mul_le_self n M
  have hhalf : 2*n ≤ p-q+1 := by dsimp [n,x]; omega
  dsimp only [M] at hs hshift hdiv hmono hbase
  rw [sieve_totient] at hs
  change 1000 * ((p/2).primeCounting - x.primeCounting) ≤ _
  rw [hin] at hmono
  omega

#print axioms sieve_half_interval

/-- Finite record inequality after eliminating N and the prime-count
increment. Here K is the additive error in the hole estimate (6).
The global record only enters via the previous-delay and hole hypotheses. -/
theorem record_bridge {q p D K : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h₃ : 2 < q) (hmq : mexAt p < q) (hqp : q < p)
    (order : rank q < rank p) (record : D = p-mexAt p)
    (previous : q - mexAt q ≤ D)
    (hqholes : (holesAt q).card ≤ D/6 + K)
    (hpholes : (holesAt p).card ≤ D/6 + K) :
    D ≤ 918 * (q-mexAt p) + 4000*K + 1000*q.sqrt.primeCounting + 259588231082 := by
  have top := prime_window_upper hq hp h₃ hmq hqp order
  have bot := prime_window_lower hmq.le hqp.le
  have ex := extraAt_card_le hq
  have sv := sieve_half_interval hqp.le
  omega

#print axioms record_bridge

end Quet
