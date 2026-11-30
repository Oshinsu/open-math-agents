import DistributionQuet
import RetardGlobal

namespace Quet

open Filter Asymptotics
open scoped Topology Asymptotics

private theorem even_part_equivalent :
    (fun p : ℕ => 2 * ((p/2 : ℕ) : ℝ)) ~[atTop] (fun p : ℕ => (p:ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  have h := (isLittleO_const_id_atTop (1:ℝ)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop)
  filter_upwards [isLittleO_iff.mp h hε] with p hp
  change |2*((p/2:ℕ):ℝ) - p| ≤ ε*|(p:ℝ)|
  change |(1:ℝ)| ≤ ε*|(p:ℝ)| at hp
  have hlo : 2*((p/2:ℕ):ℝ) ≤ p := by exact_mod_cast (show 2*(p/2) ≤ p by omega)
  have hhi : (p:ℝ) ≤ 2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast (show p ≤ 2*(p/2)+1 by omega)
  rw [abs_of_nonpos (by linarith)]; rw [abs_one] at hp
  linarith

private theorem pi_even_remainder (p : ℕ) :
    (2*(p/2)).primeCounting ≤ p.primeCounting ∧
    p.primeCounting ≤ (2*(p/2)).primeCounting+1 := by
  constructor
  · exact Nat.monotone_primeCounting (by omega)
  · let k := 2*(p/2)
    apply (Nat.monotone_primeCounting (show p ≤ k+1 by dsimp [k]; omega)).trans
    change Nat.count Nat.Prime ((k+1)+1) ≤ Nat.count Nat.Prime (k+1)+1
    rw [Nat.count_succ]; split <;> omega

theorem prime_count_eps (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
    |(p.primeCounting:ℝ)-(p/2).primeCounting-scale p/2| ≤ ε*scale p := by
  let E (p : ℕ) : ℝ := 2*((p/2:ℕ):ℝ)
  have Eeq := even_part_equivalent
  have sc : (fun p => scale (E p)) ~[atTop] (fun p : ℕ => scale p) :=
    Eeq.div (Eeq.log tendsto_natCast_atTop_atTop)
  have half : Tendsto (fun p : ℕ => p/2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2*b,fun n hn => by omega⟩
  have dc : (fun p : ℕ => ((dyadicPrimes (p/2)).card:ℝ)) ~[atTop]
      (fun p : ℕ => scale (E p)/2) := by
    apply isEquivalent_of_tendsto_one
    refine (dyadic_ratio.comp half).congr' (Eventually.of_forall fun p => ?_)
    change _ = _ / (scale (E p)/2)
    dsimp [scale,E,Function.comp_def]
    ring
  have sc2 : (fun p => scale (E p)/2) ~[atTop] (fun p : ℕ => scale p/2) :=
    sc.div (IsEquivalent.refl (u := fun _ : ℕ => (2:ℝ)))
  have dyErr := isLittleO_iff.mp (dc.trans sc2).isLittleO hε
  have logErr := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop))
  filter_upwards [dyErr,isLittleO_iff.mp logErr (show 0 < ε/2 by linarith),
    eventually_ge_atTop 2] with p derr logerr hp
  intro _
  have p2 : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have lp := Real.log_pos p2
  have sp : 0 < scale p := div_pos (by positivity) lp
  change |((dyadicPrimes (p/2)).card:ℝ)-scale p/2| ≤ ε*|scale p/2| at derr
  rw [abs_of_pos (by positivity : 0 < scale (p:ℝ)/2)] at derr
  change |Real.log (p:ℝ)| ≤ ε/2*|(p:ℝ)| at logerr
  rw [abs_of_pos lp,abs_of_nonneg (by positivity)] at logerr
  have unit : 1 ≤ ε/2 * scale p := by
    rw [scale,←mul_div_assoc,le_div_iff₀ lp]; linarith
  have card : ((dyadicPrimes (p/2)).card:ℝ) + (p/2).primeCounting =
      (2*(p/2)).primeCounting := by exact_mod_cast dyadicPrimeCount (p/2)
  obtain ⟨hlo,hhi⟩ := pi_even_remainder p
  have lo : ((2*(p/2)).primeCounting:ℝ) ≤ p.primeCounting := by exact_mod_cast hlo
  have hi : (p.primeCounting:ℝ) ≤ (2*(p/2)).primeCounting+1 := by exact_mod_cast hhi
  obtain ⟨L,U⟩ := abs_le.mp derr
  apply abs_le.mpr; constructor <;> linarith

theorem following_gap_eps_of_bounds (windows : PrimeWindows) (next : ℕ → ℕ)
    (gt : ∀ p, p < next p) (least : ∀ {p q}, q.Prime → p < q → next p ≤ q)
    (twice : ∀ {p}, 0 < p → next p ≤ 2*p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (next p:ℝ)-p ≤ ε*scale p := by
  obtain ⟨C,hC,hw⟩ := windows
  have tn : Tendsto next atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun n hn => hn.trans (gt n).le⟩
  have tl : Tendsto (fun p : ℕ => Real.log (p:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tn.eventually hw,tl.eventually_ge_atTop (2*C/ε),
    eventually_ge_atTop 2] with p hw hlarge hp
  intro _
  obtain ⟨q,hq,_,hqnext,dist,_,_⟩ := hw
  have qp : q ≤ p := by by_contra! H; exact (not_le_of_gt hqnext) (least hq H)
  rw [Nat.cast_sub hqnext.le] at dist
  have plong : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have pne : (p:ℝ) ≤ next p := by exact_mod_cast (gt p).le
  have qle : (q:ℝ) ≤ p := by exact_mod_cast qp
  have ple : (next p : ℝ) ≤ 2*p := by exact_mod_cast twice (show 0 < p by omega)
  have lp := Real.log_pos plong
  have logle := Real.log_le_log (by linarith : 0 < (p:ℝ)) pne
  have sqle : Real.log (p:ℝ)^2 ≤ Real.log (next p:ℝ)^2 := by nlinarith
  have hsize : 2*C ≤ ε*Real.log (p:ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hε).mp hlarge
  calc
    (next p:ℝ)-p ≤ (next p:ℝ)-q := by linarith
    _ ≤ C*((next p:ℝ)/Real.log (next p:ℝ)^2) := dist
    _ ≤ C*((2*p)/Real.log (p:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ple (by positivity) sqle) hC.le
    _ = (2*C)*((p:ℝ)/Real.log (p:ℝ)^2) := by ring
    _ ≤ (ε*Real.log p)*((p:ℝ)/Real.log (p:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = ε*scale p := by unfold scale; field_simp [lp.ne']

#print axioms prime_count_eps
#print axioms following_gap_eps_of_bounds

end Quet
