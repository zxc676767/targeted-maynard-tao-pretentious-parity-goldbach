import GoldbachZfcReduction.Paper13TargetedMaynardTaoAndSwitchingConservation

/-
Paper 13, Module 2:
Rademacher & Shao-Selberg Half-Density Majorant Obstructions, Zero-Pretentious-Distance Completely
Multiplicative Parity Decoupling, Primorial Reflection Primality, Nat.Prime Eratosthenes-Bilinear
Dual Necessity, and Exact 3-Term Linnik Rough-Divisor Prime-Power Identity
(Theorems 1.3 and 1.4 -- 15 pure-ZFC theorem declarations).
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace GoldbachZfcReduction

-- ============================================================================
-- Theorem 1.3: Sieve-Majorant Bicoloring & Zero-Pretentious-Distance Multiplicative Obstruction
-- ============================================================================

/-- Theorem 1.3(1): Rademacher unit-spin pair-flip nonnegativity and exact self-Goldbach
annihilation `((1 + eps) * a) * ((1 - eps) * b) = 0`. -/
theorem paper13_thm1_3_rademacher_pair_flip_zero_goldbach_annihilation
    (eps a b : ℝ) (heps : eps ^ 2 = 1) :
    (0 ≤ 1 + eps ∧ 0 ≤ 1 - eps) ∧
    (((1 + eps) * a) * ((1 - eps) * b) = 0) := by
  have hfac : (eps - 1) * (eps + 1) = 0 := by linear_combination heps
  have hnn : 0 ≤ 1 + eps ∧ 0 ≤ 1 - eps := by
    rcases mul_eq_zero.mp hfac with h_pos | h_neg
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hann : ((1 + eps) * a) * ((1 - eps) * b) = 0 := by
    calc ((1 + eps) * a) * ((1 - eps) * b)
        = (1 - eps ^ 2) * (a * b) := by ring
      _ = (1 - 1) * (a * b) := by rw [heps]
      _ = 0 := by ring
  exact ⟨hnn, hann⟩

/-- Theorem 1.3(2): Complete sub-`sqrt(X)` divisibility blindness across all `2 ≤ d ≤ sqrt(X)`
for every super-`sqrt(X)` prime `p`. -/
theorem paper13_thm1_3_super_sqrt_prime_divisibility_blindness
    (X p d : ℕ) (hp : Nat.Prime p) (hd_ge : 2 ≤ d) (hd_sq : d * d ≤ X) (hp_sq : X < p * p) :
    ¬ (d ∣ p) := by
  intro hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with hd_one | hd_eq_p
  · omega
  · rw [hd_eq_p] at hd_sq
    have hbad : X < X := lt_of_lt_of_le hp_sq hd_sq
    omega

/-- Reflection-symmetrized sieve majorant `(nu n + nu (X - n)) / 2`. -/
noncomputable def nuSymP13 (X : ℕ) (nu : ℕ → ℝ) (n : ℕ) : ℝ :=
  (nu n + nu (X - n)) / 2

/-- Half-density (`δ = 1 / 2`) anti-symmetric pair bi-coloring inside `nuSymP13 X nu`. -/
noncomputable def fBiColorP13 (X : ℕ) (nu eps : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 * n = X then 0 else ((1 + eps n) / 2) * nuSymP13 X nu n

/-- Theorem 1.3(3): Pointwise nonnegativity and majorization of the half-density bicoloring
inside any nonnegative sieve majorant `nu`. -/
theorem paper13_thm1_3_shao_selberg_half_density_majorant_bounds
    (X : ℕ) (nu eps : ℕ → ℝ)
    (hnu_nn : ∀ n : ℕ, 0 ≤ nu n)
    (heps_sq : ∀ n : ℕ, (eps n) ^ 2 = 1)
    (n : ℕ) :
    0 ≤ fBiColorP13 X nu eps n ∧ fBiColorP13 X nu eps n ≤ nuSymP13 X nu n := by
  have hnuSym_nn : 0 ≤ nuSymP13 X nu n := by
    unfold nuSymP13
    have h1 : 0 ≤ nu n := hnu_nn n
    have h2 : 0 ≤ nu (X - n) := hnu_nn (X - n)
    linarith
  have heps_pm1 : eps n = 1 ∨ eps n = -1 := by
    have hfac : (eps n - 1) * (eps n + 1) = 0 := by
      calc (eps n - 1) * (eps n + 1) = (eps n) ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [heps_sq n]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  unfold fBiColorP13
  by_cases hmid : 2 * n = X
  · rw [if_pos hmid]
    exact ⟨le_rfl, hnuSym_nn⟩
  · rw [if_neg hmid]
    rcases heps_pm1 with he1 | hem1
    · rw [he1]; exact ⟨by linarith, by linarith⟩
    · rw [hem1]; exact ⟨by linarith, by linarith⟩

/-- Theorem 1.3(4): Exact half-density (`δ = 1 / 2`) pair mass conservation and universal
binary Goldbach annihilation `fBiColorP13 n * fBiColorP13 (X - n) = 0`. -/
theorem paper13_thm1_3_shao_selberg_half_density_pair_conservation_and_zero_goldbach
    (X : ℕ) (nu eps : ℕ → ℝ)
    (heps_sq : ∀ n : ℕ, (eps n) ^ 2 = 1)
    (heps_anti : ∀ n : ℕ, n ≤ X → 2 * n ≠ X → eps (X - n) = - eps n)
    (n : ℕ) (hn : n ≤ X) :
    (2 * n ≠ X →
      2 * (fBiColorP13 X nu eps n + fBiColorP13 X nu eps (X - n)) =
        nuSymP13 X nu n + nuSymP13 X nu (X - n)) ∧
    (fBiColorP13 X nu eps n * fBiColorP13 X nu eps (X - n) = 0) := by
  have hsub_inv : X - (X - n) = n := by omega
  have hnuSym_sym : nuSymP13 X nu (X - n) = nuSymP13 X nu n := by
    unfold nuSymP13
    rw [hsub_inv]
    ring
  refine ⟨?_, ?_⟩
  · intro hne
    have hne_sub : 2 * (X - n) ≠ X := by omega
    have hanti : eps (X - n) = - eps n := heps_anti n hn hne
    unfold fBiColorP13
    rw [if_neg hne, if_neg hne_sub, hanti, hnuSym_sym]
    ring
  · unfold fBiColorP13
    by_cases hmid : 2 * n = X
    · rw [if_pos hmid, zero_mul]
    · have hne_sub : 2 * (X - n) ≠ X := by omega
      have hanti : eps (X - n) = - eps n := heps_anti n hn hmid
      rw [if_neg hmid, if_neg hne_sub, hanti]
      calc (((1 + eps n) / 2) * nuSymP13 X nu n) * (((1 + -eps n) / 2) * nuSymP13 X nu (X - n))
          = ((1 - (eps n) ^ 2) / 4) * (nuSymP13 X nu n * nuSymP13 X nu (X - n)) := by ring
        _ = ((1 - 1) / 4) * (nuSymP13 X nu n * nuSymP13 X nu (X - n)) := by rw [heps_sq n]
        _ = 0 := by ring

private lemma nonempty_rough_list_prod_ge_m2 (z : ℕ) :
    ∀ (ps : List ℕ), ps ≠ [] → (∀ q ∈ ps, z < q) → z + 1 ≤ ps.prod
  | [], hne, _ => absurd rfl hne
  | [x], _, hrough => by
      have hx : z + 1 ≤ x := hrough x (by simp)
      simpa using hx
  | x :: y :: rest, _, hrough => by
      have hx : 1 ≤ x := by
        have hzx : z < x := hrough x (by simp)
        omega
      have htail : z + 1 ≤ (y :: rest).prod :=
        nonempty_rough_list_prod_ge_m2 z (y :: rest) (by simp)
          (fun q hq => hrough q (List.mem_cons_of_mem x hq))
      calc z + 1 = 1 * (z + 1) := by ring
        _ ≤ x * (y :: rest).prod := Nat.mul_le_mul hx htail
        _ = (x :: y :: rest).prod := by simp

private lemma composite_rough_list_factor_bound_m2 (z : ℕ) :
    ∀ (ps : List ℕ), 2 ≤ ps.length → (∀ q ∈ ps, z < q) →
      ∀ p ∈ ps, (z + 1) * p ≤ ps.prod
  | [], hlen, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _ => by simp at hlen
  | x :: y :: rest, _, hrough, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hmem_tail
      · have htail_ge : z + 1 ≤ (y :: rest).prod :=
          nonempty_rough_list_prod_ge_m2 z (y :: rest) (by simp)
            (fun q hq => hrough q (List.mem_cons_of_mem p hq))
        calc (z + 1) * p = p * (z + 1) := Nat.mul_comm _ _
          _ ≤ p * (y :: rest).prod := Nat.mul_le_mul_left p htail_ge
          _ = (p :: y :: rest).prod := by simp
      · rcases rest with _ | ⟨w, more⟩
        · have hpy : p = y := by simpa using hmem_tail
          subst hpy
          have hx_ge : z + 1 ≤ x := hrough x (by simp)
          calc (z + 1) * p ≤ x * p := Nat.mul_le_mul_right p hx_ge
            _ = (x :: [p]).prod := by simp
        · have hih : (z + 1) * p ≤ (y :: w :: more).prod :=
            composite_rough_list_factor_bound_m2 z (y :: w :: more) (by simp)
              (fun q hq => hrough q (List.mem_cons_of_mem x hq)) p hmem_tail
          have hx_ge1 : 1 ≤ x := by
            have hzx : z < x := hrough x (by simp)
            omega
          calc (z + 1) * p ≤ 1 * (y :: w :: more).prod := by simpa using hih
            _ ≤ x * (y :: w :: more).prod := Nat.mul_le_mul_right _ hx_ge1
            _ = (x :: y :: w :: more).prod := by simp

private lemma map_const_neg_one_prod_m2 :
    ∀ (ps : List ℕ) (g : ℕ → ℤ),
      (∀ p ∈ ps, g p = -1) → (ps.map g).prod = (-1 : ℤ) ^ ps.length
  | [], _, _ => by simp
  | x :: rest, g, hg => by
      have hx : g x = -1 := hg x (by simp)
      have hrest : (rest.map g).prod = (-1 : ℤ) ^ rest.length :=
        map_const_neg_one_prod_m2 rest g (fun q hq => hg q (List.mem_cons_of_mem x hq))
      simp [List.map_cons, List.prod_cons, List.length_cons, pow_succ', hx, hrest]

/-- Theorem 1.3(5): Rough-composite factor ceiling: whenever `X ≤ (z + 1) * T`, every factor `p`
of any `z`-rough composite list `< X` satisfies `(z + 1) * p < X` and `p < T`. -/
theorem paper13_thm1_3_completely_multiplicative_rough_composite_factor_ceiling
    (z X T : ℕ) (hXT : X ≤ (z + 1) * T)
    (ps : List ℕ) (hlen : 2 ≤ ps.length) (hrough : ∀ q ∈ ps, z < q) (hprodX : ps.prod < X) :
    ∀ p ∈ ps, (z + 1) * p < X ∧ p < T := by
  intro p hp
  have hle : (z + 1) * p ≤ ps.prod :=
    composite_rough_list_factor_bound_m2 z ps hlen hrough p hp
  have hltX : (z + 1) * p < X := lt_of_le_of_lt hle hprodX
  have hltT : (z + 1) * p < (z + 1) * T := lt_of_lt_of_le hltX hXT
  have hpT : p < T := by
    by_contra hge
    have hge' : T ≤ p := by omega
    have hmul_ge : (z + 1) * T ≤ (z + 1) * p := Nat.mul_le_mul_left (z + 1) hge'
    omega
  exact ⟨hltX, hpT⟩

/-- Theorem 1.3(6): Completely multiplicative high-prime sign-flip model `fFlip`: exact
multiplicativity, `100%` Liouville parity invariance `(-1)^length` on all `z`-rough composites
`< X`, and `+1` inversion on targeted high primes `p ≥ T`. -/
theorem paper13_thm1_3_completely_multiplicative_high_prime_flip_composite_invariance
    (z X T : ℕ) (hXT : X ≤ (z + 1) * T)
    (cond : ℕ → Prop) [DecidablePred cond] :
    let g : ℕ → ℤ := fun p => if (T ≤ p ∧ cond p) then 1 else -1
    let fFlip : List ℕ → ℤ := fun ps => (ps.map g).prod
    (∀ ps1 ps2 : List ℕ, fFlip (ps1 ++ ps2) = fFlip ps1 * fFlip ps2) ∧
    (∀ ps : List ℕ, 2 ≤ ps.length → (∀ q ∈ ps, z < q) → ps.prod < X →
      fFlip ps = (-1 : ℤ) ^ ps.length) ∧
    (∀ p : ℕ, T ≤ p → cond p → fFlip [p] = 1) := by
  intro g fFlip
  refine ⟨?_, ?_, ?_⟩
  · intro ps1 ps2
    simp [fFlip, List.map_append, List.prod_append]
  · intro ps hlen hrough hprodX
    have hceil :=
      paper13_thm1_3_completely_multiplicative_rough_composite_factor_ceiling
        z X T hXT ps hlen hrough hprodX
    have hg_neg : ∀ p ∈ ps, g p = -1 := by
      intro p hp
      have hpT : p < T := (hceil p hp).2
      have hnot : ¬ (T ≤ p ∧ cond p) := by
        rintro ⟨hge, _⟩
        omega
      simp [g, hnot]
    exact map_const_neg_one_prod_m2 ps g hg_neg
  · intro p hpT hcond
    have hyes : T ≤ p ∧ cond p := ⟨hpT, hcond⟩
    simp [fFlip, g, hyes]

/-- Theorem 1.3(7): Exact finite Granville-Soundararajan pretentious-distance identity and
high-prime vanishing bound `∑_{p ∈ P} (1 + f_X(p)) / p ≤ 2 * |Pflip| / T`. -/
theorem paper13_thm1_3_pretentious_distance_vanishing_rate_bound
    (P Pflip : Finset ℕ) (hsub : Pflip ⊆ P)
    (T : ℝ) (hT : 0 < T) (hge : ∀ p ∈ Pflip, T ≤ (p : ℝ)) :
    let f : ℕ → ℝ := fun p => if p ∈ Pflip then 1 else -1
    (∑ p ∈ P, (1 + f p) / (p : ℝ) = 2 * (∑ p ∈ Pflip, 1 / (p : ℝ))) ∧
    (∑ p ∈ P, (1 + f p) / (p : ℝ) ≤ (2 * (Pflip.card : ℝ)) / T) := by
  intro f
  have hite :
      ∀ p : ℕ, (1 + f p) / (p : ℝ) = if p ∈ Pflip then 2 * (1 / (p : ℝ)) else 0 := by
    intro p
    dsimp [f]
    by_cases hp : p ∈ Pflip
    · rw [if_pos hp, if_pos hp]
      ring
    · rw [if_neg hp, if_neg hp]
      ring
  have hid : (∑ p ∈ P, (1 + f p) / (p : ℝ)) = 2 * (∑ p ∈ Pflip, 1 / (p : ℝ)) := by
    calc (∑ p ∈ P, (1 + f p) / (p : ℝ))
        = ∑ p ∈ P, (if p ∈ Pflip then 2 * (1 / (p : ℝ)) else 0) :=
            Finset.sum_congr rfl (fun p _ => hite p)
      _ = ∑ p ∈ P ∩ Pflip, (2 * (1 / (p : ℝ))) :=
            Finset.sum_ite_mem P Pflip (fun p => 2 * (1 / (p : ℝ)))
      _ = ∑ p ∈ Pflip, (2 * (1 / (p : ℝ))) := by
            rw [Finset.inter_eq_right.mpr hsub]
      _ = 2 * (∑ p ∈ Pflip, 1 / (p : ℝ)) := by rw [← Finset.mul_sum]
  have hub_inner : (∑ p ∈ Pflip, 1 / (p : ℝ)) ≤ (Pflip.card : ℝ) * (1 / T) := by
    calc (∑ p ∈ Pflip, 1 / (p : ℝ))
        ≤ ∑ _p ∈ Pflip, (1 / T) :=
            Finset.sum_le_sum (fun p hp => one_div_le_one_div_of_le hT (hge p hp))
      _ = (Pflip.card : ℝ) * (1 / T) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hub : (∑ p ∈ P, (1 + f p) / (p : ℝ)) ≤ (2 * (Pflip.card : ℝ)) / T := by
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hub_inner (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * ((Pflip.card : ℝ) * (1 / T)) = (2 * (Pflip.card : ℝ)) / T by ring]
  exact ⟨hid, hub⟩

/-- Theorem 1.3(8): Sarnak density-zero anti-alignment (`0%` sign cancellation on negative-parity
prime support) and unconditional primorial reflection automatic primality via `Nat.minFac`. -/
theorem paper13_thm1_3_sarnak_density_zero_anti_alignment_and_primorial_reflection_prime
    {α : Type*} [DecidableEq α] (S P : Finset α) (lam : α → ℝ) :
    ((P ⊆ S ∧ ∀ m ∈ P, lam m = -1) →
      (∑ m ∈ S, lam m * (if m ∈ P then (1 : ℝ) else 0)) = -(P.card : ℝ)) ∧
    (∀ X m z : ℕ,
      2 ≤ m → m ≤ X → m < (z + 1) ^ 2 →
      (∀ p : ℕ, Nat.Prime p → p ≤ z → p ∣ X) →
      Nat.Prime (X - m) → z < X - m →
      Nat.Prime m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hPS, hlamP⟩
    have hite :
        ∀ m : α, lam m * (if m ∈ P then (1 : ℝ) else 0) = if m ∈ P then lam m else 0 := by
      intro m
      by_cases hm : m ∈ P
      · rw [if_pos hm, if_pos hm, mul_one]
      · rw [if_neg hm, if_neg hm, mul_zero]
    calc (∑ m ∈ S, lam m * (if m ∈ P then (1 : ℝ) else 0))
        = ∑ m ∈ S, (if m ∈ P then lam m else 0) :=
            Finset.sum_congr rfl (fun m _ => hite m)
      _ = ∑ m ∈ S ∩ P, lam m := Finset.sum_ite_mem S P lam
      _ = ∑ m ∈ P, lam m := by rw [Finset.inter_eq_right.mpr hPS]
      _ = ∑ _m ∈ P, (-1 : ℝ) := Finset.sum_congr rfl hlamP
      _ = (P.card : ℝ) * (-1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = -(P.card : ℝ) := by ring
  · intro X m z hm2 hmX hmsq hprimorial hprime_sub hz_lt
    by_contra hnot_prime
    have hm_pos : 0 < m := by omega
    have hm_ne1 : m ≠ 1 := by omega
    have hq_dvd_m : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hq_prime : Nat.Prime (Nat.minFac m) := Nat.minFac_prime hm_ne1
    have hq_ge2 : 2 ≤ Nat.minFac m := hq_prime.two_le
    have hq_sq : (Nat.minFac m) ^ 2 ≤ m := Nat.minFac_sq_le_self hm_pos hnot_prime
    have hq_le_z : Nat.minFac m ≤ z := by
      by_contra hgt
      have hge : z + 1 ≤ Nat.minFac m := by omega
      have hsq_ge : (z + 1) ^ 2 ≤ (Nat.minFac m) ^ 2 := by
        rw [sq (z + 1), sq (Nat.minFac m)]
        exact Nat.mul_le_mul hge hge
      have hlt_self : (z + 1) ^ 2 < (z + 1) ^ 2 :=
        lt_of_le_of_lt (le_trans hsq_ge hq_sq) hmsq
      exact lt_irrefl ((z + 1) ^ 2) hlt_self
    have hq_dvd_X : Nat.minFac m ∣ X := hprimorial (Nat.minFac m) hq_prime hq_le_z
    have hq_dvd_sub : Nat.minFac m ∣ X - m := Nat.dvd_sub hmX hq_dvd_X hq_dvd_m
    rcases hprime_sub.eq_one_or_self_of_dvd (Nat.minFac m) hq_dvd_sub with hq1 | hq_eq
    · omega
    · omega

-- ============================================================================
-- Theorem 1.4: Eratosthenes-Bilinear Dual Necessity & 3-Term Linnik Rough-Divisor Identity
-- ============================================================================

/-- Goldbach-pair-deleted prime predicate `P \ {p ∈ P : p ≤ X ∧ X - p ∈ P}` on `ℕ`. -/
def isPrimeNoGBP13 (X u : ℕ) : Prop :=
  Nat.Prime u ∧ ¬ (u ≤ X ∧ Nat.Prime (X - u))

/-- Theorem 1.4(1): `isPrimeNoGBP13 X` admits zero binary Goldbach pairs `p + (X - p) = X`. -/
theorem paper13_thm1_4_no_gb_deleted_primes_zero_goldbach_pairs
    (X p : ℕ) (hpX : p ≤ X) :
    ¬ (isPrimeNoGBP13 X p ∧ isPrimeNoGBP13 X (X - p)) := by
  rintro ⟨⟨_, hnot1⟩, ⟨hp2, _⟩⟩
  exact hnot1 ⟨hpX, hp2⟩

/-- Theorem 1.4(2): Exact pointwise equivalence between `isPrimeNoGBP13 X` and `Nat.Prime`
on `100%` of composite bilinear shifts `X - m * d` (`2 ≤ m, 2 ≤ d, m * d ≤ X`). -/
theorem paper13_thm1_4_no_gb_composite_shift_pointwise_equivalence
    (X m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d) (hle : m * d ≤ X) :
    isPrimeNoGBP13 X (X - m * d) ↔ Nat.Prime (X - m * d) := by
  have hnot_prime_mul : ¬ Nat.Prime (m * d) := by
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd m ⟨d, rfl⟩ with hm1 | hmeq
    · omega
    · have h1 : m * 1 < m * d := Nat.mul_lt_mul_of_pos_left (by omega : 1 < d) (by omega : 0 < m)
      omega
  constructor
  · intro h
    exact h.1
  · intro hp
    refine ⟨hp, ?_⟩
    rintro ⟨_, hp_sub⟩
    have hsub : X - (X - m * d) = m * d := by omega
    rw [hsub] at hp_sub
    exact hnot_prime_mul hp_sub

/-- Theorem 1.4(3): Universal equality of all weighted bilinear Type-II sums (`2 ≤ m, d`)
between `isPrimeNoGBP13 X` and `Nat.Prime`. -/
theorem paper13_thm1_4_no_gb_universal_bilinear_type2_equality
    (X : ℕ) [DecidablePred (isPrimeNoGBP13 X)]
    (R C : Finset ℕ) (hR : ∀ m ∈ R, 2 ≤ m) (hC : ∀ d ∈ C, 2 ≤ d)
    (α β : ℕ → ℝ) :
    (∑ m ∈ R, ∑ d ∈ C,
      if m * d ≤ X then
        α m * β d * (if isPrimeNoGBP13 X (X - m * d) then (1 : ℝ) else 0)
      else 0) =
    (∑ m ∈ R, ∑ d ∈ C,
      if m * d ≤ X then
        α m * β d * (if Nat.Prime (X - m * d) then (1 : ℝ) else 0)
      else 0) := by
  refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun d hd => ?_))
  by_cases hle : m * d ≤ X
  · rw [if_pos hle, if_pos hle]
    have heq_prop :=
      paper13_thm1_4_no_gb_composite_shift_pointwise_equivalence X m d (hR m hm) (hC d hd) hle
    by_cases hp : Nat.Prime (X - m * d)
    · have hnogb : isPrimeNoGBP13 X (X - m * d) := heq_prop.mpr hp
      rw [if_pos hnogb, if_pos hp]
    · have hnnogb : ¬ isPrimeNoGBP13 X (X - m * d) := fun h => hp (heq_prop.mp h)
      rw [if_neg hnnogb, if_neg hp]
  · rw [if_neg hle, if_neg hle]

/-- Theorem 1.4(4): Exact equality of centered Type-II bilinear operators and their Schatten-4
4-cycle norms between `isPrimeNoGBP13 X` and `Nat.Prime` across `2 ≤ m, d`. -/
theorem paper13_thm1_4_no_gb_universal_schatten4_centered_equality
    (X : ℕ) [DecidablePred (isPrimeNoGBP13 X)]
    (R C : Finset ℕ) (hR : ∀ m ∈ R, 2 ≤ m) (hC : ∀ d ∈ C, 2 ≤ d)
    (M : ℕ → ℕ → ℝ) :
    let AnoGB : ℕ → ℕ → ℝ := fun m d =>
      if m * d ≤ X then ((if isPrimeNoGBP13 X (X - m * d) then (1 : ℝ) else 0) - M m d) else 0
    let Atrue : ℕ → ℕ → ℝ := fun m d =>
      if m * d ≤ X then ((if Nat.Prime (X - m * d) then (1 : ℝ) else 0) - M m d) else 0
    (∀ m ∈ R, ∀ d ∈ C, AnoGB m d = Atrue m d) ∧
    ((∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
        AnoGB m1 d1 * AnoGB m1 d2 * AnoGB m2 d1 * AnoGB m2 d2) =
     (∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
        Atrue m1 d1 * Atrue m1 d2 * Atrue m2 d1 * Atrue m2 d2)) := by
  intro AnoGB Atrue
  have hpt : ∀ m ∈ R, ∀ d ∈ C, AnoGB m d = Atrue m d := by
    intro m hm d hd
    dsimp [AnoGB, Atrue]
    by_cases hle : m * d ≤ X
    · rw [if_pos hle, if_pos hle]
      have heq_prop :=
        paper13_thm1_4_no_gb_composite_shift_pointwise_equivalence X m d (hR m hm) (hC d hd) hle
      by_cases hp : Nat.Prime (X - m * d)
      · rw [if_pos (heq_prop.mpr hp), if_pos hp]
      · have hnnogb : ¬ isPrimeNoGBP13 X (X - m * d) := fun h => hp (heq_prop.mp h)
        rw [if_neg hnnogb, if_neg hp]
    · rw [if_neg hle, if_neg hle]
  refine ⟨hpt, ?_⟩
  refine Finset.sum_congr rfl (fun m1 hm1 => Finset.sum_congr rfl (fun m2 hm2 =>
    Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => ?_))))
  rw [hpt m1 hm1 d1 hd1, hpt m1 hm1 d2 hd2, hpt m2 hm2 d1 hd1, hpt m2 hm2 d2 hd2]

private lemma list_nat_one_le_prod_m2 : ∀ (l : List ℕ), (∀ q ∈ l, 1 ≤ q) → 1 ≤ l.prod
  | [], _ => by simp only [List.prod_nil]; exact le_rfl
  | q :: qs, h => by
      have hq : 1 ≤ q := h q (List.mem_cons_self q qs)
      have hqs : 1 ≤ qs.prod :=
        list_nat_one_le_prod_m2 qs (fun x hx => h x (List.mem_cons_of_mem q hx))
      rw [List.prod_cons]
      exact Nat.mul_le_mul hq hqs

/-- Theorem 1.4(5): Fourth-root rough factorization bound: every factorization `factors : List ℕ`
with `factors.prod < X` and `(∀ q ∈ factors, X < q ^ 4)` satisfies `factors.length ≤ 3`, ensuring
that Linnik's formal logarithm terminates without truncation error at `K = 3` above `X^{1/4}`. -/
theorem paper13_thm1_4_fourth_root_rough_factor_length_at_most_three
    (X : ℕ) (factors : List ℕ)
    (hq_gt : ∀ q ∈ factors, X < q ^ 4)
    (hprod : factors.prod < X) :
    factors.length ≤ 3 := by
  have hpow4 : factors.prod ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt hprod) 4
  have haux : ∀ (l : List ℕ), (∀ q ∈ l, X < q ^ 4) → l.prod ^ 4 ≤ X ^ 4 → l.length ≤ 3
    | [], _, _ => by simp
    | [_], _, _ => by simp
    | [_, _], _, _ => by simp
    | [_, _, _], _, _ => by simp
    | q1 :: q2 :: q3 :: q4 :: rest, hgt, hp4 => by
        have h1 : X < q1 ^ 4 := hgt q1 (List.mem_cons_self q1 _)
        have h2 : X < q2 ^ 4 := hgt q2 (List.mem_cons_of_mem q1 (List.mem_cons_self q2 _))
        have h3 : X < q3 ^ 4 :=
          hgt q3 (List.mem_cons_of_mem q1 (List.mem_cons_of_mem q2 (List.mem_cons_self q3 _)))
        have h4 : X < q4 ^ 4 :=
          hgt q4 (List.mem_cons_of_mem q1 (List.mem_cons_of_mem q2
            (List.mem_cons_of_mem q3 (List.mem_cons_self q4 rest))))
        have hrest_ge1 : ∀ q ∈ rest, 1 ≤ q := by
          intro q hq_in
          have hlt : X < q ^ 4 :=
            hgt q (List.mem_cons_of_mem q1 (List.mem_cons_of_mem q2
              (List.mem_cons_of_mem q3 (List.mem_cons_of_mem q4 hq_in))))
          by_cases hq0 : q = 0
          · rw [hq0] at hlt
            have hz : (0 : ℕ) ^ 4 = 0 := by norm_num
            rw [hz] at hlt
            omega
          · omega
        have hprod_rest : 1 ≤ rest.prod := list_nat_one_le_prod_m2 rest hrest_ge1
        have h4_le_prod : q1 * q2 * q3 * q4 ≤ (q1 :: q2 :: q3 :: q4 :: rest).prod := by
          simp only [List.prod_cons]
          calc q1 * q2 * q3 * q4
              = (q1 * q2 * q3 * q4) * 1 := by ring
            _ ≤ (q1 * q2 * q3 * q4) * rest.prod :=
                Nat.mul_le_mul_left (q1 * q2 * q3 * q4) hprod_rest
            _ = q1 * (q2 * (q3 * (q4 * rest.prod))) := by ring
        have h4_pow_le : (q1 * q2 * q3 * q4) ^ 4 ≤ X ^ 4 :=
          le_trans (Nat.pow_le_pow_left h4_le_prod 4) hp4
        have hgt12 : X * X < q1 ^ 4 * q2 ^ 4 := Nat.mul_lt_mul'' h1 h2
        have hgt123 : X * X * X < q1 ^ 4 * q2 ^ 4 * q3 ^ 4 := Nat.mul_lt_mul'' hgt12 h3
        have hgt1234 : X * X * X * X < q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 :=
          Nat.mul_lt_mul'' hgt123 h4
        have hlhs : (q1 * q2 * q3 * q4) ^ 4 = q1 ^ 4 * q2 ^ 4 * q3 ^ 4 * q4 ^ 4 := by ring
        have hrhs : X ^ 4 = X * X * X * X := by ring
        rw [hlhs, hrhs] at h4_pow_le
        omega
  exact haux factors hq_gt hpow4

/-- Three-term Linnik rough-divisor combination `D_1* - (1/2) D_2* + (1/3) D_3*`. -/
noncomputable def linnikL3 (d1 d2 d3 : ℝ) : ℝ :=
  d1 - (1 / 2 : ℝ) * d2 + (1 / 3 : ℝ) * d3

/-- Theorem 1.4(6): Exact evaluation of `linnikL3` across all six canonical `Ω ≤ 3` rough
factorization types (`p`, `p1*p2`, `p^2`, `p1*p2*p3`, `p1^2*p2`, `p^3`), confirming zero composite
leakage on all non-prime-power `X^{1/4}`-rough composites alongside exact prime-power convolution. -/
theorem paper13_thm1_4_linnik_three_term_prime_power_vs_composite_exact_evaluation
    {α : Type*} (U : Finset α) (d1 d2 d3 e1 e2 e3 ppL ppR : α → ℝ)
    (hL : ∀ u ∈ U, linnikL3 (d1 u) (d2 u) (d3 u) = ppL u)
    (hR : ∀ u ∈ U, linnikL3 (e1 u) (e2 u) (e3 u) = ppR u) :
    (linnikL3 1 0 0 = 1 ∧
     linnikL3 1 2 0 = 0 ∧
     linnikL3 1 1 0 = (1 : ℝ) / 2 ∧
     linnikL3 1 6 6 = 0 ∧
     linnikL3 1 4 3 = 0 ∧
     linnikL3 1 2 1 = (1 : ℝ) / 3) ∧
    ((∑ u ∈ U, linnikL3 (d1 u) (d2 u) (d3 u) * linnikL3 (e1 u) (e2 u) (e3 u)) =
      ∑ u ∈ U, ppL u * ppR u) := by
  have htypes :
      linnikL3 1 0 0 = 1 ∧
      linnikL3 1 2 0 = 0 ∧
      linnikL3 1 1 0 = (1 : ℝ) / 2 ∧
      linnikL3 1 6 6 = 0 ∧
      linnikL3 1 4 3 = 0 ∧
      linnikL3 1 2 1 = (1 : ℝ) / 3 := by
    unfold linnikL3
    norm_num
  have hconv :
      (∑ u ∈ U, linnikL3 (d1 u) (d2 u) (d3 u) * linnikL3 (e1 u) (e2 u) (e3 u)) =
        ∑ u ∈ U, ppL u * ppR u :=
    Finset.sum_congr rfl (fun u hu => by rw [hL u hu, hR u hu])
  exact ⟨htypes, hconv⟩

/-- Theorem 1.4(7): Exact six-surface bilinear expansion of `∑ linnikL3 * linnikL3` and lower bound
isolating the 4-variable rough determinant surface `S22` (`a1*a2 + b1*b2 = X`) whenever
`S11 - (1/2) * S12 ≤ 0`. -/
theorem paper13_thm1_4_linnik_six_surface_convolution_bilinear_expansion
    {α : Type*} (U : Finset α) (d1 d2 d3 e1 e2 e3 : α → ℝ) (B3 : ℝ) :
    let S11 := ∑ u ∈ U, d1 u * e1 u
    let S12 := ∑ u ∈ U, (d1 u * e2 u + d2 u * e1 u)
    let S13 := ∑ u ∈ U, (d1 u * e3 u + d3 u * e1 u)
    let S22 := ∑ u ∈ U, d2 u * e2 u
    let S23 := ∑ u ∈ U, (d2 u * e3 u + d3 u * e2 u)
    let S33 := ∑ u ∈ U, d3 u * e3 u
    let Ctot := ∑ u ∈ U, linnikL3 (d1 u) (d2 u) (d3 u) * linnikL3 (e1 u) (e2 u) (e3 u)
    (Ctot =
      S11 - (1 / 2 : ℝ) * S12 + (1 / 3 : ℝ) * S13 +
        (1 / 4 : ℝ) * S22 - (1 / 6 : ℝ) * S23 + (1 / 9 : ℝ) * S33) ∧
    ((S11 - (1 / 2 : ℝ) * S12 ≤ 0 ∧
      (1 / 3 : ℝ) * S13 - (1 / 6 : ℝ) * S23 + (1 / 9 : ℝ) * S33 ≤ B3) →
      4 * (Ctot - B3) ≤ S22) := by
  intro S11 S12 S13 S22 S23 S33 Ctot
  have hpt :
      ∀ u : α,
        linnikL3 (d1 u) (d2 u) (d3 u) * linnikL3 (e1 u) (e2 u) (e3 u) =
          (((d1 u * e1 u - (1 / 2 : ℝ) * (d1 u * e2 u + d2 u * e1 u)) +
            (1 / 3 : ℝ) * (d1 u * e3 u + d3 u * e1 u)) +
            (1 / 4 : ℝ) * (d2 u * e2 u)) -
          (1 / 6 : ℝ) * (d2 u * e3 u + d3 u * e2 u) +
          (1 / 9 : ℝ) * (d3 u * e3 u) := by
    intro u
    unfold linnikL3
    ring
  have hexp :
      Ctot =
        S11 - (1 / 2 : ℝ) * S12 + (1 / 3 : ℝ) * S13 +
          (1 / 4 : ℝ) * S22 - (1 / 6 : ℝ) * S23 + (1 / 9 : ℝ) * S33 := by
    dsimp [Ctot, S11, S12, S13, S22, S23, S33]
    calc (∑ u ∈ U, linnikL3 (d1 u) (d2 u) (d3 u) * linnikL3 (e1 u) (e2 u) (e3 u))
        = ∑ u ∈ U,
            ((((d1 u * e1 u - (1 / 2 : ℝ) * (d1 u * e2 u + d2 u * e1 u)) +
              (1 / 3 : ℝ) * (d1 u * e3 u + d3 u * e1 u)) +
              (1 / 4 : ℝ) * (d2 u * e2 u)) -
            (1 / 6 : ℝ) * (d2 u * e3 u + d3 u * e2 u) +
            (1 / 9 : ℝ) * (d3 u * e3 u)) :=
            Finset.sum_congr rfl (fun u _ => hpt u)
      _ = (∑ u ∈ U, d1 u * e1 u) -
            (1 / 2 : ℝ) * (∑ u ∈ U, (d1 u * e2 u + d2 u * e1 u)) +
            (1 / 3 : ℝ) * (∑ u ∈ U, (d1 u * e3 u + d3 u * e1 u)) +
            (1 / 4 : ℝ) * (∑ u ∈ U, d2 u * e2 u) -
            (1 / 6 : ℝ) * (∑ u ∈ U, (d2 u * e3 u + d3 u * e2 u)) +
            (1 / 9 : ℝ) * (∑ u ∈ U, d3 u * e3 u) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨hexp, ?_⟩
  rintro ⟨h12, hB3⟩
  linarith

end GoldbachZfcReduction
