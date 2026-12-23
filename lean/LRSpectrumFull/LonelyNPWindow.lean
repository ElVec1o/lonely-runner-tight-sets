import LRSpectrumFull.LonelyNP

/-!
# Exact lonely-runner values of two small speed sets, and the denominator lemma

For a finite set `V` of positive integers, `IsML V M` says that `M` is the largest `δ` for which
`V` is `δ`-lonely (`LonelyNP.Lonely`): `V` is `M`-lonely and not `δ`-lonely for any `δ > M`.

This file proves, over `LonelyNP`:

* `exists_isML`: every nonempty finite set of positive integers has such a value `M`
  (the maximum of `t ↦ min_v dist(t v, ℤ)` is attained, by compactness of the period).
* `den_lemma`: the denominator lemma.  If `IsML V M` and `M > 0` then `M * (v + w)` is a
  natural number for some `v, w ∈ V` (`v = w` allowed).
* `gap_den`: if `IsML V M` and `M > 1/(n+1)` for `n = |V|` then
  `M ≥ 1/(n+1) + 1/(2 (n+1) max V)`.
* `V1_isML`: `IsML {1,5,6,11,16,17} (5/33)`, and `V2_isML`: `IsML {1,2,3,4,5,7,18} (3/23)`.
  Both are exact, kernel-checked (`decide +kernel`, no `native_decide`) by the integer test of
  `LonelyNP.lonely_iff_verify`, together with the denominator lemma to cover all real `δ`.
* the numerical window consequences `1/7 < 5/33 < 2/13` and `1/8 < 3/23 < 2/15`.
-/

open Finset

namespace LonelyNP

/-! ### The maximal loneliness value -/

/-- `M` is the maximum loneliness of `V`: `V` is `M`-lonely but not `δ`-lonely for any `δ > M`. -/
def IsML (V : Finset ℕ) (M : ℝ) : Prop := Lonely V M ∧ ∀ δ : ℝ, M < δ → ¬ Lonely V δ

lemma dist1_lipschitz (x y : ℝ) : dist1 x ≤ dist1 y + |x - y| := by
  have h := round_le x (round y)
  have : |x - (round y : ℝ)| ≤ |x - y| + |y - round y| := by
    calc |x - (round y : ℝ)| = |(x - y) + (y - round y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold dist1; linarith

lemma dist1_continuous : Continuous dist1 := by
  have hL : LipschitzWith 1 dist1 := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := dist1_lipschitz x y
    have h2 := dist1_lipschitz y x
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_le]
    have : |y - x| = |x - y| := abs_sub_comm _ _
    constructor <;> linarith [abs_nonneg (x - y), neg_abs_le (x - y), le_abs_self (x - y)]
  exact hL.continuous

/-- The loneliness profile `t ↦ min_{v ∈ V} dist(t v, ℤ)`. -/
noncomputable def prof (V : Finset ℕ) (hV : V.Nonempty) (t : ℝ) : ℝ :=
  V.inf' hV (fun v => dist1 (t * v))

lemma prof_continuous (V : Finset ℕ) (hV : V.Nonempty) : Continuous (prof V hV) := by
  unfold prof
  exact Continuous.finset_inf'_apply hV
    (fun v _ => dist1_continuous.comp (continuous_id.mul continuous_const))

lemma le_prof (V : Finset ℕ) (hV : V.Nonempty) (t δ : ℝ) :
    δ ≤ prof V hV t ↔ ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  unfold prof; rw [Finset.le_inf'_iff]

lemma prof_periodic (V : Finset ℕ) (hV : V.Nonempty) (t : ℝ) :
    prof V hV (t - ⌊t⌋) = prof V hV t := by
  unfold prof
  congr 1; ext v
  have : (t - ⌊t⌋) * v = t * v + ((-(⌊t⌋ * (v : ℤ)) : ℤ) : ℝ) := by push_cast; ring
  rw [this, dist1_add_int]

theorem exists_isML (V : Finset ℕ) (hV : V.Nonempty) : ∃ M, IsML V M := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.2 zero_le_one
  obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn hne
    (prof_continuous V hV).continuousOn
  refine ⟨prof V hV t0, ?_, ?_⟩
  · exact ⟨t0, (le_prof V hV t0 _).1 le_rfl⟩
  · intro δ hδ ⟨t, ht⟩
    have h1 : δ ≤ prof V hV t := (le_prof V hV t δ).2 ht
    have h2 : prof V hV t ≤ prof V hV t0 := by
      rw [← prof_periodic V hV t]
      exact hmax ⟨by linarith [Int.fract_nonneg t, Int.self_sub_floor t],
        by linarith [Int.fract_lt_one t, Int.self_sub_floor t]⟩
    linarith

/-! ### The denominator lemma -/

theorem den_lemma (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {M : ℝ}
    (hM : IsML V M) (hM0 : 0 < M) :
    ∃ v ∈ V, ∃ w ∈ V, ∃ b : ℕ, M * ((v : ℝ) + w) = b := by
  obtain ⟨v, hv, s, hs, hall⟩ := lonely_endpoint V hV hpos hM0 hM.1
  set t : ℝ := ((s : ℝ) + M) / v with ht
  have hvp : (0 : ℝ) < v := by exact_mod_cast hpos v hv
  have hfr : ∀ w ∈ V, M ≤ Int.fract (t * w) ∧ Int.fract (t * w) ≤ 1 - M :=
    fun w hw => (le_dist1_iff M _).1 (hall w hw)
  have key : ∃ w ∈ V, Int.fract (t * w) = 1 - M := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ w ∈ V, Int.fract (t * w) < 1 - M :=
      fun w hw => lt_of_le_of_ne (hfr w hw).2 (hcon w hw)
    set g : ℝ := V.inf' hV (fun w => 1 - M - Int.fract (t * w)) with hg
    have hgpos : 0 < g := by
      rw [hg, Finset.lt_inf'_iff]; intro w hw; linarith [hlt w hw]
    have hgle : ∀ w ∈ V, g ≤ 1 - M - Int.fract (t * w) := fun w hw => Finset.inf'_le _ hw
    set W : ℝ := ((V.sup id : ℕ) : ℝ) with hW
    have hwle : ∀ w ∈ V, (w : ℝ) ≤ W := fun w hw => by
      have : w ≤ V.sup id := Finset.le_sup (f := id) hw
      rw [hW]; exact_mod_cast this
    have hW1 : (1 : ℝ) ≤ W := by
      obtain ⟨v0, hv0⟩ := hV
      have : (1 : ℝ) ≤ v0 := by exact_mod_cast hpos v0 hv0
      linarith [hwle v0 hv0]
    set ε : ℝ := g / (2 * (W + 1)) with hε
    have hεpos : 0 < ε := by positivity
    have hεW : ε * (W + 1) = g / 2 := by rw [hε]; field_simp
    have hεw : ∀ w ∈ V, ε * w ≤ g / 2 := by
      intro w hw
      have hw1 : (w : ℝ) ≤ W + 1 := by linarith [hwle w hw]
      nlinarith
    have hε1 : ε ≤ g / 2 := by nlinarith
    refine hM.2 (M + ε) (by linarith) ⟨t + ε, fun w hw => ?_⟩
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hpos w hw
    have hf : Int.fract ((t + ε) * w) = Int.fract (t * w) + ε * w := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [Int.fract_nonneg (t * w), mul_nonneg hεpos.le (by linarith : (0 : ℝ) ≤ w)],
        by linarith [hgle w hw, hεw w hw], ⌊t * w⌋, ?_⟩
      have := Int.self_sub_fract (t * w)
      nlinarith [this]
    rw [le_dist1_iff, hf]
    constructor
    · nlinarith [(hfr w hw).1]
    · linarith [hgle w hw, hεw w hw]
  obtain ⟨w, hw, hwf⟩ := key
  refine ⟨v, hv, w, hw, ?_⟩
  set k : ℤ := ⌊t * w⌋ with hk
  have h1 : t * w = k + (1 - M) := by
    have := Int.floor_add_fract (t * w); rw [hwf] at this; linarith
  have h2 : M * ((v : ℝ) + w) = ((v * (k + 1) - s * w : ℤ) : ℝ) := by
    have e : t * v = s + M := by rw [ht]; field_simp
    have : (t * w) * v = (k + (1 - M)) * v := by rw [h1]
    push_cast
    have e2 : (t * v) * w = (k + (1 - M)) * v := by rw [← this]; ring
    rw [e] at e2
    nlinarith [e2]
  have hbpos : (0 : ℝ) < ((v * (k + 1) - s * w : ℤ) : ℝ) := by
    rw [← h2]
    have : (0 : ℝ) < v + w := by
      have : (0 : ℝ) < w := by exact_mod_cast hpos w hw
      linarith
    positivity
  have hbZ : 0 < v * (k + 1) - s * w := by exact_mod_cast hbpos
  refine ⟨(v * (k + 1) - s * w).toNat, ?_⟩
  rw [h2]
  have : (((v * (k + 1) - s * w).toNat : ℕ) : ℤ) = v * (k + 1) - s * w :=
    Int.toNat_of_nonneg hbZ.le
  exact_mod_cast this.symm

/-- Denominator gap: if the maximum loneliness `M` of `V` exceeds `1/K` (`K ≥ 1`) then it exceeds
it by at least `1/(2 K max V)`. -/
theorem gap_den_gen (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {M : ℝ}
    (hM : IsML V M) (K : ℕ) (hK : 1 ≤ K) (hgt : 1 / (K : ℝ) < M) :
    1 / (K : ℝ) + 1 / (2 * K * (V.max' hV : ℝ)) ≤ M := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : 0 < M := lt_trans (by positivity) hgt
  obtain ⟨v, hv, w, hw, b, hb⟩ := den_lemma V hV hpos hM hM0
  have hvp : (0 : ℝ) < v := by exact_mod_cast hpos v hv
  have hwp : (0 : ℝ) < w := by exact_mod_cast hpos w hw
  have hmv : (v : ℝ) ≤ V.max' hV := by exact_mod_cast V.le_max' v hv
  have hmw : (w : ℝ) ≤ V.max' hV := by exact_mod_cast V.le_max' w hw
  have hc : (0 : ℝ) < (v : ℝ) + w := by linarith
  have h1 : ((v : ℝ) + w) < b * K := by
    have : 1 / (K : ℝ) * ((v : ℝ) + w) < M * ((v : ℝ) + w) := mul_lt_mul_of_pos_right hgt hc
    rw [hb] at this
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hKr] at this
    exact this
  have h2 : v + w + 1 ≤ b * K := by
    have : v + w < b * K := by exact_mod_cast h1
    omega
  have h2r : (v : ℝ) + w + 1 ≤ b * K := by exact_mod_cast h2
  have hMeq : M = b / ((v : ℝ) + w) := by field_simp; linarith
  have hmaxpos : (0 : ℝ) < V.max' hV := lt_of_lt_of_le hvp hmv
  have h3 : 1 / (K : ℝ) + 1 / (2 * K * (V.max' hV : ℝ)) ≤
      1 / (K : ℝ) + 1 / (K * ((v : ℝ) + w)) := by
    have : 1 / (2 * K * (V.max' hV : ℝ)) ≤ 1 / (K * ((v : ℝ) + w)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  have h4 : 1 / (K : ℝ) + 1 / (K * ((v : ℝ) + w)) ≤ M := by
    rw [hMeq, div_add_div _ _ hKr.ne' (by positivity), div_le_div_iff₀ (by positivity) hc]
    have hKc : 0 ≤ (K : ℝ) * ((v : ℝ) + w) := by positivity
    nlinarith [mul_nonneg hKc (sub_nonneg.2 h2r)]
  linarith

/-- The denominator lemma in the form requested: `n = |V|`. -/
theorem gap_den (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {M : ℝ}
    (hM : IsML V M) (hgt : 1 / ((V.card : ℝ) + 1) < M) :
    1 / ((V.card : ℝ) + 1) + 1 / (2 * ((V.card : ℝ) + 1) * (V.max' hV : ℝ)) ≤ M := by
  have := gap_den_gen V hV hpos hM (V.card + 1) (by omega) (by exact_mod_cast hgt)
  exact_mod_cast this

/-! ### Exact values from a finite check -/

lemma lonely_le_half (V : Finset ℕ) (hV : V.Nonempty) {δ : ℝ} (h : Lonely V δ) : δ ≤ 1 / 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := hV
  have := (le_dist1_iff δ _).1 (ht v hv)
  linarith [this.1, this.2]

/-- A finite certificate that `p/q` is the maximum loneliness of `V`:
a witness at `p/q`, and, for every fraction `b/c > p/q` with `c ≤ C` and `2b ≤ c` (`C` bounding the
sums `v + w`), no endpoint test passes. -/
theorem isML_of_check (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q)
    (hlon : ∃ v ∈ V, ∃ s : ℕ, s < v ∧ ∀ w ∈ V, verify p q v s w)
    (C : ℕ) (hC : ∀ v ∈ V, ∀ w ∈ V, v + w ≤ C)
    (hchk : ∀ c : ℕ, c ≤ C → ∀ b : ℕ, b ≤ c → p * c < q * b → 2 * b ≤ c →
      ∀ v ∈ V, ∀ s : ℕ, s < v → ∃ w ∈ V, ¬ verify b c v s w) :
    IsML V ((p : ℝ) / q) := by
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hL : Lonely V ((p : ℝ) / q) := (lonely_iff_verify V hV hpos p q hp hpq).2 hlon
  obtain ⟨M, hM⟩ := exists_isML V hV
  have hpM : (p : ℝ) / q ≤ M := by
    by_contra h; exact hM.2 _ (not_le.1 h) hL
  have hMeq : M = (p : ℝ) / q := by
    by_contra hne
    have hlt : (p : ℝ) / q < M := lt_of_le_of_ne hpM (Ne.symm hne)
    have hM0 : 0 < M := lt_of_le_of_lt (by positivity) hlt
    obtain ⟨v, hv, w, hw, b, hb⟩ := den_lemma V hV hpos hM hM0
    have hcpos : (0 : ℝ) < (v : ℝ) + w := by
      have : (0 : ℝ) < v := by exact_mod_cast hpos v hv
      have : (0 : ℝ) < w := by exact_mod_cast hpos w hw
      linarith
    have hMb : M = (b : ℝ) / ((v + w : ℕ) : ℝ) := by
      push_cast; field_simp; linarith
    have hhalf := lonely_le_half V hV hM.1
    have hbpos : 0 < b := by
      have : (0 : ℝ) < b := by rw [← hb]; positivity
      exact_mod_cast this
    have hb2 : 2 * b ≤ v + w := by
      have : (2 : ℝ) * b ≤ (v + w : ℕ) := by
        rw [hMb] at hhalf
        have hc' : (0 : ℝ) < ((v + w : ℕ) : ℝ) := by exact_mod_cast hcpos
        rw [div_le_iff₀ hc'] at hhalf; linarith
      exact_mod_cast this
    have hgt : p * (v + w) < q * b := by
      have h1 : (p : ℝ) / q < (b : ℝ) / ((v + w : ℕ) : ℝ) := by rw [← hMb]; exact hlt
      have hc' : (0 : ℝ) < ((v + w : ℕ) : ℝ) := by exact_mod_cast hcpos
      rw [div_lt_div_iff₀ hqr hc'] at h1
      push_cast at h1
      have h2 : p * (v + w) < b * q := by exact_mod_cast h1
      linarith
    have hlonb : Lonely V ((b : ℝ) / ((v + w : ℕ) : ℝ)) := by rw [← hMb]; exact hM.1
    obtain ⟨v', hv', s', hs', hall⟩ :=
      (lonely_iff_verify V hV hpos b (v + w) hbpos hb2).1 hlonb
    obtain ⟨w', hw', hnot⟩ := hchk (v + w) (hC v hv w hw) b (by omega) hgt hb2 v' hv' s' hs'
    exact hnot (hall w' hw')
  rw [← hMeq]; exact hM

/-! ### The two window sets -/

set_option synthInstance.maxSize 2000

/-- `V1 = {1,5,6,11,16,17}`. -/
def V1 : Finset ℕ := {1, 5, 6, 11, 16, 17}
/-- `V2 = {1,2,3,4,5,7,18}`. -/
def V2 : Finset ℕ := {1, 2, 3, 4, 5, 7, 18}

theorem V1_isML : IsML V1 ((5 : ℝ) / 33) := by
  have := isML_of_check V1 (by decide) (by decide) 5 33 (by norm_num) (by norm_num)
    ⟨16, by decide, 11, by decide, by decide⟩ 34 (by decide) (by decide +kernel)
  simpa using this

theorem V2_isML : IsML V2 ((3 : ℝ) / 23) := by
  have := isML_of_check V2 (by decide) (by decide) 3 23 (by norm_num) (by norm_num)
    ⟨5, by decide, 4, by decide, by decide⟩ 36 (by decide) (by decide +kernel)
  simpa using this

/-- W1: `{1,5,6,11,16,17}` is `5/33`-lonely and not `δ`-lonely for any `δ > 5/33`. -/
theorem V1_lonely : Lonely V1 (5 / 33) := V1_isML.1
theorem V1_not_lonely (δ : ℝ) (h : 5 / 33 < δ) : ¬ Lonely V1 δ := V1_isML.2 δ h

/-- W2: `{1,2,3,4,5,7,18}` is `3/23`-lonely and not `δ`-lonely for any `δ > 3/23`. -/
theorem V2_lonely : Lonely V2 (3 / 23) := V2_isML.1
theorem V2_not_lonely (δ : ℝ) (h : 3 / 23 < δ) : ¬ Lonely V2 δ := V2_isML.2 δ h

/-- W3: window consequences (`n = 6`: `1/7 < 5/33 < 2/13`; `n = 7`: `1/8 < 3/23 < 2/15`). -/
theorem window_V1 : (1 : ℝ) / 7 < 5 / 33 ∧ (5 : ℝ) / 33 < 2 / 13 := by norm_num
theorem window_V2 : (1 : ℝ) / 8 < 3 / 23 ∧ (3 : ℝ) / 23 < 2 / 15 := by norm_num

theorem V1_card : V1.card = 6 := by decide
theorem V2_card : V2.card = 7 := by decide

end LonelyNP

#print axioms LonelyNP.exists_isML
#print axioms LonelyNP.den_lemma
#print axioms LonelyNP.gap_den
#print axioms LonelyNP.gap_den_gen
#print axioms LonelyNP.isML_of_check
#print axioms LonelyNP.V1_isML
#print axioms LonelyNP.V2_isML
#print axioms LonelyNP.V1_lonely
#print axioms LonelyNP.V1_not_lonely
#print axioms LonelyNP.V2_lonely
#print axioms LonelyNP.V2_not_lonely
#print axioms LonelyNP.window_V1
#print axioms LonelyNP.window_V2
