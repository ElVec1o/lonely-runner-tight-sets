/-
# Deciding loneliness for integer speeds: membership in NP, blocks and chains

Self-contained (imports Mathlib only).  Conventions: `dist1 x = |x - round x|` is the distance
from `x` to the nearest integer; for a finite set `V` of positive integers ("speeds") and a real
`δ`, `Lonely V δ` says that some real time `t` has `δ ≤ dist1 (t * v)` for every `v ∈ V`.

This file formalises Sections 2 and 3 of the note "The computational complexity of deciding
loneliness for sets of integer speeds" (V. Bonfioli, draft, December 2026).

* `lonely_endpoint` (Section 2, core of the NP-membership theorem).  For `0 < δ ≤ 1/2`,
  `V` nonempty and `Lonely V δ`, there are `v ∈ V` and `s < v` such that the time `(s+δ)/v`
  is good for all of `V`; `lonely_of_endpoint` is the trivial converse.
* `lonely_iff_verify` is the exact rational form: for `δ = p/q` with `0 < p`, `2p ≤ q`, `V` is
  lonely iff some pair `(v, s)`, `s < v`, passes the integer test `verify`, which only uses
  natural number multiplication and remainder (a polynomial-time check).
* `block_lemma` (Lemma 1) and `chain_lemma` (Lemma 2): the structure of the set of times at which
  `K` consecutive multiples of a speed all keep distance `≥ 1/(K+1) - ε` from `ℤ`, and its
  stretching along the chain `c, c g, c g^2, ...` with `g = K+2`.
* `NPData.main` (Section 4, parametric form) and `reduction_correct` (concrete form): the speed
  set built from a PARTITION instance is lonely at threshold `1/(K+1) - p/q` iff the instance is
  a yes instance.  The construction is the one of the note; the complexity-theoretic packaging
  (polynomial size, NP-hardness statements) is not formalised.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

open Finset

namespace LonelyNP

/-- Distance from `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

/-- `V` is `δ`-lonely: some time keeps every runner (speed in `V`) at distance `≥ δ` from `ℤ`. -/
def Lonely (V : Finset ℕ) (δ : ℝ) : Prop := ∃ t : ℝ, ∀ v ∈ V, δ ≤ dist1 (t * v)

/-! ### Basic facts on `dist1` -/

lemma dist1_eq_min (x : ℝ) : dist1 x = min (Int.fract x) (1 - Int.fract x) := by
  unfold dist1
  rw [round_eq]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : x - ⌊x⌋ = Int.fract x := Int.self_sub_floor x
  by_cases h : Int.fract x < 1 / 2
  · have : ⌊x + 1 / 2⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [this, e, abs_of_nonneg h0]
    exact (min_eq_left (by linarith)).symm
  · push Not at h
    have : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]
    have : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by push_cast; linarith
    rw [this, abs_of_nonpos (by linarith)]
    rw [min_eq_right (by linarith)]; ring

lemma le_dist1_iff (δ x : ℝ) : δ ≤ dist1 x ↔ δ ≤ Int.fract x ∧ Int.fract x ≤ 1 - δ := by
  rw [dist1_eq_min, le_min_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma dist1_add_int (x : ℝ) (n : ℤ) : dist1 (x + n) = dist1 x := by
  rw [dist1_eq_min, dist1_eq_min, Int.fract_add_intCast]

lemma dist1_sub_int (x : ℝ) (n : ℤ) : dist1 (x - n) = dist1 x := by
  rw [dist1_eq_min, dist1_eq_min, Int.fract_sub_intCast]

lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  rw [dist1_eq_min, dist1_eq_min]
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h, min_comm, sub_sub_cancel]

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

/-- Near an integer the distance is the absolute value of the offset. -/
lemma dist1_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 2) : dist1 z = |z| := by
  rw [abs_le] at hz
  rw [dist1_eq_min]
  by_cases h : 0 ≤ z
  · have : Int.fract z = z := Int.fract_eq_self.2 ⟨h, by linarith⟩
    rw [this, abs_of_nonneg h]; exact min_eq_left (by linarith)
  · push Not at h
    have : Int.fract z = z + 1 := by
      have := Int.fract_add_one z
      rw [← this, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    rw [this, abs_of_neg h, min_eq_right (by linarith)]; ring

lemma dist1_add_int_of_abs_le {z : ℝ} (n : ℤ) (hz : |z| ≤ 1 / 2) : dist1 (n + z) = |z| := by
  rw [add_comm, dist1_add_int, dist1_of_abs_le hz]

/-- If `0 ≤ y < 1` then `dist1 y ≤ y`. -/
lemma dist1_le_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : dist1 y ≤ y := by
  rw [dist1_eq_min, Int.fract_eq_self.2 ⟨h0, h1⟩]; exact min_le_left _ _

lemma fract_of_nat_le {y : ℝ} (s : ℕ) (h1 : (s : ℝ) ≤ y) (h2 : y < s + 1) :
    Int.fract y = y - s := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, (s : ℤ), ?_⟩
  push_cast; ring

/-! ### Section 2: the least good time is a left endpoint -/

/-- The core of Theorem A (Section 2).  `Lonely V δ` for `0 < δ ≤ 1/2` forces a good time of the
form `(s+δ)/v` with `v ∈ V`, `s < v`. -/
theorem lonely_endpoint (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    {δ : ℝ} (hδ : 0 < δ) (h : Lonely V δ) :
    ∃ v ∈ V, ∃ s : ℕ, s < v ∧ ∀ w ∈ V, δ ≤ dist1 (((s + δ) / v) * w) := by
  obtain ⟨t0, ht0⟩ := h
  set t1 := Int.fract t0 with ht1def
  have ht1_0 : 0 ≤ t1 := Int.fract_nonneg t0
  have ht1_1 : t1 < 1 := Int.fract_lt_one t0
  have ht1 : ∀ w ∈ V, δ ≤ dist1 (t1 * w) := by
    intro w hw
    have e : t1 * w = t0 * w + ((-(⌊t0⌋ * (w : ℤ)) : ℤ) : ℝ) := by
      rw [ht1def, ← Int.self_sub_floor]; push_cast; ring
    rw [e, dist1_add_int]; exact ht0 w hw
  have key : ∀ w ∈ V, ∃ s : ℕ, s < w ∧ (s : ℝ) ≤ t1 * w ∧ t1 * w < s + 1 ∧
      δ ≤ t1 * w - s ∧ t1 * w - s ≤ 1 - δ := by
    intro w hw
    have hwp : (0 : ℝ) < w := by exact_mod_cast hpos w hw
    have hnn : 0 ≤ t1 * w := by positivity
    refine ⟨⌊t1 * w⌋₊, ?_, Nat.floor_le hnn, Nat.lt_floor_add_one _, ?_⟩
    · have : (⌊t1 * w⌋₊ : ℝ) ≤ t1 * w := Nat.floor_le hnn
      have : (⌊t1 * w⌋₊ : ℝ) < w := by nlinarith
      exact_mod_cast this
    · have := (le_dist1_iff δ _).1 (ht1 w hw)
      rw [fract_of_nat_le _ (Nat.floor_le hnn) (Nat.lt_floor_add_one _)] at this
      exact this
  let C : Finset ℝ := (V.biUnion fun v => (range v).image fun s : ℕ => ((s : ℝ) + δ) / v).filter
    (fun x => x ≤ t1)
  obtain ⟨v0, hv0⟩ := hV
  obtain ⟨s0, hs0, hs0a, hs0b, hs0c, hs0d⟩ := key v0 hv0
  have hcand : ∀ w ∈ V, ∀ s : ℕ, s < w → ((s : ℝ) + δ) / w ≤ t1 →
      ((s : ℝ) + δ) / w ∈ C := by
    intro w hw s hs hle
    simp only [C, mem_filter, mem_biUnion, mem_image, mem_range]
    exact ⟨⟨w, hw, s, hs, rfl⟩, hle⟩
  have hle_of : ∀ w ∈ V, ∀ s : ℕ, (s : ℝ) + δ ≤ t1 * w → ((s : ℝ) + δ) / w ≤ t1 := by
    intro w hw s hs
    have hwp : (0 : ℝ) < w := by exact_mod_cast hpos w hw
    rw [div_le_iff₀ hwp]; linarith
  have hne : C.Nonempty :=
    ⟨_, hcand v0 hv0 s0 hs0 (hle_of v0 hv0 s0 (by linarith))⟩
  have hcC : C.max' hne ∈ C := C.max'_mem hne
  generalize hc : C.max' hne = c at hcC
  have hmax : ∀ x ∈ C, x ≤ c := by intro x hx; rw [← hc]; exact C.le_max' _ hx
  simp only [C, mem_filter, mem_biUnion, mem_image, mem_range] at hcC
  obtain ⟨⟨v, hv, s, hs, hcs⟩, hct⟩ := hcC
  refine ⟨v, hv, s, hs, fun w hw => ?_⟩
  rw [hcs]
  obtain ⟨sw, hsw, hsw1, hsw2, hsw3, hsw4⟩ := key w hw
  have hwp : (0 : ℝ) < w := by exact_mod_cast hpos w hw
  have hlw : ((sw : ℝ) + δ) / w ≤ c :=
    hmax _ (hcand w hw sw hsw (hle_of w hw sw (by linarith)))
  have h1 : (sw : ℝ) + δ ≤ c * w := by
    rw [div_le_iff₀ hwp] at hlw; exact hlw
  have h2 : c * w ≤ t1 * w := by nlinarith
  rw [le_dist1_iff, fract_of_nat_le sw (by linarith) (by linarith)]
  constructor <;> linarith

theorem lonely_of_endpoint (V : Finset ℕ) {δ : ℝ} (v : ℕ) (s : ℕ)
    (h : ∀ w ∈ V, δ ≤ dist1 (((s + δ) / v) * w)) : Lonely V δ :=
  ⟨(s + δ) / v, h⟩

/-! ### The exact rational test -/

/-- The integer test for the time `(s + p/q)/v` against the speed `w` (threshold `p/q`):
the remainder `r` of `(s q + p) w` modulo `q v` satisfies `p (q v) ≤ q r ≤ (q-p) (q v)`. -/
def verify (p q v s w : ℕ) : Prop :=
  p * (q * v) ≤ q * (((s * q + p) * w) % (q * v)) ∧
    q * (((s * q + p) * w) % (q * v)) ≤ (q - p) * (q * v)

instance (p q v s w : ℕ) : Decidable (verify p q v s w) := by unfold verify; infer_instance

lemma verify_iff (p q v s w : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hv : 0 < v) :
    verify p q v s w ↔ ((p : ℝ) / q) ≤ dist1 ((((s : ℝ) + p / q) / v) * w) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hDpos : 0 < q * v := Nat.mul_pos hq hv
  have hDr : (0 : ℝ) < ((q * v : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hrD : ((s * q + p) * w) % (q * v) < q * v := Nat.mod_lt _ hDpos
  generalize hD : q * v = D at hDpos hDr hrD
  generalize hX : (s * q + p) * w = X at hrD
  have hmain : ((((s : ℝ) + p / q) / v) * w) = (X : ℝ) / D := by
    rw [← hX, ← hD]; push_cast; field_simp
  have hfr : Int.fract ((X : ℝ) / D) = ((X % D : ℕ) : ℝ) / D := by
    have hdiv : (X : ℝ) = ((X % D : ℕ) : ℝ) + D * ((X / D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div X D).symm
    have e : ∀ r k : ℝ, (X : ℝ) = r + D * k → (X : ℝ) / D = r / D + k := by
      intro r k h; rw [h]; field_simp
    rw [e _ _ hdiv, Int.fract_add_natCast]
    exact Int.fract_eq_self.2 ⟨by positivity, by rw [div_lt_one hDr]; exact_mod_cast hrD⟩
  rw [hmain, le_dist1_iff, hfr]
  unfold verify
  rw [hD, hX]
  have hpq' : ((q - p : ℕ) : ℝ) = (q : ℝ) - p := by rw [Nat.cast_sub hpq]
  have A : (p : ℝ) / q ≤ ((X % D : ℕ) : ℝ) / D ↔ (p : ℝ) * D ≤ q * ((X % D : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hqr hDr]; constructor <;> intro h <;> linarith
  have B : ((X % D : ℕ) : ℝ) / D ≤ 1 - (p : ℝ) / q ↔
      (q : ℝ) * ((X % D : ℕ) : ℝ) ≤ ((q : ℝ) - p) * D := by
    have : 1 - (p : ℝ) / q = ((q : ℝ) - p) / q := by field_simp
    rw [this, div_le_div_iff₀ hDr hqr]; constructor <;> intro h <;> linarith
  rw [A, B, ← hpq']
  norm_cast

/-- Theorem A (exact rational form).  For `δ = p/q` with `0 < p`, `2p ≤ q` and `V` a nonempty
set of positive integers, `V` is `δ`-lonely iff some `(v, s)` with `v ∈ V`, `s < v` passes the
integer test `verify` against every `w ∈ V`.  The witness `(v, s)` has polynomial size and the
test is a polynomial-time computation. -/
theorem lonely_iff_verify (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q) :
    Lonely V ((p : ℝ) / q) ↔ ∃ v ∈ V, ∃ s : ℕ, s < v ∧ ∀ w ∈ V, verify p q v s w := by
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · intro h
    obtain ⟨v, hv, s, hs, hw⟩ := lonely_endpoint V hV hpos (by positivity) h
    exact ⟨v, hv, s, hs, fun w hw' => (verify_iff p q v s w hp (by omega) (hpos v hv)).2 (hw w hw')⟩
  · rintro ⟨v, hv, s, hs, hw⟩
    exact lonely_of_endpoint V v s
      (fun w hw' => (verify_iff p q v s w hp (by omega) (hpos v hv)).1 (hw w hw'))

/-! ### Section 3: blocks

`M = K+1`, `ε = 1/M - δ`.  `invMod M a` is the inverse of `a` modulo `M` in `[1, M-1]`. -/

open Classical in
/-- The inverse of `a` modulo `M` in `[1, M-1]` (and `0` if there is none). -/
noncomputable def invMod (M a : ℕ) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ j < M ∧ a * j % M = 1 then Classical.choose h else 0

lemma invMod_spec {M a : ℕ} (hM : 1 < M) (hc : Nat.Coprime a M) :
    1 ≤ invMod M a ∧ invMod M a < M ∧ a * invMod M a % M = 1 := by
  have hex : ∃ j, 1 ≤ j ∧ j < M ∧ a * j % M = 1 := by
    obtain ⟨m, hm, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hM
    refine ⟨m, ?_, hm, h⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp at h
    · exact hm0
  unfold invMod
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- The set `U` of residues `a ∈ [1,K]` coprime to `K+1`. -/
def Uset (K : ℕ) : Finset ℕ := (Icc 1 K).filter (fun a => Nat.Coprime a (K + 1))

/-- The interval `I(a) = [-ε/j₁(a), ε/j₂(a)]` with `j₁ = a⁻¹ mod M` and `j₂ = M - j₁`. -/
noncomputable def Iblk (K a : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc (-ε / (invMod (K + 1) a : ℕ)) (ε / ((K + 1 - invMod (K + 1) a : ℕ) : ℝ))

/-- `F_δ = {x : δ ≤ dist1 (j x) for j = 1..K}`. -/
def Fset (K : ℕ) (δ : ℝ) : Set ℝ := {x | ∀ j ∈ Icc 1 K, δ ≤ dist1 ((j : ℝ) * x)}

/-- Hypothesis (E) of the note on `ε = 1/(K+1) - δ`. -/
def EHyp (K : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ (K = 1 → ε < 1 / 4) ∧ (2 ≤ K → ε ≤ 1 / (2 * ((K : ℝ) + 1) * (K : ℝ) ^ 3))

/-- A finite set of reals with pairwise gaps `≥ δ` inside `[lo,hi]` has at most
`(hi - lo)/δ + 1` elements. -/
lemma sep_card (δ : ℝ) (hδ : 0 ≤ δ) (S : Finset ℝ) :
    ∀ (hi lo : ℝ), lo ≤ hi → (∀ a ∈ S, ∀ b ∈ S, a < b → δ ≤ b - a) →
      (∀ a ∈ S, lo ≤ a ∧ a ≤ hi) → (S.card : ℝ) * δ ≤ hi - lo + δ := by
  induction S using Finset.induction_on_max with
  | empty => intro hi lo hlh _ _; simp; linarith
  | insert m S hlt ih =>
    intro hi lo hlh hsep hS
    have hm : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    rw [Finset.card_insert_of_notMem hm]
    push_cast
    have hmem : m ∈ insert m S := mem_insert_self _ _
    have hmhi := (hS m hmem).2
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp; linarith
    · have hsa : δ ≤ m - a := hsep a (mem_insert_of_mem ha) m hmem (hlt a ha)
      have hla := (hS a (mem_insert_of_mem ha)).1
      have := ih (m - δ) lo (by linarith)
        (fun a ha b hb hab => hsep a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
        (fun a ha => ⟨(hS a (mem_insert_of_mem ha)).1, by
          have := hsep a (mem_insert_of_mem ha) m hmem (hlt a ha); linarith⟩)
      linarith

/-- The `j`-th multiple of `x`, reduced to `[0,1)`. -/
noncomputable def rho (x : ℝ) (j : ℕ) : ℝ := Int.fract ((j : ℝ) * x)

lemma gap_position (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ)
    (hx : ∀ j ∈ Icc 1 K, δ ≤ dist1 ((j : ℝ) * x)) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ K ∧ (N : ℝ) * δ ≤ Int.fract x ∧
      Int.fract x ≤ 1 - ((K : ℝ) + 1 - N) * δ := by
  have hρ_lt : ∀ j, rho x j < 1 := fun j => Int.fract_lt_one _
  have hρ_nn : ∀ j, 0 ≤ rho x j := fun j => Int.fract_nonneg _
  have hρ0 : rho x 0 = 0 := by simp [rho]
  have hρ1 : rho x 1 = Int.fract x := by simp [rho]
  have hpair : ∀ i j : ℕ, i < j → j ≤ K → δ ≤ dist1 (rho x j - rho x i) := by
    intro i j hij hjK
    have hm : j - i ∈ Icc 1 K := by simp only [mem_Icc]; omega
    have h := hx (j - i) hm
    have e : ((j - i : ℕ) : ℝ) * x = (rho x j - rho x i) +
        ((⌊(j : ℝ) * x⌋ - ⌊(i : ℝ) * x⌋ : ℤ) : ℝ) := by
      rw [Nat.cast_sub hij.le]; unfold rho
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]; push_cast; ring
    rw [e, dist1_add_int] at h; exact h
  have hdist0 : dist1 0 = 0 := by rw [dist1_eq_min]; simp
  have hsep_img : ∀ i ∈ range (K + 1), ∀ j ∈ range (K + 1), rho x i < rho x j →
      δ ≤ rho x j - rho x i := by
    intro i hi j hj hlt
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    have hiK : i ≤ K := by simpa [Nat.lt_succ_iff] using hi
    have hjK : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
    have hd : δ ≤ dist1 (rho x j - rho x i) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hpair i j h hjK
      · have := hpair j i h hiK
        rw [← dist1_neg, neg_sub] at this; exact this
    exact hd.trans (dist1_le_self (by linarith) (by linarith [hρ_lt j, hρ_nn i]))
  have hinj : ∀ i ∈ range (K + 1), ∀ j ∈ range (K + 1), rho x i = rho x j → i = j := by
    intro i hi j hj h
    by_contra hne
    have hiK : i ≤ K := by simpa [Nat.lt_succ_iff] using hi
    have hjK : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
    rcases lt_or_gt_of_ne hne with h' | h'
    · have := hpair i j h' hjK
      rw [← h, sub_self, hdist0] at this; linarith
    · have := hpair j i h' hiK
      rw [h, sub_self, hdist0] at this; linarith
  have hone : ∀ j ∈ range (K + 1), 1 ≤ j → δ ≤ 1 - rho x j := by
    intro j hj hj1
    have hjK : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
    have := (le_dist1_iff δ _).1 (hx j (mem_Icc.2 ⟨hj1, hjK⟩))
    unfold rho; linarith [this.2]
  let T : Finset ℝ := insert 1 ((range (K + 1)).image (rho x))
  have hsepT : ∀ a ∈ T, ∀ b ∈ T, a < b → δ ≤ b - a := by
    intro a ha b hb hab
    simp only [T, mem_insert, mem_image] at ha hb
    rcases hb with rfl | ⟨j, hj, rfl⟩
    · rcases ha with rfl | ⟨i, hi, rfl⟩
      · exact absurd hab (lt_irrefl _)
      · by_cases hi0 : i = 0
        · subst hi0; rw [hρ0]; linarith
        · exact hone i hi (by omega)
    · rcases ha with rfl | ⟨i, hi, rfl⟩
      · exact absurd hab (not_lt.2 (hρ_lt j).le)
      · exact hsep_img i hi j hj hab
  have hK0 : 0 ∈ range (K + 1) := by simp
  have hK1 : 1 ∈ range (K + 1) := by simp; omega
  let Sle := (range (K + 1)).filter (fun j => rho x j ≤ rho x 1)
  let Sgt := (range (K + 1)).filter (fun j => ¬ rho x j ≤ rho x 1)
  have hcard : Sle.card + Sgt.card = K + 1 := by
    have := Finset.card_filter_add_card_filter_not (s := range (K + 1)) (fun j => rho x j ≤ rho x 1)
    rw [card_range] at this; exact this
  have hle2 : 2 ≤ Sle.card := by
    have h2 : ({0, 1} : Finset ℕ) ⊆ Sle := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [Sle, mem_filter]
      rcases hj with rfl | rfl
      · exact ⟨hK0, by rw [hρ0, hρ1]; exact Int.fract_nonneg x⟩
      · exact ⟨hK1, le_refl _⟩
    have := Finset.card_le_card h2
    simpa using this
  -- lower bound
  have hA : (Sle.card : ℝ) * δ ≤ rho x 1 - 0 + δ := by
    have hAcard : (Sle.image (rho x)).card = Sle.card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj h
      simp only [Sle, coe_filter, Set.mem_setOf_eq] at hi hj
      exact hinj i hi.1 j hj.1 h
    rw [← hAcard]
    apply sep_card δ hδ.le _ (rho x 1) 0 (hρ_nn 1)
    · intro a ha b hb hab
      apply hsepT a _ b _ hab
      · simp only [Sle, mem_image, mem_filter] at ha
        obtain ⟨j, ⟨hj, _⟩, rfl⟩ := ha
        exact mem_insert_of_mem (mem_image_of_mem _ hj)
      · simp only [Sle, mem_image, mem_filter] at hb
        obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hb
        exact mem_insert_of_mem (mem_image_of_mem _ hj)
    · intro a ha
      simp only [Sle, mem_image, mem_filter] at ha
      obtain ⟨j, ⟨_, hj⟩, rfl⟩ := ha
      exact ⟨hρ_nn j, hj⟩
  -- upper bound
  have hB : (Sgt.card : ℝ) * δ + 2 * δ ≤ 1 - rho x 1 + δ := by
    let B : Finset ℝ := insert (rho x 1) (insert 1 (Sgt.image (rho x)))
    have h1B : rho x 1 ∉ insert 1 (Sgt.image (rho x)) := by
      simp only [mem_insert, mem_image, not_or, not_exists, not_and]
      refine ⟨(hρ_lt 1).ne, fun j hj hjr => ?_⟩
      simp only [Sgt, mem_filter] at hj
      exact hj.2 hjr.le
    have h2B : (1 : ℝ) ∉ Sgt.image (rho x) := by
      simp only [mem_image, not_exists, not_and]
      intro j _ hj; exact (hρ_lt j).ne hj
    have hBcard : B.card = Sgt.card + 2 := by
      simp only [B]
      rw [Finset.card_insert_of_notMem h1B, Finset.card_insert_of_notMem h2B,
        Finset.card_image_of_injOn]
      intro i hi j hj h
      simp only [Sgt, coe_filter, Set.mem_setOf_eq] at hi hj
      exact hinj i hi.1 j hj.1 h
    have hBT : ∀ b ∈ B, b ∈ T := by
      intro b hb
      simp only [B, mem_insert, mem_image] at hb
      rcases hb with rfl | rfl | ⟨j, hj, rfl⟩
      · exact mem_insert_of_mem (mem_image_of_mem _ hK1)
      · exact mem_insert_self _ _
      · simp only [Sgt, mem_filter] at hj
        exact mem_insert_of_mem (mem_image_of_mem _ hj.1)
    have := sep_card δ hδ.le B 1 (rho x 1) (hρ_lt 1).le
      (fun a ha b hb hab => hsepT a (hBT a ha) b (hBT b hb) hab) (by
        intro b hb
        simp only [B, mem_insert, mem_image] at hb
        rcases hb with rfl | rfl | ⟨j, hj, rfl⟩
        · exact ⟨le_rfl, (hρ_lt 1).le⟩
        · exact ⟨(hρ_lt 1).le, le_rfl⟩
        · simp only [Sgt, mem_filter] at hj
          exact ⟨(not_le.1 hj.2).le, (hρ_lt j).le⟩)
    rw [hBcard] at this; push_cast at this; linarith
  refine ⟨Sle.card - 1, by omega, by omega, ?_, ?_⟩
  · have : ((Sle.card - 1 : ℕ) : ℝ) = (Sle.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, ← hρ1]; linarith
  · have hc : (Sgt.card : ℝ) = K + 1 - Sle.card := by
      have : (Sle.card : ℝ) + Sgt.card = K + 1 := by exact_mod_cast hcard
      linarith
    have : ((Sle.card - 1 : ℕ) : ℝ) = (Sle.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, ← hρ1]
    rw [hc] at hB
    nlinarith

/-- Numerical consequences of (E) for `K ≥ 2`, in the variable `u = 1/(4(K+1))`. -/
lemma eps_facts (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε0 : 0 < ε)
    (hεK : ε ≤ 1 / (2 * ((K : ℝ) + 1) * (K : ℝ) ^ 3)) :
    ε * (16 * ((K : ℝ) + 1)) ≤ 1 ∧ (K : ℝ) * K * ε * (4 * ((K : ℝ) + 1)) ≤ 1 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h1 : ε * (2 * ((K : ℝ) + 1) * (K : ℝ) ^ 3) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hεK; exact hεK
  have hw : 0 ≤ (K : ℝ) ^ 2 * ε * ((K : ℝ) + 1) := by positivity
  have h2 : 2 * ((K : ℝ) ^ 2 * ε * ((K : ℝ) + 1)) * K ≤ 1 := by nlinarith
  have h3 : 4 * ((K : ℝ) ^ 2 * ε * ((K : ℝ) + 1)) ≤ 1 := by
    nlinarith [mul_nonneg hw (sub_nonneg.2 hKr)]
  have hε1 : 0 ≤ ε * ((K : ℝ) + 1) := by positivity
  constructor
  · nlinarith [mul_nonneg hε1 (sub_nonneg.2 (show (4 : ℝ) ≤ (K : ℝ) ^ 2 by nlinarith))]
  · nlinarith

lemma block_fwd_core (K : ℕ) (hK2 : 2 ≤ K) (ε u : ℝ) (hε0 : 0 < ε) (hu0 : 0 < u)
    (hMu : 4 * u * ((K : ℝ) + 1) = 1) (hεu : ε ≤ u / 4) (hKε : (K : ℝ) * K * ε ≤ u)
    (N : ℕ) (hN1 : 1 ≤ N) (hNK : N ≤ K) (n : ℤ) (θ : ℝ) (hθ : |θ| ≤ K * ε) (x : ℝ)
    (hxe : x = N / ((K : ℝ) + 1) + θ + n)
    (hx : ∀ j ∈ Icc 1 K, 1 / ((K : ℝ) + 1) - ε ≤ dist1 ((j : ℝ) * x)) :
    N ∈ Uset K ∧ θ ∈ Iblk K N ε := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMr : (3 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  have hu12 : u ≤ 1 / 12 := by nlinarith
  have h1M : 1 / ((K : ℝ) + 1) = 4 * u := by
    rw [div_eq_iff hMne]; linarith
  have hj : ∀ j : ℕ, j ≤ K → |(j : ℝ) * θ| ≤ u := by
    intro j hjK
    rw [abs_mul, Nat.abs_cast]
    calc (j : ℝ) * |θ| ≤ (K : ℝ) * (K * ε) :=
          mul_le_mul (by exact_mod_cast hjK) hθ (abs_nonneg _) (by positivity)
      _ = K * K * ε := by ring
      _ ≤ u := hKε
  subst hxe
  have hcop : Nat.Coprime N (K + 1) := by
    by_contra hnc
    have hd1 : Nat.gcd N (K + 1) ≠ 1 := hnc
    have hdpos : 0 < Nat.gcd N (K + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨N', hN'⟩ := Nat.gcd_dvd_left N (K + 1)
    obtain ⟨j, hjM⟩ := Nat.gcd_dvd_right N (K + 1)
    generalize Nat.gcd N (K + 1) = d at hd1 hdpos hN' hjM
    have hd2 : 2 ≤ d := by omega
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h] at hjM; omega
      · exact h
    have hjK : j ≤ K := by nlinarith
    have hMr' : ((K : ℝ) + 1) = d * j := by exact_mod_cast hjM
    have hN'r : (N : ℝ) = d * N' := by exact_mod_cast hN'
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
    have hq : (j : ℝ) * (N / ((K : ℝ) + 1)) = N' := by
      rw [hMr', hN'r]; field_simp
    have key : (j : ℝ) * (N / ((K : ℝ) + 1) + θ + n) = (j : ℝ) * θ + ((N' + j * n : ℤ) : ℝ) := by
      push_cast; rw [mul_add, mul_add, hq]; ring
    have h := hx j (mem_Icc.2 ⟨hj1, hjK⟩)
    rw [key, dist1_add_int, dist1_of_abs_le ((hj j hjK).trans (by linarith))] at h
    have := hj j hjK
    rw [h1M] at h
    linarith
  refine ⟨mem_filter.2 ⟨mem_Icc.2 ⟨hN1, hNK⟩, hcop⟩, ?_⟩
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  generalize hjdef : invMod (K + 1) N = j at hj1 hjM hmod
  unfold Iblk
  rw [hjdef]
  have hc : N * j = (K + 1) * (N * j / (K + 1)) + 1 := by
    have := Nat.div_add_mod (N * j) (K + 1)
    rw [hmod] at this; linarith
  generalize N * j / (K + 1) = c at hc
  have hNj : (N : ℝ) * j = ((K : ℝ) + 1) * c + 1 := by exact_mod_cast hc
  have hjK : j ≤ K := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
  constructor
  · -- left end
    have key : (j : ℝ) * (N / ((K : ℝ) + 1) + θ + n) =
        (1 / ((K : ℝ) + 1) + j * θ) + ((c + j * n : ℤ) : ℝ) := by
      have : (j : ℝ) * (N / ((K : ℝ) + 1)) = c + 1 / ((K : ℝ) + 1) := by
        rw [show (j : ℝ) * (N / ((K : ℝ) + 1)) = ((N : ℝ) * j) / ((K : ℝ) + 1) by ring, hNj,
          add_div, mul_div_cancel_left₀ _ hMne]
      push_cast; rw [mul_add, mul_add, this]; ring
    have h := hx j (mem_Icc.2 ⟨hj1, hjK⟩)
    have hz := hj j hjK
    rw [abs_le] at hz
    rw [key, dist1_add_int, dist1_of_abs_le (by rw [abs_le, h1M]; constructor <;> linarith),
      abs_of_nonneg (by rw [h1M]; linarith), h1M] at h
    rw [div_le_iff₀ hjr]; nlinarith
  · -- right end
    have hj2 : ((K + 1 - j : ℕ) : ℝ) = (K : ℝ) + 1 - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hj2K : K + 1 - j ≤ K := by omega
    have hj2pos : (0 : ℝ) < ((K + 1 - j : ℕ) : ℝ) := by
      have : 0 < K + 1 - j := by omega
      exact_mod_cast this
    have key : ((K + 1 - j : ℕ) : ℝ) * (N / ((K : ℝ) + 1) + θ + n) =
        (-(1 / ((K : ℝ) + 1) - ((K + 1 - j : ℕ) : ℝ) * θ)) + ((N - c + (K + 1 - j : ℕ) * n : ℤ) : ℝ) := by
      have : ((K + 1 - j : ℕ) : ℝ) * (N / ((K : ℝ) + 1)) = N - c - 1 / ((K : ℝ) + 1) := by
        rw [hj2, show ((K : ℝ) + 1 - j) * (N / ((K : ℝ) + 1)) =
          ((N : ℝ) * ((K : ℝ) + 1) - N * j) / ((K : ℝ) + 1) by ring, hNj]
        field_simp; ring
      push_cast; rw [mul_add, mul_add, this]; ring
    have h := hx (K + 1 - j) (mem_Icc.2 ⟨by omega, hj2K⟩)
    have hz := hj (K + 1 - j) hj2K
    rw [abs_le] at hz
    rw [key, dist1_add_int, dist1_neg, dist1_of_abs_le (by rw [abs_le, h1M]; constructor <;> linarith),
      abs_of_nonneg (by rw [h1M]; linarith), h1M] at h
    rw [le_div_iff₀ hj2pos]; nlinarith

lemma block_bwd (K : ℕ) (hK2 : 2 ≤ K) (ε u : ℝ) (hε0 : 0 < ε) (hu0 : 0 < u)
    (hMu : 4 * u * ((K : ℝ) + 1) = 1) (hεu : ε ≤ u / 4) (hKε : (K : ℝ) * K * ε ≤ u)
    (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (hθ : θ ∈ Iblk K a ε) (n : ℤ) (x : ℝ)
    (hxe : x = a / ((K : ℝ) + 1) + θ + n) :
    ∀ j ∈ Icc 1 K, 1 / ((K : ℝ) + 1) - ε ≤ dist1 ((j : ℝ) * x) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMr : (3 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  have hu12 : u ≤ 1 / 12 := by nlinarith
  have h1M : 1 / ((K : ℝ) + 1) = 4 * u := by
    rw [div_eq_iff hMne]; linarith
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  generalize hjdef : invMod (K + 1) a = j1 at hj1 hjM hmod hθ
  unfold Iblk at hθ
  rw [hjdef] at hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  have hj1r : (1 : ℝ) ≤ j1 := by exact_mod_cast hj1
  have hj2r : ((K + 1 - j1 : ℕ) : ℝ) = (K : ℝ) + 1 - j1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hj2pos : (0 : ℝ) < ((K + 1 - j1 : ℕ) : ℝ) := by
    have : 0 < K + 1 - j1 := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (by linarith)] at hθ1
  rw [le_div_iff₀ hj2pos] at hθ2
  have hθabs : |θ| ≤ ε := by
    rw [abs_le]
    constructor
    · by_cases h : 0 ≤ θ
      · linarith
      · push Not at h; nlinarith
    · by_cases h : θ ≤ 0
      · linarith
      · push Not at h
        have hj2ge : (1 : ℝ) ≤ ((K + 1 - j1 : ℕ) : ℝ) := by
          have : 1 ≤ K + 1 - j1 := by omega
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonneg_left hj2ge h.le]
  have hjθ : ∀ j : ℕ, j ≤ K → |(j : ℝ) * θ| ≤ u := by
    intro j hjK
    rw [abs_mul, Nat.abs_cast]
    have hjr : (j : ℝ) ≤ K := by exact_mod_cast hjK
    calc (j : ℝ) * |θ| ≤ (K : ℝ) * ε := mul_le_mul hjr hθabs (abs_nonneg _) (by positivity)
      _ ≤ K * K * ε * 1 := by nlinarith
      _ ≤ u := by linarith
  intro j hj
  rw [mem_Icc] at hj
  obtain ⟨hjlo, hjhi⟩ := hj
  have hjr : (j : ℝ) ≤ K := by exact_mod_cast hjhi
  have hz := hjθ j hjhi
  rw [abs_le] at hz
  -- the residue of j * a
  have hja := Nat.div_add_mod (j * a) (K + 1)
  have hρlt := Nat.mod_lt (j * a) (show K + 1 > 0 by omega)
  generalize hρdef : j * a % (K + 1) = ρ at hja hρlt
  generalize j * a / (K + 1) = q at hja
  have hjar : (j : ℝ) * a = ((K : ℝ) + 1) * q + ρ := by exact_mod_cast hja.symm
  have hkey : (j : ℝ) * x = ((ρ : ℝ) / ((K : ℝ) + 1) + j * θ) + ((q + j * n : ℤ) : ℝ) := by
    rw [hxe]; push_cast
    have : (j : ℝ) * (a / ((K : ℝ) + 1)) = q + ρ / ((K : ℝ) + 1) := by
      rw [show (j : ℝ) * (a / ((K : ℝ) + 1)) = ((j : ℝ) * a) / ((K : ℝ) + 1) by ring, hjar,
        add_div, mul_div_cancel_left₀ _ hMne]
    rw [mul_add, mul_add, this]; ring
  have hρM : (ρ : ℝ) / ((K : ℝ) + 1) = 4 * u * ρ := by
    rw [div_eq_iff hMne]
    have : (ρ : ℝ) = ρ * (4 * u * ((K : ℝ) + 1)) := by rw [hMu, mul_one]
    linarith
  rw [hkey, dist1_add_int, hρM, h1M]
  by_cases hρ0 : ρ = 0
  · exfalso
    subst hρ0
    have hdvd : (K + 1) ∣ j * a := ⟨q, by linarith⟩
    have h1 := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    have h2 := Nat.le_of_dvd (by omega) h1
    omega
  by_cases hρ1 : ρ = 1
  · subst hρ1
    have hjj : j = j1 := by
      have h1 : a * j ≡ a * j1 [MOD (K + 1)] := by
        unfold Nat.ModEq
        rw [mul_comm a j, hρdef, hmod]
      have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hjM] at h2
    subst hjj
    simp only [Nat.cast_one]
    rw [dist1_of_abs_le (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    linarith
  by_cases hρK : ρ = K
  · subst hρK
    have hjj : j + j1 = ρ + 1 := by
      have hdvd : (ρ + 1) ∣ a * (j + j1) := by
        apply Nat.dvd_of_mod_eq_zero
        rw [mul_add, Nat.add_mod, mul_comm a j, hρdef, hmod, Nat.mod_self]
      have h1 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
      obtain ⟨k, hk⟩ := h1
      rcases k with _ | _ | k
      · simp at hk; omega
      · simpa using hk
      · exfalso; nlinarith
    have hj' : (j : ℝ) = (ρ : ℝ) + 1 - j1 := by
      have := congrArg (Nat.cast : ℕ → ℝ) hjj; push_cast at this; linarith
    have hθ2' : θ * ((j : ℝ)) ≤ ε := by rw [hj']; rw [hj2r] at hθ2; exact hθ2
    have hy : 4 * u * (ρ : ℝ) + j * θ = (-(4 * u - j * θ)) + ((1 : ℤ) : ℝ) := by
      push_cast; linarith
    rw [hy, dist1_add_int, dist1_neg, dist1_of_abs_le (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast (show 2 ≤ ρ by omega)
    have hρ3 : (ρ : ℝ) + 1 ≤ K := by exact_mod_cast (show ρ + 1 ≤ K by omega)
    have hu2 : 2 * u ≤ u * ρ := by have := mul_le_mul_of_nonneg_left hρ2 hu0.le; linarith
    have hu3 : u * ρ + u ≤ u * K := by have := mul_le_mul_of_nonneg_left hρ3 hu0.le; linarith
    have hyl : 0 ≤ 4 * u * (ρ : ℝ) + j * θ := by linarith
    have hyr : 4 * u * (ρ : ℝ) + j * θ < 1 := by linarith
    rw [dist1_eq_min, Int.fract_eq_self.2 ⟨hyl, hyr⟩, le_min_iff]
    constructor <;> linarith

lemma invMod_two_one : invMod 2 1 = 1 := by
  obtain ⟨h1, h2, _⟩ := invMod_spec (M := 2) (a := 1) (by norm_num) (Nat.coprime_one_left _)
  omega

lemma Uset_one : Uset 1 = {1} := by decide

lemma block_K1 (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 4) :
    Fset 1 (1 / (((1 : ℕ) : ℝ) + 1) - ε) =
      {x | ∃ a ∈ Uset 1, ∃ n : ℤ, ∃ θ ∈ Iblk 1 a ε, x = a / (((1 : ℕ) : ℝ) + 1) + θ + n} := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    have h := hx 1 (mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    rw [Nat.cast_one, one_mul, le_dist1_iff] at h
    refine ⟨1, by rw [Uset_one]; simp, ⌊x⌋, Int.fract x - 1 / 2, ?_, ?_⟩
    · unfold Iblk
      rw [invMod_two_one, Set.mem_Icc]
      norm_num
      constructor <;> linarith [h.1, h.2]
    · have := Int.floor_add_fract x
      norm_num
  · rintro ⟨a, ha, n, θ, hθ, rfl⟩
    rw [Uset_one, mem_singleton] at ha
    subst ha
    intro j hj
    have hj1 : j = 1 := by simpa using hj
    subst hj1
    unfold Iblk at hθ
    rw [invMod_two_one, Set.mem_Icc] at hθ
    norm_num at hθ ⊢
    have e : (1 : ℝ) / 2 + θ + n = (1 / 2 + θ) + (n : ℝ) := by ring
    have key : 1 / 2 - ε ≤ dist1 (1 / 2 + θ) := by
      rw [le_dist1_iff, Int.fract_eq_self.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      constructor <;> linarith [hθ.1, hθ.2]
    rw [e, dist1_add_int]; linarith

/-- **Lemma 1 (block lemma).**  Let `K ≥ 1`, `M = K+1`, `ε = 1/M - δ` with hypothesis (E).  Then
`{x | δ ≤ dist1 (j x) for 1 ≤ j ≤ K}` is the union over `a ∈ U` of `a/M + I(a) + ℤ`. -/
theorem block_lemma (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hE : EHyp K ε) :
    Fset K (1 / ((K : ℝ) + 1) - ε) =
      {x | ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ ∈ Iblk K a ε, x = a / ((K : ℝ) + 1) + θ + n} := by
  by_cases h1 : K = 1
  · subst h1; exact block_K1 ε hE.1 (hE.2.1 rfl)
  have hK2 : 2 ≤ K := by omega
  obtain ⟨hε0, _, hεK⟩ := hE
  have hεK := hεK hK2
  obtain ⟨hf1, hf2⟩ := eps_facts K hK2 ε hε0 hεK
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hMne : ((K : ℝ) + 1) ≠ 0 := hMpos.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (4 * ((K : ℝ) + 1)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hMu : 4 * u * ((K : ℝ) + 1) = 1 := by rw [hu]; field_simp
  have hεu : ε ≤ u / 4 := by
    have : u / 4 = 1 / (16 * ((K : ℝ) + 1)) := by rw [hu]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]; exact hf1
  have hKε : (K : ℝ) * K * ε ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]; exact hf2
  have hu12 : u ≤ 1 / 12 := by nlinarith
  have h1M : 1 / ((K : ℝ) + 1) = 4 * u := by rw [div_eq_iff hMne]; linarith
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    obtain ⟨N, hN1, hNK, hlo, hhi⟩ := gap_position K hK (1 / ((K : ℝ) + 1) - ε)
      (by rw [h1M]; linarith) (by rw [h1M]; linarith) x hx
    rw [h1M] at hlo hhi
    have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNrK : (N : ℝ) ≤ K := by exact_mod_cast hNK
    have hNM : (N : ℝ) / ((K : ℝ) + 1) = 4 * u * N := by
      rw [div_eq_iff hMne]
      have : (N : ℝ) = N * (4 * u * ((K : ℝ) + 1)) := by rw [hMu, mul_one]
      linarith
    have h3 := mul_le_mul_of_nonneg_right hNrK hε0.le
    have h4 := mul_le_mul_of_nonneg_right hNr1 hε0.le
    have hθb : |Int.fract x - (N : ℝ) / ((K : ℝ) + 1)| ≤ K * ε := by
      rw [hNM, abs_le]; constructor <;> nlinarith
    have hxe : x = N / ((K : ℝ) + 1) + (Int.fract x - (N : ℝ) / ((K : ℝ) + 1)) + (⌊x⌋ : ℤ) := by
      have := Int.floor_add_fract x; push_cast; linarith
    obtain ⟨hU, hI⟩ := block_fwd_core K hK2 ε u hε0 hu0 hMu hεu hKε N hN1 hNK ⌊x⌋
      (Int.fract x - (N : ℝ) / ((K : ℝ) + 1)) hθb x hxe hx
    exact ⟨N, hU, ⌊x⌋, _, hI, hxe⟩
  · rintro ⟨a, ha, n, θ, hθ, rfl⟩
    exact block_bwd K hK2 ε u hε0 hu0 hMu hεu hKε a ha θ hθ n _ rfl

/-! ### Section 3: chains -/

lemma pow_g (K i : ℕ) : ∃ m : ℕ, ((K : ℝ) + 2) ^ i = 1 + ((K : ℝ) + 1) * m := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨1 + m * (K + 2), by rw [pow_succ, hm]; push_cast; ring⟩

lemma Iblk_facts (K a : ℕ) (ε : ℝ) (hε : 0 < ε) (hK : 1 ≤ K) (ha : a ∈ Uset K) :
    (∀ θ ∈ Iblk K a ε, |θ| ≤ ε) ∧
      (∀ θ ∈ Iblk K a ε, ∀ f : ℝ, 0 ≤ f → f ≤ 1 → f * θ ∈ Iblk K a ε) := by
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨_, hcop⟩ := ha
  obtain ⟨hj1, hjM, _⟩ := invMod_spec (M := K + 1) (by omega) hcop
  have hj1r : (1 : ℝ) ≤ (invMod (K + 1) a : ℕ) := by exact_mod_cast hj1
  have hj2r : (1 : ℝ) ≤ ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) := by
    have : 1 ≤ K + 1 - invMod (K + 1) a := by omega
    exact_mod_cast this
  have hlo : -ε ≤ -ε / (invMod (K + 1) a : ℕ) := by
    rw [neg_div]; have := div_le_self hε.le hj1r; linarith
  have hlo0 : -ε / (invMod (K + 1) a : ℕ) ≤ 0 := by
    rw [neg_div]; have : 0 ≤ ε / (invMod (K + 1) a : ℕ) := by positivity
    linarith
  have hhi : ε / ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) ≤ ε := div_le_self hε.le hj2r
  have hhi0 : 0 ≤ ε / ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) := by positivity
  constructor
  · intro θ hθ
    unfold Iblk at hθ
    rw [Set.mem_Icc] at hθ
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  · intro θ hθ f hf0 hf1
    unfold Iblk at hθ ⊢
    rw [Set.mem_Icc] at hθ ⊢
    obtain ⟨h1, h2⟩ := hθ
    by_cases h : 0 ≤ θ
    · constructor
      · nlinarith
      · nlinarith
    · push Not at h
      constructor
      · nlinarith
      · nlinarith

/-- **Lemma 2 (chain lemma).**  With `g = K+2`, all of `y g^i`, `0 ≤ i ≤ k`, lie in `F_δ` iff
`y ∈ a/M + I(a)/g^k + ℤ` for some `a ∈ U`; here `I(a)/g^k` is written as
`{θ | g^k θ ∈ I(a)}`. -/
theorem chain_lemma (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hE : EHyp K ε) (k : ℕ) (y : ℝ) :
    (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
        y = a / ((K : ℝ) + 1) + θ + n := by
  have hε0 : 0 < ε := hE.1
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  have hg1 : (1 : ℝ) ≤ (K : ℝ) + 2 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by linarith
  -- the equation behind every step
  have hshift : ∀ (a : ℕ) (n : ℤ) (θ : ℝ) (i : ℕ), ∃ z : ℤ,
      ((a : ℝ) / ((K : ℝ) + 1) + θ + n) * ((K : ℝ) + 2) ^ i =
        a / ((K : ℝ) + 1) + ((K : ℝ) + 2) ^ i * θ + z := by
    intro a n θ i
    obtain ⟨m, hm⟩ := pow_g K i
    refine ⟨a * m + ((K : ℤ) + 2) ^ i * n, ?_⟩
    have e1 : (a : ℝ) / ((K : ℝ) + 1) * ((K : ℝ) + 2) ^ i = a / ((K : ℝ) + 1) + a * m := by
      rw [hm]; field_simp
    push_cast
    linear_combination e1
  constructor
  · have main : ∀ k : ℕ, (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) →
        ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
          y = a / ((K : ℝ) + 1) + θ + n := by
      intro k
      induction k with
      | zero =>
        intro h
        have h0 := h 0 le_rfl
        rw [pow_zero, mul_one, block_lemma K hK ε hE] at h0
        obtain ⟨a, ha, n, θ, hθ, he⟩ := h0
        exact ⟨a, ha, n, θ, by simpa using hθ, he⟩
      | succ k ih =>
        intro h
        obtain ⟨a, ha, n, θ, hθ, hy⟩ := ih (fun i hi => h i (by omega))
        have h2 := h (k + 1) le_rfl
        rw [block_lemma K hK ε hE] at h2
        obtain ⟨b, hb, n', θ', hθ', he⟩ := h2
        obtain ⟨hIa, _⟩ := Iblk_facts K a ε hε0 hK ha
        obtain ⟨hIb, _⟩ := Iblk_facts K b ε hε0 hK hb
        have hθk := hIa _ hθ
        have hθ'b := hIb _ hθ'
        refine ⟨a, ha, n, θ, ?_, hy⟩
        obtain ⟨z, hz⟩ := hshift a n θ (k + 1)
        rw [← hy] at hz
        have hDeq : ((K : ℝ) + 2) ^ (k + 1) * θ - θ' =
            ((b : ℝ) - a) / ((K : ℝ) + 1) + ((n' - z : ℤ) : ℝ) := by
          push_cast
          have : ((b : ℝ) - a) / ((K : ℝ) + 1) = b / ((K : ℝ) + 1) - a / ((K : ℝ) + 1) := sub_div _ _ _
          linarith
        generalize n' - z = r at hDeq
        have hDb : |((K : ℝ) + 2) ^ (k + 1) * θ - θ'| ≤ ((K : ℝ) + 3) * ε := by
          have h1 : |((K : ℝ) + 2) ^ (k + 1) * θ| ≤ ((K : ℝ) + 2) * ε := by
            rw [pow_succ, mul_comm (((K : ℝ) + 2) ^ k) ((K : ℝ) + 2), mul_assoc, abs_mul,
              abs_of_pos hgpos]
            exact mul_le_mul_of_nonneg_left hθk hgpos.le
          calc _ ≤ |((K : ℝ) + 2) ^ (k + 1) * θ| + |θ'| := abs_sub _ _
            _ ≤ ((K : ℝ) + 2) * ε + ε := add_le_add h1 hθ'b
            _ = ((K : ℝ) + 3) * ε := by ring
        have hD0 : ((K : ℝ) + 2) ^ (k + 1) * θ - θ' = 0 ∧ b = a := by
          by_cases hK1 : K = 1
          · have ha1 : a = 1 := by rw [hK1, Uset_one] at ha; simpa using ha
            have hb1 : b = 1 := by rw [hK1, Uset_one] at hb; simpa using hb
            have hKr1 : (K : ℝ) = 1 := by exact_mod_cast hK1
            have hε4 := hE.2.1 hK1
            have hrr : (r : ℝ) = ((K : ℝ) + 2) ^ (k + 1) * θ - θ' := by
              rw [hDeq, ha1, hb1]; simp
            have hr1 : |(r : ℝ)| < 1 := by rw [hrr]; rw [hKr1] at hDb ⊢; linarith
            have hr0 : r = 0 := by
              have : |r| < 1 := by exact_mod_cast hr1
              exact Int.abs_lt_one_iff.1 this
            refine ⟨?_, by rw [ha1, hb1]⟩
            rw [← hrr, hr0]; simp
          · have hK2 : 2 ≤ K := by omega
            obtain ⟨hf1, hf2⟩ := eps_facts K hK2 ε hε0 (hE.2.2 hK2)
            have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
            have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
            have hεM : 0 ≤ ε * ((K : ℝ) + 1) := by positivity
            have h3 : (K : ℝ) + 3 ≤ 2 * ((K : ℝ) * K) := by nlinarith
            have hsmall : ((K : ℝ) + 3) * ε * ((K : ℝ) + 1) < 1 := by
              have := mul_le_mul_of_nonneg_right h3 hεM
              nlinarith
            -- t = D * M is an integer of absolute value < 1
            simp only [Uset, mem_filter, mem_Icc] at ha hb
            have hDM : (((b : ℤ) - a + ((K : ℤ) + 1) * r : ℤ) : ℝ) =
                (((K : ℝ) + 2) ^ (k + 1) * θ - θ') * ((K : ℝ) + 1) := by
              rw [hDeq]; push_cast; field_simp
            have habs : |(((b : ℤ) - a + ((K : ℤ) + 1) * r : ℤ) : ℝ)| < 1 := by
              rw [hDM, abs_mul, abs_of_pos hMpos]
              calc _ ≤ ((K : ℝ) + 3) * ε * ((K : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right hDb hMpos.le
                _ < 1 := hsmall
            have ht0 : (b : ℤ) - a + ((K : ℤ) + 1) * r = 0 := by
              have : |(b : ℤ) - a + ((K : ℤ) + 1) * r| < 1 := by exact_mod_cast habs
              exact Int.abs_lt_one_iff.1 this
            have hba : (b : ℤ) - a = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd (m := (K : ℤ) + 1)
              · exact ⟨-r, by linarith⟩
              · rw [abs_lt]; constructor <;> omega
            have hr0 : r = 0 := by
              rw [hba] at ht0
              have : ((K : ℤ) + 1) * r = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h
              · omega
              · exact h
            have hbaN : b = a := by omega
            refine ⟨?_, hbaN⟩
            rw [hDeq, hr0, hbaN]; simp
        obtain ⟨hD, hba⟩ := hD0
        subst hba
        have : ((K : ℝ) + 2) ^ (k + 1) * θ = θ' := by linarith
        rw [this]; exact hθ'
    exact main k
  · rintro ⟨a, ha, n, θ, hθ, rfl⟩ i hi
    rw [block_lemma K hK ε hE]
    obtain ⟨z, hz⟩ := hshift a n θ i
    refine ⟨a, ha, z, ((K : ℝ) + 2) ^ i * θ, ?_, hz⟩
    obtain ⟨_, hscale⟩ := Iblk_facts K a ε hε0 hK ha
    have hgk : ((K : ℝ) + 2) ^ k = ((K : ℝ) + 2) ^ i * ((K : ℝ) + 2) ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    have hpos : (0 : ℝ) < ((K : ℝ) + 2) ^ (k - i) := by positivity
    have hf1 : 1 / ((K : ℝ) + 2) ^ (k - i) ≤ 1 := by
      rw [div_le_one hpos]; exact one_le_pow₀ hg1
    have := hscale _ hθ (1 / ((K : ℝ) + 2) ^ (k - i)) (by positivity) hf1
    have e : 1 / ((K : ℝ) + 2) ^ (k - i) * (((K : ℝ) + 2) ^ k * θ) = ((K : ℝ) + 2) ^ i * θ := by
      rw [hgk]; field_simp
    rwa [e] at this

/-! ### Section 4: the reduction from PARTITION -/

/-- The block `B(c,k) = {c j g^i : 1 ≤ j ≤ K, 0 ≤ i ≤ k}` of speeds, `g = K+2`. -/
def Bset (K c k : ℕ) : Finset ℕ :=
  ((Icc 1 K) ×ˢ (range (k + 1))).image (fun p => c * p.1 * (K + 2) ^ p.2)

lemma Bset_iff (K c k : ℕ) (δ t : ℝ) :
    (∀ v ∈ Bset K c k, δ ≤ dist1 (t * v)) ↔
      ∀ i ≤ k, (t * c) * ((K : ℝ) + 2) ^ i ∈ Fset K δ := by
  constructor
  · intro h i hi j hj
    have := h (c * j * (K + 2) ^ i) (by
      simp only [Bset, mem_image, mem_product, mem_range]
      exact ⟨(j, i), ⟨hj, by omega⟩, rfl⟩)
    have e : t * (((c * j * (K + 2) ^ i : ℕ)) : ℝ) = (j : ℝ) * (t * c * ((K : ℝ) + 2) ^ i) := by
      push_cast; ring
    rw [e] at this; exact this
  · intro h v hv
    simp only [Bset, mem_image, mem_product, mem_range] at hv
    obtain ⟨⟨j, i⟩, ⟨hj, hi⟩, rfl⟩ := hv
    have := h i (by omega) j hj
    have e : t * (((c * j * (K + 2) ^ i : ℕ)) : ℝ) = (j : ℝ) * (t * c * ((K : ℝ) + 2) ^ i) := by
      push_cast; ring
    rw [e]; exact this

/-- PARTITION: signs `σ_i = ±1` with `∑ σ_i a_i = 0`. -/
def PartitionYes (a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ σ : ℕ → ℤ, (∀ i ∈ Icc 1 m, σ i = 1 ∨ σ i = -1) ∧ ∑ i ∈ Icc 1 m, σ i * (a i : ℤ) = 0

/-- The condition `C(c,k)` at time `t`. -/
def CondC (K : ℕ) (ε t : ℝ) (c k : ℕ) : Prop :=
  ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
    t * c = a / ((K : ℝ) + 1) + θ + n

/-- The data of the reduction of Section 4, with the arithmetic facts (F1)-(F4) of the note as
hypotheses (fields).  `mo i` is `m_i`, `β i` is `β_i = a_i n_i`, `T = A + q`; `k0, ki, ku` are the
chain depths; `η k = ε / g^k`. -/
structure NPData where
  K : ℕ
  hK : 1 ≤ K
  ε : ℝ
  hE : EHyp K ε
  m : ℕ
  a : ℕ → ℕ
  T : ℕ
  mo : ℕ → ℕ
  β : ℕ → ℕ
  k0 : ℕ
  ki : ℕ → ℕ
  ku : ℕ
  /-- (F1) `m_i ≡ 1 (mod M)`. -/
  hmo1 : ∀ i ∈ Icc 1 m, mo i % (K + 1) = 1
  /-- (F1) pairwise coprime moduli. -/
  hmocop : ∀ i ∈ Icc 1 m, ∀ j ∈ Icc 1 m, i ≠ j → Nat.Coprime (mo i) (mo j)
  /-- (F1) `M ∣ β_i`. -/
  hβM : ∀ i ∈ Icc 1 m, (K + 1) ∣ β i
  /-- (F4). -/
  hF4 : ∀ i ∈ Icc 1 m, (β i : ℝ) / (((K : ℝ) + 1) * mo i) =
    (a i : ℝ) / (((K : ℝ) + 1) * T) * (1 - 1 / (mo i : ℝ))
  /-- `T > A`. -/
  hT : ∑ i ∈ Icc 1 m, a i < T
  /-- `1 ≤ η_i M m_i`. -/
  hηi : ∀ i ∈ Icc 1 m, 1 ≤ ε / ((K : ℝ) + 2) ^ (ki i) * ((K : ℝ) + 1) * mo i
  /-- (F2). -/
  hF2 : ∀ i ∈ Icc 1 m, ε / ((K : ℝ) + 2) ^ (ki i) * ((K : ℝ) + 1) * mo i +
    K * ((K : ℝ) + 1) ^ 2 * (ε / ((K : ℝ) + 2) ^ k0) < (K : ℝ) + 2
  /-- (F3), first half: `K E₁ ≤ η_u`. -/
  hF3a : (K : ℝ) * ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * T * mo i) ≤
    ε / ((K : ℝ) + 2) ^ ku
  /-- (F3), second half: `η_u + E₁ + E₀ < 1/(M T)`. -/
  hF3b : ε / ((K : ℝ) + 2) ^ ku + ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * T * mo i) +
    ε / ((K : ℝ) + 2) ^ k0 * (1 + ((K : ℝ) + 1) * ∑ i ∈ Icc 1 m, (β i : ℝ) / mo i) <
      1 / (((K : ℝ) + 1) * T)

namespace NPData

variable (D : NPData)

/-- `L = ∏ m_i`. -/
def L : ℕ := ∏ i ∈ Icc 1 D.m, D.mo i
/-- `c_i = M L / m_i`. -/
def cc (i : ℕ) : ℕ := (D.K + 1) * ∏ j ∈ (Icc 1 D.m).erase i, D.mo j
/-- `u = L + ∑ β_i c_i`. -/
def u : ℕ := D.L + ∑ i ∈ Icc 1 D.m, D.β i * D.cc i
/-- The threshold `δ = 1/M - ε`. -/
noncomputable def δ : ℝ := 1 / ((D.K : ℝ) + 1) - D.ε
/-- The set of speeds `V = B(L,k₀) ∪ ⋃ B(c_i,k_i) ∪ B(u,k_u)`. -/
def V : Finset ℕ :=
  Bset D.K D.L D.k0 ∪ (Icc 1 D.m).biUnion (fun i => Bset D.K (D.cc i) (D.ki i)) ∪
    Bset D.K D.u D.ku

/-- Loneliness of `V` unpacked through the chain lemma. -/
theorem lonely_iff_conds : Lonely D.V D.δ ↔ ∃ t : ℝ, CondC D.K D.ε t D.L D.k0 ∧
    (∀ i ∈ Icc 1 D.m, CondC D.K D.ε t (D.cc i) (D.ki i)) ∧ CondC D.K D.ε t D.u D.ku := by
  have key : ∀ (t : ℝ) (c k : ℕ), (∀ v ∈ Bset D.K c k, D.δ ≤ dist1 (t * v)) ↔
      CondC D.K D.ε t c k := by
    intro t c k
    rw [Bset_iff, CondC]
    exact chain_lemma D.K D.hK D.ε D.hE k (t * c)
  unfold Lonely
  apply exists_congr
  intro t
  constructor
  · intro h
    refine ⟨(key t _ _).1 (fun v hv => h v (by simp only [V, mem_union]; tauto)),
      fun i hi => (key t _ _).1 (fun v hv => h v ?_), (key t _ _).1 (fun v hv => h v ?_)⟩
    · simp only [V, mem_union, mem_biUnion]; exact Or.inl (Or.inr ⟨i, hi, hv⟩)
    · simp only [V, mem_union]; exact Or.inr hv
  · rintro ⟨h0, hi, hu⟩ v hv
    simp only [V, mem_union, mem_biUnion] at hv
    rcases hv with (hv | ⟨i, hi', hv⟩) | hv
    · exact (key t _ _).2 h0 v hv
    · exact (key t _ _).2 (hi i hi') v hv
    · exact (key t _ _).2 hu v hv

end NPData

/-! #### Completeness -/

lemma invMod_one {M : ℕ} (hM : 1 < M) : invMod M 1 = 1 := by
  obtain ⟨h1, h2, h3⟩ := invMod_spec (M := M) (a := 1) hM (Nat.coprime_one_left _)
  rw [one_mul, Nat.mod_eq_of_lt h2] at h3; exact h3

lemma coprime_pred (K : ℕ) : Nat.Coprime K (K + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)

lemma invMod_pred (K : ℕ) (hK : 1 ≤ K) : invMod (K + 1) K = K := by
  obtain ⟨h1, h2, h3⟩ := invMod_spec (M := K + 1) (a := K) (by omega) (coprime_pred K)
  generalize invMod (K + 1) K = j at h1 h2 h3
  have hdvd : (K + 1) ∣ (j + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    have h0 : (K * j + j) % (K + 1) = 0 := by
      rw [show K * j + j = (K + 1) * j by ring]; exact Nat.mul_mod_right _ _
    rw [Nat.add_mod, h3, Nat.mod_eq_of_lt h2] at h0
    rw [add_comm j 1]; exact h0
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma one_mem_Uset (K : ℕ) (hK : 1 ≤ K) : 1 ∈ Uset K := by
  simp only [Uset, mem_filter, mem_Icc]; exact ⟨⟨le_rfl, hK⟩, Nat.coprime_one_left _⟩

lemma pred_mem_Uset (K : ℕ) (hK : 1 ≤ K) : K ∈ Uset K := by
  simp only [Uset, mem_filter, mem_Icc]; exact ⟨⟨hK, le_rfl⟩, coprime_pred K⟩

/-- Every `I(a)` contains `[-ε/K, ε/K]`. -/
lemma Iblk_of_abs_le (K a : ℕ) (ε : ℝ) (hε : 0 < ε) (hK : 1 ≤ K) (ha : a ∈ Uset K) (z : ℝ)
    (hz : |z| ≤ ε / K) : z ∈ Iblk K a ε := by
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨_, hcop⟩ := ha
  obtain ⟨hj1, hjM, _⟩ := invMod_spec (M := K + 1) (by omega) hcop
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hj1r : (0 : ℝ) < (invMod (K + 1) a : ℕ) := by exact_mod_cast hj1
  have hj1K : ((invMod (K + 1) a : ℕ) : ℝ) ≤ K := by exact_mod_cast (show invMod (K + 1) a ≤ K by omega)
  have hj2r : (0 : ℝ) < ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) := by
    have : 0 < K + 1 - invMod (K + 1) a := by omega
    exact_mod_cast this
  have hj2K : ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) ≤ K := by
    exact_mod_cast (show K + 1 - invMod (K + 1) a ≤ K by omega)
  have h1 : ε / K ≤ ε / (invMod (K + 1) a : ℕ) := div_le_div_of_nonneg_left hε.le hj1r hj1K
  have h2 : ε / K ≤ ε / ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hε.le hj2r hj2K
  rw [abs_le] at hz
  unfold Iblk
  rw [Set.mem_Icc, neg_div]
  constructor <;> linarith [hz.1, hz.2]

lemma Iblk_one_mem (K : ℕ) (hK : 1 ≤ K) (ε z : ℝ) (h1 : -ε ≤ z) (h2 : z ≤ ε / K) :
    z ∈ Iblk K 1 ε := by
  unfold Iblk
  rw [invMod_one (by omega), Set.mem_Icc]
  have e : ((K + 1 - 1 : ℕ) : ℝ) = K := by simp
  rw [e]; simp only [Nat.cast_one, div_one]; exact ⟨h1, h2⟩

lemma Iblk_pred_mem (K : ℕ) (hK : 1 ≤ K) (ε z : ℝ) (h1 : -ε / K ≤ z) (h2 : z ≤ ε) :
    z ∈ Iblk K K ε := by
  unfold Iblk
  rw [invMod_pred K hK, Set.mem_Icc]
  have e : ((K + 1 - K : ℕ) : ℝ) = 1 := by simp
  rw [e]; simp only [div_one]; exact ⟨h1, h2⟩

lemma gk_bound (G ε Mr mo : ℝ) (hG : 0 < G) (hMr : 0 < Mr) (hm : 0 < mo)
    (h : 1 ≤ ε / G * Mr * mo) : G / (Mr * mo) ≤ ε := by
  have h' : G ≤ ε * Mr * mo := by
    calc G = G * 1 := by ring
      _ ≤ G * (ε / G * Mr * mo) := mul_le_mul_of_nonneg_left h hG.le
      _ = ε * Mr * mo := by field_simp
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Proposition (completeness).**  A signed partition gives a good time. -/
theorem NPData.complete (D : NPData) (h : PartitionYes D.a D.m) : Lonely D.V D.δ := by
  obtain ⟨σ, hσ, hsum⟩ := h
  rw [D.lonely_iff_conds]
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hKpos : (0 : ℝ) < D.K := by exact_mod_cast hK
  have hT0 : (0 : ℝ) < D.T := by
    have := D.hT
    have h0 : 0 < D.T := lt_of_le_of_lt (Nat.zero_le _) this
    exact_mod_cast h0
  have hmo0 : ∀ i ∈ Icc 1 D.m, 0 < D.mo i := by
    intro i hi
    rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
    · have := D.hmo1 i hi; rw [h0] at this; simp at this
    · exact h0
  have hmor : ∀ i ∈ Icc 1 D.m, (0 : ℝ) < D.mo i := fun i hi => by exact_mod_cast hmo0 i hi
  have hq : ∀ i ∈ Icc 1 D.m, D.mo i = (D.K + 1) * (D.mo i / (D.K + 1)) + 1 := by
    intro i hi
    have := Nat.div_add_mod (D.mo i) (D.K + 1)
    rw [D.hmo1 i hi] at this; exact this.symm
  -- residues and digits
  let xres : ℕ → ℕ := fun i =>
    if σ i = 1 then D.K * (D.mo i / (D.K + 1)) + 1 else D.mo i / (D.K + 1)
  let aσ : ℕ → ℕ := fun i => if σ i = 1 then D.K else 1
  have hx : ∀ i ∈ Icc 1 D.m, ((D.K : ℝ) + 1) * (xres i : ℝ) =
      (σ i : ℝ) + (aσ i : ℝ) * D.mo i := by
    intro i hi
    have hmoq : (D.mo i : ℝ) = ((D.K : ℝ) + 1) * ((D.mo i / (D.K + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq i hi
    rcases hσ i hi with h1 | h1
    · simp only [xres, aσ, h1, if_true]; push_cast; rw [hmoq]; ring
    · have h1' : σ i ≠ 1 := by rw [h1]; norm_num
      simp only [xres, aσ, h1', if_false, h1]; push_cast; rw [hmoq]; ring
  -- Chinese remainder theorem
  have hs : ∀ i ∈ insert 0 (Icc 1 D.m),
      (fun i => if i = 0 then D.K + 1 else D.mo i) i ≠ 0 := by
    intro i hi
    by_cases h0 : i = 0
    · simp [h0]
    · have : i ∈ Icc 1 D.m := by
        rcases mem_insert.1 hi with h | h
        · exact absurd h h0
        · exact h
      simp only [h0, if_false]; exact (hmo0 i this).ne'
  have hcopM : ∀ i ∈ Icc 1 D.m, Nat.Coprime (D.K + 1) (D.mo i) := by
    intro i hi
    unfold Nat.Coprime
    rw [Nat.gcd_rec, D.hmo1 i hi]; simp
  have hne0 : ∀ i ∈ Icc 1 D.m, i ≠ 0 := fun i hi => by have := mem_Icc.1 hi; omega
  have pp : Set.Pairwise (↑(insert 0 (Icc 1 D.m)) : Set ℕ)
      (Function.onFun Nat.Coprime (fun i => if i = 0 then D.K + 1 else D.mo i)) := by
    intro i hi j hj hij
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hi hj
    simp only [Function.onFun]
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · simp only [hne0 j hj, if_false, if_true]; exact hcopM j hj
    · simp only [hne0 i hi, if_false, if_true]; exact (hcopM i hi).symm
    · simp only [hne0 i hi, hne0 j hj, if_false]; exact D.hmocop i hi j hj hij
  obtain ⟨N, hN⟩ := Nat.chineseRemainderOfFinset (fun i => if i = 0 then 1 else xres i)
    (fun i => if i = 0 then D.K + 1 else D.mo i) (insert 0 (Icc 1 D.m)) hs pp
  have hN0 : N ≡ 1 [MOD D.K + 1] := by
    have := hN 0 (mem_insert_self _ _); simpa using this
  have hNi : ∀ i ∈ Icc 1 D.m, N ≡ xres i [MOD D.mo i] := by
    intro i hi
    have := hN i (mem_insert_of_mem hi)
    simpa [hne0 i hi] using this
  obtain ⟨s0, hs0⟩ := Nat.modEq_iff_dvd.1 hN0
  have hNr : (N : ℝ) = 1 + ((D.K : ℝ) + 1) * ((-s0 : ℤ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hs0
    push_cast at this ⊢; linarith
  have hz : ∀ i ∈ Icc 1 D.m, ∃ z : ℤ, (xres i : ℤ) - N = D.mo i * z := by
    intro i hi
    exact Nat.modEq_iff_dvd.1 (hNi i hi)
  choose! z hz using hz
  have hNi_r : ∀ i ∈ Icc 1 D.m, (N : ℝ) = (xres i : ℝ) - D.mo i * z i := by
    intro i hi
    have := congrArg (Int.cast : ℤ → ℝ) (hz i hi)
    push_cast at this; linarith
  -- the time
  have hLpos : (0 : ℝ) < D.L := by
    unfold NPData.L; push_cast
    exact Finset.prod_pos (fun i hi => hmor i hi)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (N : ℝ) / (((D.K : ℝ) + 1) * D.L) := ⟨_, rfl⟩
  have htL : t * D.L = 1 / ((D.K : ℝ) + 1) + ((-s0 : ℤ) : ℝ) := by
    have : t * D.L = (N : ℝ) / ((D.K : ℝ) + 1) := by rw [ht]; field_simp
    rw [this, hNr]; field_simp
  have hcc : ∀ i ∈ Icc 1 D.m, (D.cc i : ℝ) * D.mo i = ((D.K : ℝ) + 1) * D.L := by
    intro i hi
    have h : D.cc i * D.mo i = (D.K + 1) * D.L := by
      unfold NPData.cc NPData.L; rw [mul_assoc, Finset.prod_erase_mul _ _ hi]
    exact_mod_cast h
  have hcc' : ∀ i ∈ Icc 1 D.m, t * (D.cc i : ℝ) = (N : ℝ) / D.mo i := by
    intro i hi
    rw [eq_div_iff (hmor i hi).ne']
    calc t * (D.cc i : ℝ) * D.mo i = t * ((D.cc i : ℝ) * D.mo i) := by ring
      _ = N / (((D.K : ℝ) + 1) * D.L) * (((D.K : ℝ) + 1) * D.L) := by rw [hcc i hi, ht]
      _ = N := by field_simp
  have hbit : ∀ i ∈ Icc 1 D.m, t * (D.cc i : ℝ) = (aσ i : ℝ) / ((D.K : ℝ) + 1) +
      (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i) + ((-(z i) : ℤ) : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have hxr : (xres i : ℝ) = ((σ i : ℝ) + aσ i * D.mo i) / ((D.K : ℝ) + 1) := by
      rw [eq_div_iff hMne]; linarith [hx i hi]
    rw [hcc' i hi, hNi_r i hi, hxr]
    push_cast
    field_simp
    ring
  -- clock
  have hclock : CondC D.K D.ε t D.L D.k0 := by
    refine ⟨1, one_mem_Uset _ hK, -s0, 0, ?_, ?_⟩
    · apply Iblk_of_abs_le _ _ _ hε0 hK (one_mem_Uset _ hK)
      simp; positivity
    · rw [htL]; push_cast; ring
  -- bits
  have hbits : ∀ i ∈ Icc 1 D.m, CondC D.K D.ε t (D.cc i) (D.ki i) := by
    intro i hi
    have hm := hmor i hi
    have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ (D.ki i) := by positivity
    have hbd := gk_bound (((D.K : ℝ) + 2) ^ (D.ki i)) D.ε ((D.K : ℝ) + 1) (D.mo i) hG hMpos hm
      (D.hηi i hi)
    have hpos : 0 ≤ ((D.K : ℝ) + 2) ^ (D.ki i) * (1 / (((D.K : ℝ) + 1) * D.mo i)) := by positivity
    have heq : ((D.K : ℝ) + 2) ^ (D.ki i) * (1 / (((D.K : ℝ) + 1) * D.mo i)) =
        ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) := by ring
    have hnegK : -D.ε / (D.K : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hKpos.le
    have hposK : 0 ≤ D.ε / (D.K : ℝ) := by positivity
    rcases hσ i hi with h1 | h1
    · have haσ : aσ i = D.K := by simp [aσ, h1]
      have e1 : ((σ i : ℤ) : ℝ) = 1 := by rw [h1]; norm_num
      have hb := hbit i hi
      rw [haσ] at hb
      refine ⟨D.K, pred_mem_Uset _ hK, -(z i), (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i), ?_, hb⟩
      apply Iblk_pred_mem _ hK
      · rw [e1]; linarith [hpos, hnegK]
      · rw [e1]; linarith [hbd, heq]
    · have haσ : aσ i = 1 := by simp [aσ, h1]
      have e1 : ((σ i : ℤ) : ℝ) = -1 := by rw [h1]; norm_num
      have hb := hbit i hi
      rw [haσ] at hb
      refine ⟨1, one_mem_Uset _ hK, -(z i), (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i), ?_, hb⟩
      have heq' : ((D.K : ℝ) + 2) ^ (D.ki i) * (-1 / (((D.K : ℝ) + 1) * D.mo i)) =
          -(((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i)) := by ring
      have hpos' : 0 ≤ ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) := by positivity
      apply Iblk_one_mem _ hK
      · rw [e1, heq']; linarith [hbd]
      · rw [e1, heq']; linarith [hposK]
  -- the sum
  have hu_real : (D.u : ℝ) = D.L + ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) * D.cc i := by
    unfold NPData.u; push_cast; rfl
  have hw : ∀ i ∈ Icc 1 D.m, ∃ w : ℤ, (D.β i : ℝ) * (t * D.cc i) =
      (σ i : ℝ) * ((D.β i : ℝ) / (((D.K : ℝ) + 1) * D.mo i)) + w := by
    intro i hi
    obtain ⟨b, hb⟩ := D.hβM i hi
    have hbr : (D.β i : ℝ) = ((D.K : ℝ) + 1) * b := by exact_mod_cast hb
    have hm := hmor i hi
    refine ⟨((b * aσ i : ℕ) : ℤ) + (D.β i : ℤ) * (-(z i)), ?_⟩
    rw [hbit i hi]; push_cast; rw [hbr]; field_simp; ring
  choose! w hw using hw
  have hsumR : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ) = 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) hsum
    push_cast at this; exact this
  have hterm : ∀ i ∈ Icc 1 D.m, t * ((D.β i : ℝ) * D.cc i) =
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) -
        (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) + (w i : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have h1 : t * ((D.β i : ℝ) * D.cc i) = (D.β i : ℝ) * (t * D.cc i) := by ring
    rw [h1, hw i hi, D.hF4 i hi]
    field_simp
  have htu : t * (D.u : ℝ) = 1 / ((D.K : ℝ) + 1) +
      (-(∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)))) +
        ((-s0 + ∑ i ∈ Icc 1 D.m, w i : ℤ) : ℝ) := by
    rw [hu_real, mul_add, htL, Finset.mul_sum,
      Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) = 0 := by
      have : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) =
          (∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ)) / (((D.K : ℝ) + 1) * D.T) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this, hsumR]; simp
    rw [h2]; push_cast; ring
  have hu : CondC D.K D.ε t D.u D.ku := by
    refine ⟨1, one_mem_Uset _ hK, -s0 + ∑ i ∈ Icc 1 D.m, w i,
      -(∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))), ?_, ?_⟩
    · apply Iblk_of_abs_le _ _ _ hε0 hK (one_mem_Uset _ hK)
      have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.ku := by positivity
      have hE1 : |∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| ≤
          ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) := by
        calc _ ≤ ∑ i ∈ Icc 1 D.m, |(σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            have hm := hmor i hi
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D.a i : ℝ) /
              (((D.K : ℝ) + 1) * D.T * D.mo i))]
            rcases hσ i hi with h | h <;> simp [h]
      rw [mul_neg, abs_neg, abs_mul, abs_of_pos hG]
      have hGE : ((D.K : ℝ) + 2) ^ D.ku * ∑ i ∈ Icc 1 D.m,
          (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) ≤ D.ε / D.K := by
        rw [le_div_iff₀ hKpos]
        calc _ = ((D.K : ℝ) + 2) ^ D.ku * ((D.K : ℝ) * ∑ i ∈ Icc 1 D.m,
              (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) := by ring
          _ ≤ ((D.K : ℝ) + 2) ^ D.ku * (D.ε / ((D.K : ℝ) + 2) ^ D.ku) :=
              mul_le_mul_of_nonneg_left D.hF3a hG.le
          _ = D.ε := by field_simp
      exact (mul_le_mul_of_nonneg_left hE1 hG.le).trans hGE
    · rw [htu]; push_cast; ring
  exact ⟨t, hclock, hbits, hu⟩

/-! #### Soundness -/

theorem NPData.cc_mul (D : NPData) (i : ℕ) (hi : i ∈ Icc 1 D.m) :
    (D.cc i : ℝ) * D.mo i = ((D.K : ℝ) + 1) * D.L := by
  have h : D.cc i * D.mo i = (D.K + 1) * D.L := by
    unfold NPData.cc NPData.L; rw [mul_assoc, Finset.prod_erase_mul _ _ hi]
  exact_mod_cast h

lemma disp_bound (Mr mo θ e0 η η0 K j : ℝ) (hMmo : 0 ≤ Mr * mo) (hj0 : 0 ≤ j) (hjK : j ≤ K)
    (hη0 : 0 ≤ η0) (he0 : |e0| ≤ η0) (hθj : θ * j ≤ η)
    (hF : η * Mr * mo + K * Mr ^ 2 * η0 < K + 2) :
    (Mr * mo * θ - Mr ^ 2 * e0) * j < K + 2 := by
  have he0' := abs_le.1 he0
  have e1 : (Mr * mo * θ - Mr ^ 2 * e0) * j = Mr * mo * (θ * j) - Mr ^ 2 * (e0 * j) := by ring
  have a1 : Mr * mo * (θ * j) ≤ Mr * mo * η := mul_le_mul_of_nonneg_left hθj hMmo
  have h5 : -(η0 * K) ≤ e0 * j := by
    calc -(η0 * K) ≤ -(η0 * j) := by
          have := mul_le_mul_of_nonneg_left hjK hη0; linarith
      _ = (-η0) * j := by ring
      _ ≤ e0 * j := mul_le_mul_of_nonneg_right he0'.1 hj0
  have a2 : -(Mr ^ 2 * (η0 * K)) ≤ Mr ^ 2 * (e0 * j) := by
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg Mr)
    linarith
  rw [e1]
  have : η * Mr * mo = Mr * mo * η := by ring
  have : K * Mr ^ 2 * η0 = Mr ^ 2 * (η0 * K) := by ring
  linarith

lemma digit_pos (Mi a j1 c q w : ℤ) (hM : 2 ≤ Mi) (hcZ : a * j1 = Mi * c + 1)
    (hq : w = -a + Mi * q) (hw1 : 1 ≤ w) (hj2 : 1 ≤ Mi - j1) (hlt : w * (Mi - j1) < Mi + 1) :
    w = 1 := by
  have h3 : w * (Mi - j1) = 1 + Mi * (c - a + q * (Mi - j1)) := by
    rw [hq]; linear_combination hcZ
  generalize c - a + q * (Mi - j1) = r at h3
  have hp : 1 ≤ w * (Mi - j1) := by nlinarith
  have l1 : 0 ≤ r := by by_contra hh; push Not at hh; nlinarith
  have l2 : r ≤ 0 := by by_contra hh; push Not at hh; nlinarith
  have : r = 0 := by omega
  rw [this] at h3
  nlinarith

lemma digit_neg (Mi a j1 c q w : ℤ) (hM : 2 ≤ Mi) (hcZ : a * j1 = Mi * c + 1)
    (hq : w = -a + Mi * q) (hw1 : w ≤ -1) (hj1 : 1 ≤ j1) (hlt : (-w) * j1 < Mi + 1) :
    w = -1 := by
  have h3 : (-w) * j1 = 1 + Mi * (c - q * j1) := by
    rw [hq]; linear_combination hcZ
  generalize c - q * j1 = r at h3
  have hp : 1 ≤ (-w) * j1 := by nlinarith
  have l1 : 0 ≤ r := by by_contra hh; push Not at hh; nlinarith
  have l2 : r ≤ 0 := by by_contra hh; push Not at hh; nlinarith
  have : r = 0 := by omega
  rw [this] at h3
  nlinarith

set_option maxHeartbeats 800000 in
/-- The digit extraction for one block: the condition `C(c_i,k_i)` together with the clock forces
the displacement `w = ±1` (the note's "bit"). -/
theorem NPData.bit_sign (D : NPData) (i : ℕ) (hi : i ∈ Icc 1 D.m) (t e0 : ℝ) (N : ℤ)
    (he0 : |e0| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.k0)
    (htL : t * (D.L : ℝ) = (N : ℝ) / ((D.K : ℝ) + 1) + e0)
    (hC : CondC D.K D.ε t (D.cc i) (D.ki i)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ (a : ℕ) (n : ℤ), t * (D.cc i : ℝ) =
      (a : ℝ) / ((D.K : ℝ) + 1) + (σ : ℝ) / (((D.K : ℝ) + 1) * D.mo i) +
        ((D.K : ℝ) + 1) * e0 / D.mo i + n := by
  obtain ⟨a, ha, n, θ, hθ, hteq⟩ := hC
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hKr : (1 : ℝ) ≤ D.K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hmo0 : 0 < D.mo i := by
    rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
    · have := D.hmo1 i hi; rw [h0] at this; simp at this
    · exact h0
  have hmor : (0 : ℝ) < D.mo i := by exact_mod_cast hmo0
  have hq : D.mo i = (D.K + 1) * (D.mo i / (D.K + 1)) + 1 := by
    have := Nat.div_add_mod (D.mo i) (D.K + 1)
    rw [D.hmo1 i hi] at this; exact this.symm
  generalize D.mo i / (D.K + 1) = qi at hq
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := D.K + 1) (by omega) hcop
  generalize hjdef : invMod (D.K + 1) a = j1 at hj1 hjM hmod hθ
  have hc : a * j1 = (D.K + 1) * (a * j1 / (D.K + 1)) + 1 := by
    have := Nat.div_add_mod (a * j1) (D.K + 1)
    rw [hmod] at this; exact this.symm
  generalize a * j1 / (D.K + 1) = c at hc
  unfold Iblk at hθ
  rw [hjdef, Set.mem_Icc] at hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  -- real facts about j1, j2
  have hj1r : (1 : ℝ) ≤ j1 := by exact_mod_cast hj1
  have hj1K : (j1 : ℝ) ≤ D.K := by exact_mod_cast (show j1 ≤ D.K by omega)
  have hj2r : ((D.K + 1 - j1 : ℕ) : ℝ) = (D.K : ℝ) + 1 - j1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hj2pos : (0 : ℝ) < ((D.K + 1 - j1 : ℕ) : ℝ) := by
    have : 0 < D.K + 1 - j1 := by omega
    exact_mod_cast this
  have hj2K : (((D.K : ℝ) + 1 - j1)) ≤ D.K := by linarith
  have hj2one : (1 : ℝ) ≤ (D.K : ℝ) + 1 - j1 := by
    have : 1 ≤ D.K + 1 - j1 := by omega
    have h' : (1 : ℝ) ≤ ((D.K + 1 - j1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hj2r] at h'
  have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ (D.ki i) := by positivity
  rw [div_le_iff₀ (by linarith)] at hθ1
  rw [le_div_iff₀ hj2pos, hj2r] at hθ2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D.ε / ((D.K : ℝ) + 2) ^ (D.ki i) := ⟨_, rfl⟩
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = D.ε / ((D.K : ℝ) + 2) ^ D.k0 := ⟨_, rfl⟩
  have hη0nn : 0 ≤ η0 := by rw [hη0]; positivity
  have hη1 : -η ≤ θ * j1 := by
    rw [hη, ← neg_div, div_le_iff₀ hG]; linarith
  have hη2 : θ * ((D.K : ℝ) + 1 - j1) ≤ η := by
    rw [hη, le_div_iff₀ hG]; linarith
  have hF2 := D.hF2 i hi
  rw [← hη, ← hη0] at hF2
  rw [← hη0] at he0
  have he0' := abs_le.1 he0
  -- the displacement w
  have hcc := D.cc_mul i hi
  have htm : (a / ((D.K : ℝ) + 1) + θ + n) * D.mo i = N + ((D.K : ℝ) + 1) * e0 := by
    rw [← hteq]
    calc t * (D.cc i : ℝ) * D.mo i = t * ((D.cc i : ℝ) * D.mo i) := by ring
      _ = ((D.K : ℝ) + 1) * (t * D.L) := by rw [hcc]; ring
      _ = _ := by rw [htL]; field_simp
  have key : ((D.K : ℝ) + 1) * ((a / ((D.K : ℝ) + 1) + θ + n) * D.mo i) =
      a * D.mo i + ((D.K : ℝ) + 1) * D.mo i * θ + ((D.K : ℝ) + 1) * D.mo i * n := by
    field_simp
  rw [htm] at key
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = ((D.K : ℤ) + 1) * N - (a : ℤ) * D.mo i -
      ((D.K : ℤ) + 1) * D.mo i * n := ⟨_, rfl⟩
  have hw_real : (w : ℝ) = ((D.K : ℝ) + 1) * D.mo i * θ - ((D.K : ℝ) + 1) ^ 2 * e0 := by
    rw [hw]; push_cast; linarith
  -- integer congruences
  have hmoZ : (D.mo i : ℤ) = ((D.K : ℤ) + 1) * qi + 1 := by exact_mod_cast hq
  have hcZ : (a : ℤ) * j1 = ((D.K : ℤ) + 1) * c + 1 := by exact_mod_cast hc
  obtain ⟨q, hq'⟩ : ∃ q : ℤ, w = -(a : ℤ) + ((D.K : ℤ) + 1) * q :=
    ⟨N - a * qi - (D.mo i) * n, by rw [hw, hmoZ]; ring⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at hq'
    have h1 : (a : ℤ) = ((D.K : ℤ) + 1) * q := by linarith
    have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
    have haK' : (a : ℤ) ≤ D.K := by exact_mod_cast haK
    rcases le_or_gt q 0 with hq0 | hq0
    · nlinarith
    · nlinarith
  have hj1Z : (1 : ℤ) ≤ j1 := by exact_mod_cast hj1
  have hj1KZ : (j1 : ℤ) ≤ D.K := by exact_mod_cast (show j1 ≤ D.K by omega)
  have hKZ : (1 : ℤ) ≤ D.K := by exact_mod_cast hK
  have hMmo : 0 ≤ ((D.K : ℝ) + 1) * D.mo i := by positivity
  have hF2' : η * ((D.K : ℝ) + 1) * D.mo i + D.K * ((D.K : ℝ) + 1) ^ 2 * η0 < D.K + 2 := hF2
  refine ⟨w, ?_, a, n, ?_⟩
  · rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · right
      have h1 := disp_bound ((D.K : ℝ) + 1) (D.mo i) (-θ) (-e0) η η0 D.K j1 hMmo (Nat.cast_nonneg _) hj1K
        hη0nn (by rwa [abs_neg]) (by linarith only [hη1]) hF2'
      have h1' : (-(w : ℝ)) * j1 < (D.K : ℝ) + 2 := by
        have : (-(w : ℝ)) * j1 = (((D.K : ℝ) + 1) * D.mo i * (-θ) -
            ((D.K : ℝ) + 1) ^ 2 * (-e0)) * j1 := by rw [hw_real]; ring
        rw [this]; exact h1
      have h2 : (-w) * (j1 : ℤ) < (D.K : ℤ) + 1 + 1 := by exact_mod_cast h1'
      exact digit_neg ((D.K : ℤ) + 1) a j1 c q w (by omega) hcZ hq' (by omega) hj1Z h2
    · left
      have h1 := disp_bound ((D.K : ℝ) + 1) (D.mo i) θ e0 η η0 D.K ((D.K : ℝ) + 1 - j1) hMmo
        (by linarith only [hj2one]) hj2K hη0nn he0 hη2 hF2'
      have h1' : (w : ℝ) * ((D.K : ℝ) + 1 - j1) < (D.K : ℝ) + 2 := by rw [hw_real]; exact h1
      have h2 : w * ((D.K : ℤ) + 1 - j1) < (D.K : ℤ) + 1 + 1 := by exact_mod_cast h1'
      exact digit_pos ((D.K : ℤ) + 1) a j1 c q w (by omega) hcZ hq' (by omega) (by omega) h2
  · have hθeq : θ = (w : ℝ) / (((D.K : ℝ) + 1) * D.mo i) + ((D.K : ℝ) + 1) * e0 / D.mo i := by
      rw [hw_real]; field_simp; ring
    rw [hteq, hθeq]; ring

set_option maxHeartbeats 800000 in
/-- **Proposition (soundness).**  A good time forces a signed partition. -/
theorem NPData.sound (D : NPData) (h : Lonely D.V D.δ) : PartitionYes D.a D.m := by
  obtain ⟨t, hclock, hbits, hu⟩ := (D.lonely_iff_conds).1 h
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hT0 : (0 : ℝ) < D.T := by
    have h0 : 0 < D.T := lt_of_le_of_lt (Nat.zero_le _) D.hT
    exact_mod_cast h0
  have hmor : ∀ i ∈ Icc 1 D.m, (0 : ℝ) < D.mo i := by
    intro i hi
    have h0 : 0 < D.mo i := by
      rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
      · have := D.hmo1 i hi; rw [h0] at this; simp at this
      · exact h0
    exact_mod_cast h0
  -- clock
  obtain ⟨a0, ha0, n0, θ0, hθ0, ht0⟩ := hclock
  obtain ⟨hIa, _⟩ := Iblk_facts D.K a0 D.ε hε0 hK ha0
  have hG0 : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.k0 := by positivity
  have he0 : |θ0| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.k0 := by
    have := hIa _ hθ0
    rw [abs_mul, abs_of_pos hG0] at this
    rw [le_div_iff₀ hG0]; linarith
  have htL : t * (D.L : ℝ) = ((a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℝ) / ((D.K : ℝ) + 1) + θ0 := by
    rw [ht0]; push_cast; field_simp; ring
  have hbs := fun i (hi : i ∈ Icc 1 D.m) =>
    D.bit_sign i hi t θ0 (a0 + ((D.K : ℤ) + 1) * n0) he0 htL (hbits i hi)
  choose! σ hσ a n hn using hbs
  -- integer parts of the bit blocks
  have hz : ∀ i ∈ Icc 1 D.m, ∃ z : ℤ, (D.β i : ℝ) * (t * D.cc i) =
      (σ i : ℝ) * ((D.β i : ℝ) / (((D.K : ℝ) + 1) * D.mo i)) +
        θ0 * (((D.K : ℝ) + 1) * ((D.β i : ℝ) / D.mo i)) + z := by
    intro i hi
    obtain ⟨b, hb⟩ := D.hβM i hi
    have hbr : (D.β i : ℝ) = ((D.K : ℝ) + 1) * b := by exact_mod_cast hb
    have hm := hmor i hi
    refine ⟨((b * a i : ℕ) : ℤ) + (D.β i : ℤ) * n i, ?_⟩
    rw [hn i hi]; push_cast; rw [hbr]; field_simp; ring
  choose! z hz using hz
  have hu_real : (D.u : ℝ) = D.L + ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) * D.cc i := by
    unfold NPData.u; push_cast; rfl
  have hterm : ∀ i ∈ Icc 1 D.m, t * ((D.β i : ℝ) * D.cc i) =
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) -
        (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) +
        θ0 * (((D.K : ℝ) + 1) * ((D.β i : ℝ) / D.mo i)) + (z i : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have h1 : t * ((D.β i : ℝ) * D.cc i) = (D.β i : ℝ) * (t * D.cc i) := by ring
    rw [h1, hz i hi, D.hF4 i hi]
    field_simp
  -- the final computation
  obtain ⟨au, hau, nu, θu, hθu, htu⟩ := hu
  obtain ⟨hIu, _⟩ := Iblk_facts D.K au D.ε hε0 hK hau
  have hGu : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.ku := by positivity
  have hθub : |θu| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.ku := by
    have := hIu _ hθu
    rw [abs_mul, abs_of_pos hGu] at this
    rw [le_div_iff₀ hGu]; linarith
  -- abbreviations
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ i ∈ Icc 1 D.m,
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : ℝ, S3 = ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) / D.mo i := ⟨_, rfl⟩
  have hS3nn : 0 ≤ S3 := by
    rw [hS3]; exact Finset.sum_nonneg (fun i hi => div_nonneg (Nat.cast_nonneg _) (hmor i hi).le)
  obtain ⟨Dsum, hDsum⟩ : ∃ Dsum : ℤ, Dsum = ∑ i ∈ Icc 1 D.m, σ i * (D.a i : ℤ) := ⟨_, rfl⟩
  have hDR : (Dsum : ℝ) = ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ) := by
    rw [hDsum]; push_cast; rfl
  have hS1 : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) =
      (Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) := by
    rw [hDR, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  have htu_eq : t * (D.u : ℝ) = ((a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℝ) / ((D.K : ℝ) + 1) +
      θ0 * (1 + ((D.K : ℝ) + 1) * S3) + ((Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) - S2) +
        ((∑ i ∈ Icc 1 D.m, z i : ℤ) : ℝ) := by
    rw [hu_real, mul_add, htL, Finset.mul_sum, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS1, ← hS2,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hS3]
    push_cast; ring
  -- the error
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = θu - θ0 * (1 + ((D.K : ℝ) + 1) * S3) + S2 := ⟨_, rfl⟩
  have hEb : |E| < 1 / (((D.K : ℝ) + 1) * D.T) := by
    have h1 : |S2| ≤ ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) := by
      rw [hS2]
      calc _ ≤ ∑ i ∈ Icc 1 D.m, |(σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hm := hmor i hi
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D.a i : ℝ) /
            (((D.K : ℝ) + 1) * D.T * D.mo i))]
          rcases hσ i hi with h | h <;> simp [h]
    have h2 : |θ0 * (1 + ((D.K : ℝ) + 1) * S3)| ≤
        D.ε / ((D.K : ℝ) + 2) ^ D.k0 * (1 + ((D.K : ℝ) + 1) * S3) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ((D.K : ℝ) + 1) * S3)]
      exact mul_le_mul_of_nonneg_right he0 (by positivity)
    have h3 := D.hF3b
    rw [← hS3] at h3
    calc |E| ≤ |θu - θ0 * (1 + ((D.K : ℝ) + 1) * S3)| + |S2| := by rw [hE]; exact abs_add_le _ _
      _ ≤ |θu| + |θ0 * (1 + ((D.K : ℝ) + 1) * S3)| + |S2| := by
          have := abs_sub (θu) (θ0 * (1 + ((D.K : ℝ) + 1) * S3)); linarith
      _ < _ := by linarith
  -- integer conclusion
  obtain ⟨Zint, hZ⟩ : ∃ Zint : ℤ, Zint = au - (a0 + ((D.K : ℤ) + 1) * n0) +
      ((D.K : ℤ) + 1) * (nu - ∑ i ∈ Icc 1 D.m, z i) := ⟨_, rfl⟩
  have hint : ((Dsum - (D.T : ℤ) * Zint : ℤ) : ℝ) = ((D.K : ℝ) + 1) * D.T * E := by
    have e1 : (Dsum : ℝ) = (Dsum / (((D.K : ℝ) + 1) * D.T)) * (((D.K : ℝ) + 1) * D.T) := by
      field_simp
    have e2 : (Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) =
        (((au : ℤ) - (a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℤ) : ℝ) / ((D.K : ℝ) + 1) +
          (nu - ((∑ i ∈ Icc 1 D.m, z i : ℤ) : ℝ)) + E := by
      have := htu_eq
      rw [htu] at this
      have f1 : ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0) / ((D.K : ℝ) + 1) =
          a0 / ((D.K : ℝ) + 1) + n0 := by field_simp
      have f2 : ((au : ℝ) - ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0)) / ((D.K : ℝ) + 1) =
          au / ((D.K : ℝ) + 1) - ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0) / ((D.K : ℝ) + 1) :=
        sub_div _ _ _
      rw [hE]; push_cast at this ⊢; linarith
    rw [hZ]; push_cast
    rw [e1, e2]; push_cast
    field_simp; ring
  have hD0 : Dsum = 0 := by
    have hlt : |((Dsum - (D.T : ℤ) * Zint : ℤ) : ℝ)| < 1 := by
      rw [hint, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((D.K : ℝ) + 1) * D.T)]
      have := hEb
      rw [lt_div_iff₀ (by positivity)] at this
      linarith [mul_comm (|E|) (((D.K : ℝ) + 1) * D.T)]
    have h1 : |Dsum - (D.T : ℤ) * Zint| < 1 := by exact_mod_cast hlt
    have h2 : Dsum = (D.T : ℤ) * Zint := by
      have := Int.abs_lt_one_iff.1 h1; linarith
    have hAbs : |Dsum| < D.T := by
      rw [hDsum]
      calc _ ≤ ∑ i ∈ Icc 1 D.m, |σ i * (D.a i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Icc 1 D.m, (D.a i : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [abs_mul]; rcases hσ i hi with h | h <;> simp [h]
        _ < D.T := by exact_mod_cast D.hT
    have hZ0 : Zint = 0 := by
      rw [h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hAbs
      have hTpos : (0 : ℤ) < D.T := by exact_mod_cast (show 0 < D.T from by
        have := D.hT; omega)
      have : |Zint| < 1 := by nlinarith [abs_nonneg Zint]
      exact Int.abs_lt_one_iff.1 this
    rw [h2, hZ0]; simp
  exact ⟨σ, hσ, by rw [← hDsum]; exact hD0⟩

/-- **Proposition (Section 4), parametric form.**  For data satisfying the arithmetic facts
(F1)-(F4) (the fields of `NPData`), the speed set `D.V` is `δ`-lonely iff the PARTITION instance
`a₁..a_m` is a yes instance. -/
theorem NPData.main (D : NPData) : Lonely D.V D.δ ↔ PartitionYes D.a D.m :=
  ⟨D.sound, D.complete⟩


/-! ### The concrete constants of Section 4

`Cκ`, `CT`, `Cmo`, `Cβ` are `κ`, `T = A + q`, `m_i = T n_i + 1`, `β_i = a_i n_i` with `n_i = κ i`;
the depths are least solutions of the defining inequalities.  Below, the fields of `NPData` are
verified for these constants, so that `concreteData` is an instance of the parametric theorem. -/

/-- Least `k` satisfying `P` (and `0` if there is none). -/
noncomputable def depthOf (P : ℕ → Prop) : ℕ := sInf {k | P k}

lemma depthOf_spec {P : ℕ → Prop} (h : ∃ k, P k) : P (depthOf P) := Nat.sInf_mem h

lemma depthOf_min {P : ℕ → Prop} {k : ℕ} (hk : k < depthOf P) : ¬ P k :=
  Nat.notMem_of_lt_sInf hk

lemma exists_depth_lt (K : ℕ) (ε c : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, ε / ((K : ℝ) + 2) ^ k < c := by
  have hg : (1 : ℝ) < (K : ℝ) + 2 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε / c) hg
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hc).1 hn
  linarith

/-- `κ = 2 K (K+2) (K+1) m!`. -/
def Ckap (K m : ℕ) : ℕ := 2 * K * (K + 2) * (K + 1) * m.factorial
/-- `A = ∑ a_i`. -/
def CA (m : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Icc 1 m, a i
/-- `T = A + q`. -/
def CT (q m : ℕ) (a : ℕ → ℕ) : ℕ := CA m a + q
/-- `m_i = T κ i + 1`. -/
def Cmo (K q m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := CT q m a * (Ckap K m * i) + 1
/-- `β_i = a_i κ i`. -/
def Cbeta (K m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := a i * (Ckap K m * i)

lemma Ckap_pos (K m : ℕ) (hK : 1 ≤ K) : 0 < Ckap K m := by
  unfold Ckap
  have := Nat.factorial_pos m
  positivity

lemma Mr_dvd_Ckap (K m : ℕ) : (K + 1) ∣ Ckap K m := by
  unfold Ckap; exact ⟨2 * K * (K + 2) * m.factorial, by ring⟩

lemma Cmo_mod (K q m : ℕ) (hK : 1 ≤ K) (a : ℕ → ℕ) (i : ℕ) : Cmo K q m a i % (K + 1) = 1 := by
  obtain ⟨c, hc⟩ := Mr_dvd_Ckap K m
  have : Cmo K q m a i = (K + 1) * (CT q m a * c * i) + 1 := by
    unfold Cmo; rw [hc]; ring
  have h1 : 1 % (K + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, h1, h1]

lemma Cmo_cop (K q m : ℕ) (a : ℕ → ℕ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjm : j ≤ m) :
    Nat.Coprime (Cmo K q m a i) (Cmo K q m a j) := by
  obtain ⟨c, hc⟩ : ∃ c, c = CT q m a * Ckap K m := ⟨_, rfl⟩
  have hmoi : Cmo K q m a i = i * c + 1 := by unfold Cmo; rw [hc]; ring
  obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
  have he : 0 < e := by omega
  have hmoj : Cmo K q m a (i + e) = Cmo K q m a i + c * e := by
    unfold Cmo; rw [hc]; ring
  have hcop : Nat.Coprime c (Cmo K q m a i) := by
    rw [hmoi]; exact (Nat.coprime_mul_right_add_right c 1 i).2 (Nat.coprime_one_right _)
  unfold Nat.Coprime
  generalize hd : Nat.gcd (Cmo K q m a i) (Cmo K q m a (i + e)) = d
  have hd1 : d ∣ Cmo K q m a i := hd ▸ Nat.gcd_dvd_left _ _
  have hd2 : d ∣ Cmo K q m a (i + e) := hd ▸ Nat.gcd_dvd_right _ _
  have hdc : Nat.Coprime d c := (Nat.Coprime.coprime_dvd_left hd1 hcop.symm)
  have hd3 : d ∣ c * e := by
    rw [hmoj] at hd2; exact (Nat.dvd_add_right hd1).1 hd2
  have hd4 : d ∣ e := Nat.Coprime.dvd_of_dvd_mul_left hdc hd3
  have hd5 : d ∣ m.factorial := hd4.trans (Nat.dvd_factorial he (by omega))
  have hd6 : d ∣ c := by
    have : m.factorial ∣ c := by
      rw [hc]
      exact Dvd.dvd.mul_left (by unfold Ckap; exact Dvd.intro_left _ rfl) _
    exact hd5.trans this
  exact Nat.Coprime.eq_one_of_dvd hdc hd6

lemma Cmo_pos (K q m : ℕ) (a : ℕ → ℕ) (i : ℕ) : 0 < Cmo K q m a i := Nat.succ_pos _

lemma Cmo_le (K q m : ℕ) (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    Cmo K q m a i ≤ Cmo K q m a j := by
  unfold Cmo
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) 1

lemma Cbeta_dvd (K m : ℕ) (a : ℕ → ℕ) (i : ℕ) : (K + 1) ∣ Cbeta K m a i := by
  obtain ⟨c, hc⟩ := Mr_dvd_Ckap K m
  unfold Cbeta; rw [hc]; exact ⟨a i * (c * i), by ring⟩

lemma CT_pos (q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) : 0 < CT q m a := by unfold CT; omega

lemma CT_gt (q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) : CA m a < CT q m a := by unfold CT; omega

lemma Cbeta_F4 (K q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) (i : ℕ) :
    (Cbeta K m a i : ℝ) / (((K : ℝ) + 1) * Cmo K q m a i) =
      (a i : ℝ) / (((K : ℝ) + 1) * CT q m a) * (1 - 1 / (Cmo K q m a i : ℝ)) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hmo : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
  have hmoe : (Cmo K q m a i : ℝ) = CT q m a * (Ckap K m * i) + 1 := by
    unfold Cmo; push_cast; ring
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hb : (Cbeta K m a i : ℝ) = a i * (Ckap K m * i) := by unfold Cbeta; push_cast; ring
  rw [hb]
  field_simp
  rw [hmoe]
  ring

/-- `ε = p/q`. -/
noncomputable def Ceps (p q : ℕ) : ℝ := (p : ℝ) / q

/-- The depth `k₀`. -/
noncomputable def Ck0 (K p q m : ℕ) (a : ℕ → ℕ) : ℕ :=
  depthOf (fun k => Ceps p q / ((K : ℝ) + 2) ^ k <
    1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (Cmo K q m a m : ℝ)))
/-- The depths `k_i`. -/
noncomputable def Cki (K p q m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  depthOf (fun k => Ceps p q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) * (Cmo K q m a i : ℝ) <
    (K : ℝ) + 2)
/-- The depth `k_u`. -/
noncomputable def Cku (K p q m : ℕ) (a : ℕ → ℕ) : ℕ :=
  depthOf (fun k => Ceps p q / ((K : ℝ) + 2) ^ k ≤ 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)))

lemma Ck0_spec (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) :
    Ceps p q / ((K : ℝ) + 2) ^ (Ck0 K p q m a) <
      1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (Cmo K q m a m : ℝ)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hmo : (0 : ℝ) < Cmo K q m a m := by exact_mod_cast Cmo_pos K q m a m
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  apply depthOf_spec (P := fun k => Ceps p q / ((K : ℝ) + 2) ^ k <
    1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (Cmo K q m a m : ℝ)))
  exact exists_depth_lt K (Ceps p q) _ (by positivity)

lemma Cki_spec (K p q m : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i) * ((K : ℝ) + 1) *
      (Cmo K q m a i : ℝ) < (K : ℝ) + 2 := by
  have hmo : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  apply depthOf_spec (P := fun k => Ceps p q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) *
    (Cmo K q m a i : ℝ) < (K : ℝ) + 2)
  obtain ⟨k, hk⟩ := exists_depth_lt K (Ceps p q) (((K : ℝ) + 2) / (((K : ℝ) + 1) * Cmo K q m a i))
    (by positivity)
  refine ⟨k, ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hk
  calc _ = Ceps p q / ((K : ℝ) + 2) ^ k * (((K : ℝ) + 1) * Cmo K q m a i) := by ring
    _ < _ := hk

lemma Cmo_gt_q (K q m : ℕ) (hK : 1 ≤ K) (a : ℕ → ℕ) (hq : 0 < q) {i : ℕ} (hi : 1 ≤ i) :
    q < Cmo K q m a i := by
  have h1 : 0 < Ckap K m := Ckap_pos K m hK
  have h2 : CT q m a ≤ CT q m a * (Ckap K m * i) := by
    have : 1 ≤ Ckap K m * i := Nat.mul_pos h1 hi
    exact Nat.le_mul_of_pos_right _ this
  have h3 : q ≤ CT q m a := by unfold CT; omega
  unfold Cmo; omega

lemma Cki_ge (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) {i : ℕ}
    (hi : 1 ≤ i) :
    1 ≤ Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i) * ((K : ℝ) + 1) * (Cmo K q m a i : ℝ) := by
  have hmo : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  by_cases hk : Cki K p q m a i = 0
  · rw [hk, pow_zero, div_one]
    have h1 : (q : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_gt_q K q m hK a hq hi
    have hM1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith
    unfold Ceps
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hqr]
    have hpm : (1 : ℝ) ≤ (p : ℝ) * ((K : ℝ) + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpm hmo.le]
  · have hlt : Cki K p q m a i - 1 < Cki K p q m a i := by omega
    have hn := depthOf_min (P := fun k => Ceps p q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) *
      (Cmo K q m a i : ℝ) < (K : ℝ) + 2) hlt
    push Not at hn
    have e : ((K : ℝ) + 2) ^ (Cki K p q m a i) = ((K : ℝ) + 2) ^ (Cki K p q m a i - 1) *
        ((K : ℝ) + 2) := by
      rw [← pow_succ]; congr 1; omega
    have hX : ((K : ℝ) + 2) ≤ Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i - 1) * ((K : ℝ) + 1) *
        Cmo K q m a i := hn
    have : Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i) * ((K : ℝ) + 1) * Cmo K q m a i =
        (Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i - 1) * ((K : ℝ) + 1) * Cmo K q m a i) /
          ((K : ℝ) + 2) := by
      rw [e]; field_simp
    rw [this, le_div_iff₀ hg]; linarith

lemma C_F2 (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) {i : ℕ}
    (hi : i ∈ Icc 1 m) :
    Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i) * ((K : ℝ) + 1) * (Cmo K q m a i : ℝ) +
      K * ((K : ℝ) + 1) ^ 2 * (Ceps p q / ((K : ℝ) + 2) ^ (Ck0 K p q m a)) < (K : ℝ) + 2 := by
  have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
  have him : i ≤ m := (mem_Icc.1 hi).2
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmo : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hspec := Cki_spec K p q m a i
  have hge := Cki_ge K p q m a hK hp hq hi1
  generalize Cki K p q m a i = k at hspec hge
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, Xn = p * (K + 1) * Cmo K q m a i := ⟨_, rfl⟩
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, Yn = q * (K + 2) ^ k := ⟨_, rfl⟩
  have hXr : (Xn : ℝ) = p * ((K : ℝ) + 1) * Cmo K q m a i := by rw [hXn]; push_cast; ring
  have hYr : (Yn : ℝ) = q * ((K : ℝ) + 2) ^ k := by rw [hYn]; push_cast; ring
  have hYpos : (0 : ℝ) < Yn := by rw [hYr]; positivity
  have hXpos : (0 : ℝ) < Xn := by rw [hXr]; positivity
  have hratio : Ceps p q / ((K : ℝ) + 2) ^ k * ((K : ℝ) + 1) * Cmo K q m a i = Xn / Yn := by
    rw [hXr, hYr]; unfold Ceps; field_simp
  rw [hratio] at hspec hge ⊢
  have h1 : Yn ≤ Xn := by
    have := (le_div_iff₀ hYpos).1 hge
    have h' : (Yn : ℝ) ≤ Xn := by linarith
    exact_mod_cast h'
  have h2 : Xn < (K + 2) * Yn := by
    have := (div_lt_iff₀ hYpos).1 hspec
    exact_mod_cast this
  have h3 : (Xn : ℝ) + 1 ≤ ((K : ℝ) + 2) * Yn := by exact_mod_cast h2
  have h1r : (Yn : ℝ) ≤ Xn := by exact_mod_cast h1
  have h4 : (Xn : ℝ) / Yn + 1 / Xn ≤ (K : ℝ) + 2 := by
    have : 1 / (Xn : ℝ) ≤ 1 / Yn := one_div_le_one_div_of_le hYpos h1r
    calc (Xn : ℝ) / Yn + 1 / Xn ≤ Xn / Yn + 1 / Yn := by linarith
      _ = (Xn + 1) / Yn := by ring
      _ ≤ (((K : ℝ) + 2) * Yn) / Yn := div_le_div_of_nonneg_right h3 hYpos.le
      _ = _ := by field_simp
  -- the clock term
  have hk0 := Ck0_spec K p q m a hK hp
  have hmax : (Cmo K q m a i : ℝ) ≤ Cmo K q m a m := by exact_mod_cast Cmo_le K q m a him
  have hmaxpos : (0 : ℝ) < Cmo K q m a m := by exact_mod_cast Cmo_pos K q m a m
  generalize Ceps p q / ((K : ℝ) + 2) ^ (Ck0 K p q m a) = η0 at hk0 ⊢
  have h5 : (K : ℝ) * ((K : ℝ) + 1) ^ 2 * η0 < 1 / (p * ((K : ℝ) + 1) * Cmo K q m a m) := by
    have := mul_lt_mul_of_pos_left hk0 (by positivity : (0 : ℝ) < K * ((K : ℝ) + 1) ^ 2)
    calc _ < (K : ℝ) * ((K : ℝ) + 1) ^ 2 *
          (1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (Cmo K q m a m : ℝ))) := this
      _ = _ := by field_simp
  have h6 : 1 / ((p : ℝ) * ((K : ℝ) + 1) * Cmo K q m a m) ≤ 1 / Xn := by
    rw [hXr]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  linarith

lemma Cku_spec (K p q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) :
    Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a) ≤ 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have : ∃ k, Ceps p q / ((K : ℝ) + 2) ^ k ≤ 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) := by
    obtain ⟨k, hk⟩ := exists_depth_lt K (Ceps p q) (1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)))
      (by positivity)
    exact ⟨k, hk.le⟩
  exact depthOf_spec (P := fun k => Ceps p q / ((K : ℝ) + 2) ^ k ≤
    1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ))) this

lemma Cku_gt (K p q m : ℕ) (a : ℕ → ℕ) (hp : 0 < p) (hq : 0 < q) :
    1 / (2 * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (CT q m a : ℝ)) <
      Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a) := by
  have hT : (q : ℝ) ≤ CT q m a := by
    have : q ≤ CT q m a := by unfold CT; omega
    exact_mod_cast this
  have hTpos : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hM : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hspec := Cku_spec K p q m a hq
  have hε : 1 / (q : ℝ) ≤ Ceps p q := by
    unfold Ceps; exact div_le_div_of_nonneg_right hpr hqr.le
  have hk : Cku K p q m a ≠ 0 := by
    intro h0
    rw [h0, pow_zero, div_one] at hspec
    have h1 : 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) < 1 / (q : ℝ) := by
      apply one_div_lt_one_div_of_lt hqr
      nlinarith
    linarith
  have hlt : Cku K p q m a - 1 < Cku K p q m a := by omega
  have hn := depthOf_min (P := fun k => Ceps p q / ((K : ℝ) + 2) ^ k ≤
    1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ))) hlt
  push Not at hn
  have e : ((K : ℝ) + 2) ^ (Cku K p q m a) = ((K : ℝ) + 2) ^ (Cku K p q m a - 1) *
      ((K : ℝ) + 2) := by
    rw [← pow_succ]; congr 1; omega
  have e2 : Ceps p q / (((K : ℝ) + 2) ^ (Cku K p q m a - 1) * ((K : ℝ) + 2)) =
      Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a - 1) / ((K : ℝ) + 2) := by rw [div_div]
  rw [e, e2, lt_div_iff₀ hg]
  have : 1 / (2 * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (CT q m a : ℝ)) * ((K : ℝ) + 2) =
      1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) := by field_simp
  rw [this]; exact hn

lemma Cmo_big (K q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hq : 0 < q) :
    2 * ((K : ℝ) + 2) * K * ((K : ℝ) + 1) * (CT q m a : ℝ) < (Cmo K q m a 1 : ℝ) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hkap : (Ckap K m : ℝ) = 2 * K * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (m.factorial : ℝ) := by
    unfold Ckap; push_cast; ring
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hpos : (0 : ℝ) ≤ 2 * K * ((K : ℝ) + 2) * ((K : ℝ) + 1) := by positivity
  have hkap2 : 2 * K * ((K : ℝ) + 2) * ((K : ℝ) + 1) ≤ (Ckap K m : ℝ) := by
    rw [hkap]; nlinarith
  have hmo : (Cmo K q m a 1 : ℝ) = CT q m a * (Ckap K m * 1) + 1 := by
    unfold Cmo; push_cast; ring
  rw [hmo]
  nlinarith [mul_le_mul_of_nonneg_left hkap2 hT.le]

lemma C_E1_le (K q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) :
    ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a i) ≤
      (CA m a : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a 1) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hmo1 : (0 : ℝ) < Cmo K q m a 1 := by exact_mod_cast Cmo_pos K q m a 1
  calc _ ≤ ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
        have : (Cmo K q m a 1 : ℝ) ≤ Cmo K q m a i := by exact_mod_cast Cmo_le K q m a hi1
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left this (by positivity))
    _ = _ := by
        rw [← Finset.sum_div]; unfold CA; push_cast; rfl

lemma C_S3_le (K q m : ℕ) (a : ℕ → ℕ) (hq : 0 < q) :
    ∑ i ∈ Icc 1 m, (Cbeta K m a i : ℝ) / (Cmo K q m a i : ℝ) ≤ 1 := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have h1 : ∑ i ∈ Icc 1 m, (Cbeta K m a i : ℝ) / (Cmo K q m a i : ℝ) ≤
      ∑ i ∈ Icc 1 m, (a i : ℝ) / (CT q m a : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hmo : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
    rw [div_le_div_iff₀ hmo hT]
    have hb : (Cbeta K m a i : ℝ) = a i * (Ckap K m * i) := by unfold Cbeta; push_cast; ring
    have hmoe : (Cmo K q m a i : ℝ) = CT q m a * (Ckap K m * i) + 1 := by
      unfold Cmo; push_cast; ring
    rw [hb, hmoe]
    have : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
    nlinarith
  have h2 : ∑ i ∈ Icc 1 m, (a i : ℝ) / (CT q m a : ℝ) = (CA m a : ℝ) / (CT q m a : ℝ) := by
    rw [← Finset.sum_div]; unfold CA; push_cast; rfl
  have h3 : (CA m a : ℝ) / (CT q m a : ℝ) ≤ 1 := by
    rw [div_le_one hT]; exact_mod_cast (CT_gt q m a hq).le
  linarith

lemma F3_arith (g K Mr T A mo1 mmax p η0 ηu E1 S3 : ℝ) (hK : 1 ≤ K) (hg3 : 3 ≤ g)
    (hMr : 2 ≤ Mr) (hT : 0 < T) (hA : 0 ≤ A) (hAT : A ≤ T) (hp : 1 ≤ p)
    (hbig : 2 * g * K * Mr * T < mo1) (hmm : mo1 ≤ mmax) (hηu : ηu ≤ 1 / (2 * Mr * T))
    (hE1 : E1 ≤ A / (Mr * T * mo1)) (hS3 : 0 ≤ S3) (hS3' : S3 ≤ 1) (hη0 : 0 ≤ η0)
    (hη0' : η0 < 1 / (p * K * Mr ^ 3 * mmax)) :
    ηu + E1 + η0 * (1 + Mr * S3) < 1 / (Mr * T) := by
  have hMrpos : 0 < Mr := by linarith
  have hKpos : 0 < K := by linarith
  have hP : 6 * Mr * T ≤ 2 * g * K * Mr * T := by
    have h1 : 6 ≤ 2 * g * K := by nlinarith
    nlinarith [mul_pos hMrpos hT]
  have hmo6 : 6 * Mr * T < mmax := by linarith
  have hmo1pos : 0 < mo1 := by nlinarith [mul_pos hMrpos hT]
  have hmmpos : 0 < mmax := by linarith
  -- E1
  have hE1' : E1 ≤ 1 / (6 * Mr * T) := by
    refine hE1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6A : 6 * A ≤ mo1 := by nlinarith [mul_pos hMrpos hT]
    nlinarith [mul_le_mul_of_nonneg_left h6A (mul_pos hMrpos hT).le]
  -- E0
  have hE0 : η0 * (1 + Mr * S3) < 1 / (6 * Mr * T) := by
    have h1 : η0 * (1 + Mr * S3) ≤ η0 * (1 + Mr) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hη0
    have h2 : 1 / ((p : ℝ) * K * Mr ^ 3 * mmax) ≤ 1 / (Mr ^ 3 * mmax) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : 1 ≤ p * K := by nlinarith
      nlinarith [mul_pos (pow_pos hMrpos 3) hmmpos]
    have h3 : (1 + Mr) * (1 / (Mr ^ 3 * mmax)) ≤ 1 / (6 * Mr * T) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 4 ≤ Mr ^ 2 := by nlinarith
      have h4 : 1 + Mr ≤ Mr ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hMrpos.le]
      have h5 : Mr ^ 3 * (6 * Mr * T) ≤ Mr ^ 3 * mmax :=
        mul_le_mul_of_nonneg_left hmo6.le (by positivity)
      nlinarith [mul_pos hMrpos hT, mul_le_mul_of_nonneg_right h4 (mul_pos hMrpos hT).le]
    have h4 : η0 * (1 + Mr) < (1 + Mr) * (1 / (Mr ^ 3 * mmax)) := by
      have := mul_lt_mul_of_pos_left (hη0'.trans_le h2) (by linarith : 0 < 1 + Mr)
      linarith
    linarith
  have hc : 0 < 1 / (Mr * T) := by positivity
  have e1 : 1 / (2 * Mr * T) = (1 / (Mr * T)) / 2 := by field_simp
  have e2 : 1 / (6 * Mr * T) = (1 / (Mr * T)) / 6 := by field_simp
  rw [e1] at hηu; rw [e2] at hE1' hE0
  linarith

lemma C_F3a (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) :
    (K : ℝ) * ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a i) ≤
      Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hAT : (CA m a : ℝ) ≤ CT q m a := by exact_mod_cast (CT_gt q m a hq).le
  have hA : (0 : ℝ) ≤ CA m a := Nat.cast_nonneg _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hbig := Cmo_big K q m a hK hq
  have hmo1 : (0 : ℝ) < Cmo K q m a 1 := by exact_mod_cast Cmo_pos K q m a 1
  have hE1 := C_E1_le K q m a hq
  have hgt := Cku_gt K p q m a hp hq
  refine le_trans ?_ hgt.le
  refine (mul_le_mul_of_nonneg_left hE1 (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  set P : ℝ := 2 * ((K : ℝ) + 2) * K * ((K : ℝ) + 1) * CT q m a with hP
  have hPpos : 0 < P := by rw [hP]; positivity
  have h1 : (K : ℝ) * CA m a * (2 * ((K : ℝ) + 2) * ((K : ℝ) + 1) * CT q m a) = P * CA m a := by
    rw [hP]; ring
  rw [h1]
  have h2 : (CA m a : ℝ) ≤ ((K : ℝ) + 1) * CT q m a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hPpos.le,
    mul_lt_mul_of_pos_left hbig (by positivity : (0 : ℝ) < ((K : ℝ) + 1) * CT q m a)]

lemma C_F3b (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) (hm : 1 ≤ m) :
    Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a) +
      ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a i) +
      Ceps p q / ((K : ℝ) + 2) ^ (Ck0 K p q m a) *
        (1 + ((K : ℝ) + 1) * ∑ i ∈ Icc 1 m, (Cbeta K m a i : ℝ) / (Cmo K q m a i : ℝ)) <
      1 / (((K : ℝ) + 1) * CT q m a) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hAT : (CA m a : ℝ) ≤ CT q m a := by exact_mod_cast (CT_gt q m a hq).le
  have hA : (0 : ℝ) ≤ CA m a := Nat.cast_nonneg _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmax : (Cmo K q m a 1 : ℝ) ≤ Cmo K q m a m := by exact_mod_cast Cmo_le K q m a hm
  have hS3nn : 0 ≤ ∑ i ∈ Icc 1 m, (Cbeta K m a i : ℝ) / (Cmo K q m a i : ℝ) :=
    Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hη0 : 0 ≤ Ceps p q / ((K : ℝ) + 2) ^ (Ck0 K p q m a) := by
    unfold Ceps; positivity
  exact F3_arith ((K : ℝ) + 2) K ((K : ℝ) + 1) (CT q m a) (CA m a) (Cmo K q m a 1)
    (Cmo K q m a m) p _ _ _ _ hKr (by linarith) (by linarith) hT hA hAT hpr
    (Cmo_big K q m a hK hq) hmax (Cku_spec K p q m a hq) (C_E1_le K q m a hq) hS3nn
    (C_S3_le K q m a hq) hη0 (Ck0_spec K p q m a hK hp)

/-- The concrete instance of `NPData` built from the constants of Section 4:
`ε = p/q`, `T = A+q`, `κ = 2K(K+2)(K+1)m!`, `m_i = Tκ i + 1`, `β_i = a_i κ i`, with the depths
defined as least solutions. -/
noncomputable def concreteData (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hm : 1 ≤ m) (hE : EHyp K (Ceps p q)) : NPData where
  K := K
  hK := hK
  ε := Ceps p q
  hE := hE
  m := m
  a := a
  T := CT q m a
  mo := Cmo K q m a
  β := Cbeta K m a
  k0 := Ck0 K p q m a
  ki := Cki K p q m a
  ku := Cku K p q m a
  hmo1 := fun i _ => Cmo_mod K q m hK a i
  hmocop := fun i hi j hj hij => by
    have hi1 := (mem_Icc.1 hi).1
    have hj1 := (mem_Icc.1 hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · exact Cmo_cop K q m a i j hi1 h (mem_Icc.1 hj).2
    · exact (Cmo_cop K q m a j i hj1 h (mem_Icc.1 hi).2).symm
  hβM := fun i _ => Cbeta_dvd K m a i
  hF4 := fun i _ => Cbeta_F4 K q m a hq i
  hT := CT_gt q m a hq
  hηi := fun i hi => Cki_ge K p q m a hK hp hq (mem_Icc.1 hi).1
  hF2 := fun i hi => C_F2 K p q m a hK hp hq hi
  hF3a := C_F3a K p q m a hK hp hq
  hF3b := C_F3b K p q m a hK hp hq hm

/-- **Proposition (Section 4), concrete form.**  With the constants of the note, the speed set
`V` of the reduction is `(1/(K+1) - p/q)`-lonely iff the PARTITION instance `a₁,…,a_m`
(`m ≥ 1`) is a yes instance. -/
theorem reduction_correct (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hm : 1 ≤ m) (hE : EHyp K (Ceps p q)) :
    Lonely (concreteData K p q m a hK hp hq hm hE).V (1 / ((K : ℝ) + 1) - Ceps p q) ↔
      PartitionYes a m :=
  (concreteData K p q m a hK hp hq hm hE).main

end LonelyNP

open LonelyNP in
#print axioms lonely_endpoint
open LonelyNP in
#print axioms lonely_iff_verify
open LonelyNP in
#print axioms block_lemma
open LonelyNP in
#print axioms chain_lemma
open LonelyNP in
#print axioms NPData.complete
open LonelyNP in
#print axioms NPData.sound
open LonelyNP in
#print axioms NPData.main
open LonelyNP in
#print axioms reduction_correct
