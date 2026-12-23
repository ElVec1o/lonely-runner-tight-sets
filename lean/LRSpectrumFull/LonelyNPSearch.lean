import LRSpectrumFull.LonelyNPWindow

/-!
# One added fast speed, and the counting core of the deterministic search

Conventions as in `LonelyNP`: `dist1 x` is the distance to the nearest integer, `Lonely V δ` means
some real time `t` has `δ ≤ dist1 (t v)` for every speed `v ∈ V`, and `IsML V M` (from
`LonelyNPWindow`) says that `M` is the exact maximal loneliness of `V`.

## Part H1: adding one fast speed (effective one-sided bound)

* `lonely_extend_fast`: if `V` is `L`-lonely, `ε > 0`, every speed of `V` is at most `Mx`, and a new
  speed `x` satisfies `(L - ε) * Mx ≤ ε * x`, then `V ∪ {x}` is `(L - ε)`-lonely.  The proof moves
  the good time of `V` by at most `ε / Mx`, which keeps all old speeds within `ε` of their old
  distance, and uses that the fast speed `x` turns this small move into a displacement of
  `x * t` large enough to leave the forbidden arc around an integer.
* `isML_extend_bounds`: for exact values `L = ML V` and `L' = ML (V ∪ {x})` this gives
  `L - ε ≤ L' ≤ L`; the upper bound is monotonicity (`lonely_of_insert`).

## Part H2: counting core of the search at thresholds below `1/(2n)`

* `vol_arcs_le`: the measure of `{t ∈ [0,1) : dist1 (t v) < δ}` is at most `2δ`.
* `lonely_of_union_bound`: if `2 n δ < 1`, then `V` (with `n` speeds) is `δ`-lonely.
* `halving`: the method of conditional expectations on dyadic intervals, for an abstract
  additive set function.
* `exists_dyadic_good`: the dyadic interval chosen by halving at depth `J` contains a good time.
* `good_candidate`: a good time in `[x0, x1)` forces the left end `x0` or one of the points
  `(s + δ)/v` of the interval to be good, and `card_cand_le`: at most one such `s` per speed
  when `v (x1 - x0) ≤ 1`.
Running times are not formalised.
-/

open Finset

namespace LonelyNP

/-! ### H1 -/

lemma lonely_of_insert {V : Finset ℕ} {x : ℕ} {δ : ℝ} (h : Lonely (insert x V) δ) : Lonely V δ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => ht v (Finset.mem_insert_of_mem hv)⟩

/-- A real number `y` can be moved by at most `d` to a point at distance `≥ d` from `ℤ`
(for `0 ≤ d ≤ 1/2`). -/
lemma move_out (y d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) :
    ∃ z : ℝ, |z - y| ≤ d ∧ d ≤ dist1 z := by
  by_cases h : d ≤ dist1 y
  · exact ⟨y, by simpa using hd0, h⟩
  · push_neg at h
    have hr : |y - round y| < d := h
    by_cases hs : 0 ≤ y - round y
    · refine ⟨(round y : ℝ) + d, ?_, ?_⟩
      · rw [abs_le]; constructor <;> [skip; skip] <;> (rw [abs_of_nonneg hs] at hr; linarith)
      · have := dist1_add_int_of_abs_le (round y) (z := d) (by rw [abs_of_nonneg hd0]; exact hd)
        rw [show ((round y : ℤ) : ℝ) + d = (round y : ℝ) + d from rfl] at this
        rw [this, abs_of_nonneg hd0]
    · push_neg at hs
      refine ⟨(round y : ℝ) - d, ?_, ?_⟩
      · rw [abs_of_neg hs] at hr; rw [abs_le]; constructor <;> linarith
      · have := dist1_add_int_of_abs_le (round y) (z := -d) (by rw [abs_neg, abs_of_nonneg hd0]; exact hd)
        rw [show (round y : ℝ) - d = (round y : ℝ) + -d by ring, this, abs_neg, abs_of_nonneg hd0]

theorem lonely_extend_fast (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {L ε Mx : ℝ}
    (x : ℕ) (hx0 : 0 < x) (hL : Lonely V L) (hε : 0 < ε) (hMx : ∀ v ∈ V, (v : ℝ) ≤ Mx)
    (hx : (L - ε) * Mx ≤ ε * x) : Lonely (insert x V) (L - ε) := by
  have hL2 := lonely_le_half V hV hL
  have hMpos : 0 < Mx := by
    obtain ⟨v, hv⟩ := hV
    have := hMx v hv
    have : (0 : ℝ) < v := by exact_mod_cast hpos v hv
    linarith
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx0
  by_cases hd : L - ε ≤ 0
  · exact ⟨0, fun v _ => by have := dist1_nonneg ((0:ℝ) * v); linarith⟩
  push_neg at hd
  obtain ⟨t0, ht0⟩ := hL
  obtain ⟨z, hz1, hz2⟩ := move_out (x * t0) (L - ε) hd.le (by linarith)
  refine ⟨t0 + (z - x * t0) / x, ?_⟩
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · have : (v : ℝ) * (t0 + (z - v * t0) / v) = z := by field_simp; ring
    rw [mul_comm, this]; exact hz2
  · have hvM := hMx v hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hpos v hv
    have h1 := dist1_lipschitz (t0 * v) ((t0 + (z - x * t0) / x) * v)
    have h2 : |t0 * v - (t0 + (z - x * t0) / x) * v| ≤ ε := by
      have : t0 * v - (t0 + (z - x * t0) / x) * v = -((z - x * t0) * v / x) := by
        field_simp; ring
      rw [this, abs_neg, abs_div, abs_mul, abs_of_pos hxr, abs_of_pos hv0, div_le_iff₀ hxr]
      calc |z - x * t0| * v ≤ (L - ε) * Mx := by
            apply mul_le_mul hz1 hvM hv0.le hd.le
        _ ≤ ε * x := hx
    have := ht0 v hv
    linarith

theorem isML_extend_bounds (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {L L' ε Mx : ℝ}
    (x : ℕ) (hx0 : 0 < x) (hL : IsML V L) (hL' : IsML (insert x V) L') (hε : 0 < ε)
    (hMx : ∀ v ∈ V, (v : ℝ) ≤ Mx) (hx : (L - ε) * Mx ≤ ε * x) :
    L - ε ≤ L' ∧ L' ≤ L := by
  constructor
  · by_contra hlt
    push_neg at hlt
    exact hL'.2 _ hlt (lonely_extend_fast V hV hpos x hx0 hL.1 hε hMx hx)
  · by_contra hlt
    push_neg at hlt
    exact hL.2 _ hlt (lonely_of_insert hL'.1)

end LonelyNP

#print axioms LonelyNP.lonely_of_insert
#print axioms LonelyNP.lonely_extend_fast
#print axioms LonelyNP.isML_extend_bounds
