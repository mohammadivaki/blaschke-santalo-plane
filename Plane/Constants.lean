import LpStability.PlanarAttainment

/-!
# Constants in (3.5)–(3.7)
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


def osc : ℝ := 2 ^ (25 / 6 : ℝ)
def error (ε : ℝ) := osc * Real.sqrt ε * (1+ε) ^ (2/3 : ℝ)
def lower (ε : ℝ) := 1 / Real.sqrt (1+ε) - 8 * Real.sqrt ε
def imageFactor (ε : ℝ) := ((1 + error ε) / (1 - error ε)) ^ (3/2 : ℝ)
def comparisonFactor (ε : ℝ) := (1 + 8 * Real.sqrt ε) / lower ε

theorem osc_eq : osc = 2 * Real.sqrt 32 * (4 : ℝ) ^ (1/3 : ℝ) := by
  rw [osc, Real.sqrt_eq_rpow,show (32:ℝ) = 2^(5:ℕ) by norm_num,
    show (4:ℝ) = 2^(2:ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  conv_rhs => lhs; lhs; rw [← Real.rpow_one 2]
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem osc_pos : 0 < osc := by unfold osc; positivity

theorem error_bounds {ε : ℝ} (he : 0 ≤ ε) (hs : Real.sqrt ε ≤ 1 / 512) :
    0 ≤ error ε ∧ error ε ≤ 64 * Real.sqrt ε := by
  have hc : osc ≤ 32 := by
    unfold osc
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (25/6:ℝ) ≤ (5:ℕ))
    norm_num at hh
    exact hh
  have hx : ε ≤ 1 := by nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg ε]
  have hb : (1+ε) ^ (2/3:ℝ) ≤ 2 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+ε)
      (by norm_num : (2/3:ℝ) ≤ 1)) ?_
    rw [Real.rpow_one]
    linarith
  have hp := osc_pos
  unfold error
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 32 * Real.sqrt ε * 2 := by gcongr
    _ = _ := by ring

theorem lower_bound {ε : ℝ} (he : 0 ≤ ε) (hs : Real.sqrt ε ≤ 1 / 512) :
    1 - 9 * Real.sqrt ε ≤ lower ε := by
  have hn := Real.sqrt_nonneg ε
  have ht := Real.sqrt_pos.mpr (show 0 < 1+ε by linarith)
  have he' : ε ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt he]
  have hu : Real.sqrt (1+ε) ≤ 1 + Real.sqrt ε := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hi : 1-Real.sqrt ε ≤ 1 / Real.sqrt (1+ε) := by
    rw [le_div_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-Real.sqrt ε)]
  unfold lower
  linarith

theorem small_error {ε : ℝ} (he : 0 ≤ ε) (hs : Real.sqrt ε ≤ 1 / 512) :
    0 < 1 - error ε ∧ 0 < lower ε := by
  constructor
  · linarith [(error_bounds he hs).2]
  · linarith [lower_bound he hs]

/-- The product on p. 458 is at most 1 + γ√ε for all sufficiently small ε. -/
theorem factors_bound {ε : ℝ} (he : 0 ≤ ε) (hs : Real.sqrt ε ≤ 1 / 512) :
    imageFactor ε * comparisonFactor ε ≤ 1 + 1024 * Real.sqrt ε := by
  obtain ⟨hl,hu⟩ := error_bounds he hs
  obtain ⟨hp,hq⟩ := small_error he hs
  have hn := Real.sqrt_nonneg ε
  have hc : comparisonFactor ε ≤ 1+34*Real.sqrt ε := by
    rw [comparisonFactor,div_le_iff₀ hq]
    have hb := lower_bound he hs
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+34*Real.sqrt ε)]
  have hi : imageFactor ε ≤ 1+768*Real.sqrt ε := by
    have ha : 1 ≤ (1+error ε)/(1-error ε) := (one_le_div hp).mpr (by linarith)
    have hb : (1+error ε)/(1-error ε) ≤ 1+256*Real.sqrt ε := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hu hn]
    unfold imageFactor
    refine le_trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (3/2:ℝ) ≤ 2)) ?_
    rw [Real.rpow_two]
    refine le_trans (pow_le_pow_left₀ (zero_le_one.trans ha) hb 2) ?_
    nlinarith
  have hcp : 0 ≤ comparisonFactor ε := by unfold comparisonFactor; positivity
  exact (mul_le_mul hi hc hcp (by positivity)).trans (by nlinarith)

end Plane
