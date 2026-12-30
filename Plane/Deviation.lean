import Plane.Groemer
import Plane.Constants
import LpStability.PlanarCorollary
import LpStability.PlanarProduct

/-!
# The estimates (3.2)–(3.5)

In (3.3) retain 32 / V(K) before bounding it by 32 / π. This yields
32ε in (3.4), which gives the coefficient in (3.5).
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open Real
open ConvexBody (mixedQuermassintegral)

theorem eq32 {ε : ℝ} (he : 0 ≤ ε) (h0 : HasOriginInInterior K)
    (hp : π^2 / (1+ε) ≤ vol K * vol (polarBody K h0))
    (hl : vol K * vol (polarBody K h0) ≤ π^2 * (vol L / vol K))
    (hv : vol L ≤ vol K) (hm : mixedQuermassintegral 0 L K = vol K) :
    (1 / (1+ε) ≤ vol L / vol K ∧ vol L / vol K ≤ 1) ∧
    mixedQuermassintegral 0 L K ^ 2 / (vol K * vol L) - 1 ≤ ε := by
  have ha := vol_pos_of_hasOriginInInterior h0
  have hr : 1 / (1+ε) ≤ vol L / vol K := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pi_pos)
    rw [← mul_div_assoc,mul_one]
    exact hp.trans hl
  refine ⟨⟨hr,(div_le_one ha).mpr hv⟩,?_⟩
  have hb : 0 < vol L := by
    have hb' : 0 < vol L / vol K := lt_of_lt_of_le (by positivity) hr
    simpa only [div_mul_cancel₀ _ ha.ne'] using mul_pos hb' ha
  rw [hm,sub_le_iff_le_add,div_le_iff₀ (mul_pos ha hb)]
  rw [div_le_div_iff₀ (by positivity) ha] at hr
  nlinarith only [mul_le_mul_of_nonneg_left hr ha.le]

theorem john_areas (h0 : HasOriginInInterior K)
    (hj : ∀ u, 1 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ √2) :
    π ≤ vol K ∧ vol K ≤ 2*π ∧ vol K / vol (polarBody K h0) ≤ 4 := by
  have hi : unitBall 2 ≤ K := le_iff_supportOnSphere_le.mpr fun u ↦ by
    rw [supportOnSphere_unitBall]; exact (hj u).1
  have ho : K ≤ √2 • unitBall 2 := le_iff_supportOnSphere_le.mpr fun u ↦ by
    rw [supportOnSphere_smul_body _ (sqrt_nonneg _),supportOnSphere_unitBall,mul_one]
    exact (hj u).2
  have ha := vol_mono hi
  have hb := vol_mono ho
  rw [Planar.disk_area] at ha
  rw [vol_smul_of_nonneg (sqrt_nonneg _), sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Planar.disk_area] at hb
  have hp : (1:ℝ)/2 ≤ powerMean (-2) K := by
    have hh := avg_mono (f := fun _ ↦ (1:ℝ)/2) continuous_const (cont_power h0 (-2)) (fun u ↦ by
      have hh := supportOnSphere_pos_of_hasOriginInInterior h0 u
      rw [rpow_neg hh.le,rpow_two,← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hh) ((pow_le_pow_left₀ hh.le (hj u).2 2).trans_eq (sq_sqrt (by norm_num))))
    rw [avg_const le_rfl] at hh
    exact hh
  rw [Planar.polar_average h0,Planar.disk_area,le_div_iff₀ pi_pos] at hp
  refine ⟨ha,hb,(div_le_iff₀ (by linarith [pi_pos])).mpr ?_⟩
  linarith

private theorem deviation_identity {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    x^2 / b * (√b / √a - y/x)^2 = (x / √a - y / √b)^2 := by
  rw [show x / √a - y / √b = x / √b * (√b / √a - y/x) by field_simp,
    mul_pow,div_pow,sq_sqrt hb.le]

/-- (3.3) and (3.4), with the unrounded estimate needed in (3.5). -/
theorem eq33_34 {ε : ℝ} (he : 0 ≤ ε) (h0 : HasOriginInInterior K)
    (hl : HasOriginInInterior L) (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L)
    (hj : ∀ u, 1 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ √2)
    (hv : vol L ≤ vol K)
    (hm : mixedQuermassintegral 0 L K ^ 2 / (vol K * vol L) - 1 ≤ ε)
    (u : Sphere 2) :
    let d := √(vol L) / √(vol K) - supportOnSphere L u / supportOnSphere K u
    vol K * (supportOnSphere K u ^ 2 / vol L * d^2) ≤ 32*ε ∧
    supportOnSphere K u ^ 2 / vol K * d^2 ≤ 32 / π * ε ∧
    d^2 ≤ 32 * ε ∧ d^2 ≤ 64 * ε := by
  intro d
  have ha := vol_pos_of_hasOriginInInterior h0
  have hb := vol_pos_of_hasOriginInInterior hl
  have hx := (hj u).1
  have hd : 1 ≤ supportOnSphere K u ^ 2 := by nlinarith
  have hh := (groemer h0 hl hs ht
    (d := 2 * √2) (fun v ↦ by linarith [(hj v).2]) u).trans hm
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num)] at hh
  have h1 : vol K * (supportOnSphere K u ^ 2 / vol L * d^2) ≤ 32 * ε := by
    unfold d
    rw [deviation_identity ha hb (by linarith)]
    linarith only [hh]
  have h2 : supportOnSphere K u ^ 2 * d^2 ≤ 32 * ε := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hb] at h1
    apply le_of_mul_le_mul_left _ ha
    linarith only [h1,mul_le_mul_of_nonneg_left hv he]
  have h3 : d^2 ≤ 32 * ε := by nlinarith only [h2,mul_le_mul_of_nonneg_right hd (sq_nonneg d)]
  refine ⟨h1,?_,h3,by linarith⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h2 ha.le).trans
    (div_le_div_of_nonneg_left (by positivity) pi_pos (john_areas h0 hj).1)

/-- The affine support function of the curvature image, by (2.2). -/
theorem affine_image (h0 : HasOriginInInterior K) (hL : L.IsSmoothStrictlyConvex)
    (hl : HasOriginInInterior L)
    (hf : ∀ u, curvatureFn le_rfl hL.isC2Plus u =
      (vol K / vol (polarBody K h0)) / (supportOnSphere K u)^3) (u : Sphere 2) :
    density (-2) L u ^ (1/3 : ℝ) =
      (vol K / vol (polarBody K h0)) ^ (1/3 : ℝ) *
      (supportOnSphere L u / supportOnSphere K u) := by
  have ha := vol_pos_of_hasOriginInInterior h0
  have hb := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hx := supportOnSphere_pos_of_hasOriginInInterior h0 u
  rw [← Planar.affine_support_eq hL hl,hf,Real.div_rpow (div_pos ha hb).le (by positivity),
    show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hx.le (by decide : (3:ℕ) ≠ 0)]
  ring

/-- Inequality (3.5) in equivalent two-direction form. -/
theorem eq35 {ε : ℝ} (_he : 0 ≤ ε) (h0 : HasOriginInInterior K)
    (hL : L.IsSmoothStrictlyConvex) (hl : HasOriginInInterior L)
    (hj : ∀ u, 1 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ √2)
    (hf : ∀ u, curvatureFn le_rfl hL.isC2Plus u =
      (vol K / vol (polarBody K h0)) / (supportOnSphere K u)^3)
    (hd : ∀ u, (√(vol L) / √(vol K) - supportOnSphere L u / supportOnSphere K u)^2 ≤ 32*ε)
    (u v : Sphere 2) :
    density (-2) L u ^ (1/3:ℝ) - density (-2) L v ^ (1/3:ℝ) ≤ osc * √ε := by
  have ha := vol_pos_of_hasOriginInInterior h0
  have hb := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hh (w : Sphere 2) :
      |√(vol L) / √(vol K) - supportOnSphere L w / supportOnSphere K w| ≤ √32 * √ε := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 32),← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (hd w)
  rw [affine_image h0 hL hl hf,affine_image h0 hL hl hf,← mul_sub,osc_eq]
  have hx := Real.rpow_le_rpow (div_pos ha hb).le (john_areas h0 hj).2.2
    (by norm_num : (0:ℝ) ≤ 1/3)
  refine le_trans (b := (vol K / vol (polarBody K h0)) ^ (1/3:ℝ) * (2 * √32 * √ε)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [(abs_le.mp (hh u)).1,(abs_le.mp (hh v)).2]
  · linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2 * √32 * √ε)]

end Plane
