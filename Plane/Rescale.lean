import Plane.EllipseCorollary
import Plane.Constants
import LpStability.PlanarCorollary
import LpStability.AffineScale
import LpStability.PlanarLocal

/-!
# Rescaling the curvature image and applying Corollary 4 twice
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open Real

private theorem affine_scale (hL : L.IsSmoothStrictlyConvex)
    (hl : HasOriginInInterior L) {r : ℝ} (hr : 0 < r) (u : Sphere 2) :
    density (-2) (√r • L) u ^ (1/3:ℝ) = r ^ (2/3:ℝ) * density (-2) L u ^ (1/3:ℝ) := by
  rw [density_smul le_rfl hL.isC2Plus hl (sqrt_pos.mpr hr)]
  have he : (√r) ^ ((1:ℝ) - -2) * (√r) ^ (2-1:ℕ) = r^2 := by
    rw [show (1:ℝ) - -2 = ((3:ℕ):ℝ) by norm_num,rpow_natCast,
      show 2-1 = (1:ℕ) by decide,← pow_add,show 3+1 = (2*2:ℕ) by decide,pow_mul,sq_sqrt hr.le]
  rw [he,mul_rpow (sq_nonneg _) (density_pos hL.isC2Plus hl _ _).le,
    ← Real.rpow_natCast_mul hr.le]
  norm_num [show (2:ℝ)*(1/3) = 2/3 by ring]

private theorem normalized_bounds (hL : L.IsSmoothStrictlyConvex)
    (hl : HasOriginInInterior L) (hs : IsOriginSymmetric L)
    (hv : vol L = π) {d : ℝ} (hd : ∀ u v, density (-2) L u ^ (1/3:ℝ) -
      density (-2) L v ^ (1/3:ℝ) ≤ d) (u : Sphere 2) :
    1 - d ≤ density (-2) L u ^ (1/3:ℝ) ∧ density (-2) L u ^ (1/3:ℝ) ≤ 1 + d := by
  have hc := density_cont le_rfl hL.isC2Plus hl (-2)
  have := sphere_nonempty (show 2 ≤ 2 from le_rfl)
  obtain ⟨x,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨y,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hp := density_pos hL.isC2Plus hl (-2)
  have HH := (corollary_four hL hs (rpow_pos_of_pos (hp x) (1/3:ℝ))
    (rpow_pos_of_pos (hp y) (1/3:ℝ)) (fun v ↦ by
      rw [Planar.affine_support_eq hL hl]
      exact ⟨rpow_le_rpow (hp x).le (hx.2 (mem_univ v)) (by norm_num),
        rpow_le_rpow (hp v).le (hy.2 (mem_univ v)) (by norm_num)⟩)).1 hv
  constructor <;> linarith only [HH.1,HH.2,hd u x,hd y u]

/-- Inequality (3.6), using the normalization to area π on pp. 456–457. -/
theorem eq36 {ε : ℝ} (he : 0 ≤ ε) (he' : √ε ≤ 1 / 512)
    (hL : L.IsSmoothStrictlyConvex) (hl : HasOriginInInterior L) (hs : IsOriginSymmetric L)
    (hr : π / vol L ≤ 1+ε)
    (hd : ∀ u v, density (-2) L u ^ (1/3:ℝ) - density (-2) L v ^ (1/3:ℝ) ≤ osc * √ε) :
    BanachMazur L (unitBall 2) ≤ imageFactor ε := by
  let r := π / vol L
  let A := √r • L
  have ha := vol_pos_of_hasOriginInInterior hl
  have hp : 0 < r := div_pos pi_pos ha
  have ht := sqrt_pos.mpr hp
  have hA : A.IsSmoothStrictlyConvex := smooth_smul hL ht
  have h0 : HasOriginInInterior A := hasOriginInInterior_smul ht hl
  have hsym : IsOriginSymmetric A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,hs _ hx,smul_neg _ _⟩
  have hv : vol A = π := by
    unfold A
    rw [vol_smul_of_nonneg ht.le,sq_sqrt hp.le,div_mul_cancel₀ _ ha.ne']
  have hh (u v : Sphere 2) :
      density (-2) A u ^ (1/3:ℝ) - density (-2) A v ^ (1/3:ℝ) ≤ error ε := by
    unfold A
    rw [affine_scale hL hl hp,affine_scale hL hl hp,← mul_sub,error,mul_comm (osc * √ε)]
    have hc := osc_pos
    exact (mul_le_mul_of_nonneg_left (hd u v) (rpow_nonneg hp.le _)).trans
      (mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le hr (by norm_num)) (by positivity))
  have hb := normalized_bounds hA h0 hsym hv hh
  have he₁ := (small_error he he').1
  have he₂ : 0 < 1 + error ε := by linarith [(error_bounds he he').1]
  have h := (corollary_four hA hsym he₁ he₂ (fun u ↦ by
    rw [Planar.affine_support_eq hA h0]; exact hb u)).2
  unfold A at h
  rw [Planar.bm_scale _ ht] at h
  exact h

end Plane
