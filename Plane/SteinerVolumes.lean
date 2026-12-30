import LpStability.PlanarPole
import LpStability.Scale

/-!
# Volume comparison for the difference body

The maximal determinant M controls the area of D by inclusion into a
rotated polar. Apply the Blaschke–Santaló inequality to D and compare
M with the area of the ellipse enclosing the two symmetrizations.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise
open CurvatureImageIterations LpStability

namespace Plane

theorem steiner_volumes {K D : ConvexBody (E 2)} {J M : ℝ}
    (hD : HasOriginInInterior D) (hs : IsOriginSymmetric D)
    (hJ : 1 ≤ J) (hM : 0 < M) (hvol : vol D ≤ M^2 * vol (polarBody D hD))
    (hbm : Real.pi * M ≤ J^2 * vol K) (hKD : vol K ≤ vol D) :
    vol D ≤ J^2 * vol K ∧ Planar.ProductBound D (J^4)⁻¹ := by
  have hc : IsSantaloPoint D 0 := (santalo_iff le_rfl).mpr (symmetric_center hD hs _)
  have hbs : vol D * vol (polarBody D hD) ≤ Real.pi^2 := by
    simpa only [neg_zero,translate_zero,Planar.disk_area] using
      (blaschke_santalo_equality le_rfl hc).1
  have h0 := vol_nonneg D
  have hu : vol D ^ 2 ≤ M^2 * (vol D * vol (polarBody D hD)) := by
    rw [sq (vol D),mul_left_comm (M^2)]
    exact mul_le_mul_of_nonneg_left hvol h0
  constructor
  · refine le_trans ?_ hbm
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow,mul_comm (Real.pi^2)]
    exact hu.trans (mul_le_mul_of_nonneg_left hbs (sq_nonneg _))
  · have hh : Real.pi * M ≤ J^2 * vol D :=
      hbm.trans (mul_le_mul_of_nonneg_left hKD (sq_nonneg _))
    have ht := pow_le_pow_left₀ (mul_pos Real.pi_pos hM).le hh 2
    rw [mul_pow,mul_pow,← pow_mul] at ht
    have hg : Real.pi^2 / J^4 ≤ vol D * vol (polarBody D hD) := by
      have hj := zero_lt_one.trans_le hJ
      rw [div_le_iff₀ (pow_pos hj 4)]
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hM)
      refine ht.trans ?_
      calc
        _ ≤ J^4 * (M^2 * (vol D * vol (polarBody D hD))) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by ring
    have hp := (Planar.santalo_bound_iff hc (J^4-1)).mpr
    simp only [show 1+(J^4-1) = J^4 by ring,neg_zero,translate_zero] at hp
    exact hp hg

end Plane
