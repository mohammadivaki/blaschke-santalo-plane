import Plane.Image
import Plane.John
import Plane.Deviation
import Plane.Rescale
import Plane.Distance

/-!
# The symmetric case of the main theorem for smooth bodies
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open Real

/-- The comparison (3.7) between the body and its curvature image. -/
theorem eq37 {ε : ℝ} (he : 0 ≤ ε) (he' : √ε ≤ 1 / 512)
    (h0 : HasOriginInInterior K) (hl : HasOriginInInterior L)
    (hr : 1 / (1+ε) ≤ vol L / vol K ∧ vol L / vol K ≤ 1)
    (hd : ∀ u, (√(vol L) / √(vol K) - supportOnSphere L u / supportOnSphere K u)^2 ≤ 64*ε) :
    BanachMazur K L ≤ comparisonFactor ε := by
  have ha := vol_pos_of_hasOriginInInterior h0
  have hb := vol_pos_of_hasOriginInInterior hl
  have hlo := sqrt_le_sqrt hr.1
  have hhi := sqrt_le_sqrt hr.2
  rw [sqrt_div zero_le_one,sqrt_one,sqrt_div hb.le] at hlo
  rw [sqrt_div hb.le,sqrt_one] at hhi
  have hh (u : Sphere 2) :
      lower ε * supportOnSphere K u ≤ supportOnSphere L u ∧
      supportOnSphere L u ≤ (1+8*√ε) * supportOnSphere K u := by
    have hu := sqrt_le_sqrt (hd u)
    rw [sqrt_sq_eq_abs,sqrt_mul (by norm_num : (0:ℝ) ≤ 64),show √64 = 8 by norm_num] at hu
    have hx := supportOnSphere_pos_of_hasOriginInInterior h0 u
    rw [← le_div_iff₀ hx,← div_le_iff₀ hx]
    unfold lower
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hp := (small_error he he').2
  have hq : lower ε ≤ 1+8*√ε := by
    unfold lower
    linarith [sqrt_nonneg ε]
  have hi : lower ε • K ≤ L := le_iff_supportOnSphere_le.mpr (fun u ↦ by
    rw [supportOnSphere_smul_body _ hp.le]; exact (hh u).1)
  have ho : L ≤ (1+8*√ε) • K := le_iff_supportOnSphere_le.mpr (fun u ↦ by
    rw [supportOnSphere_smul_body _ (hp.le.trans hq)]; exact (hh u).2)
  obtain ⟨T,ht,ht'⟩ := support_factor hp hq hi ho
  apply IsFactor.bound
  refine ⟨(one_le_div hp).mpr hq,T,0,0,?_⟩
  rw [neg_zero,translate_zero,translate_zero]
  exact ⟨ht,ht'⟩

theorem in_john_position {ε : ℝ} (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) (he : 0 ≤ ε)
    (he' : √ε ≤ 1 / 512) (hp : Planar.ProductBound K (1+ε)⁻¹)
    (hj : ∀ u, 1 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ √2) :
    BanachMazur K (unitBall 2) ≤ 1 + 1024 * √ε := by
  obtain ⟨L,hL,hl,ht,hf,hm,hv,hp'⟩ := exists_image hK h0 hs
  have hh : π^2 / (1+ε) ≤ vol K * vol (polarBody K h0) := by
    have hu := hp.test h0
    rw [Planar.polar_average h0,Planar.disk_area,div_mul_div_comm,← sq,
      le_div_iff₀ (sq_pos_of_pos pi_pos),mul_comm,← div_eq_mul_inv] at hu
    exact hu
  obtain ⟨hr,hd⟩ := eq32 he h0 hh hp' hv hm
  have h34 := eq33_34 he h0 hl hs ht hj hv hd
  have h35 := eq35 he h0 hL hl hj hf (fun u ↦ (h34 u).2.2.1)
  have hc : π / vol L ≤ 1+ε := by
    have ha := vol_pos_of_hasOriginInInterior h0
    have h := hr.1
    rw [div_le_div_iff₀ (by positivity) ha] at h
    rw [div_le_iff₀ (vol_pos_of_hasOriginInInterior hl)]
    linarith [(john_areas h0 hj).1]
  have hi := eq36 he he' hL hl ht hc h35
  have ho := eq37 he he' h0 hl hr (fun u ↦ (h34 u).2.2.2)
  have hnn := zero_le_one.trans (one_le_banachMazur_unitBall hl)
  have hnn' := zero_le_one.trans (banachMazur_attained (K := K) (L := L) ⟨0,h0⟩ ⟨0,hl⟩).1
  refine (bm_mul h0 hl hs ht).trans ?_
  rw [mul_comm]
  exact (mul_le_mul hi ho hnn' (hnn.trans hi)).trans (factors_bound he he')

theorem smooth_symmetric {ε : ℝ} (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) (he : 0 < ε)
    (he' : √ε ≤ 1 / 512) (hp : Planar.ProductBound K (1+ε)⁻¹) :
    BanachMazur K (unitBall 2) ≤ 1 + 1024 * √ε := by
  obtain ⟨T,hj⟩ := john_position hs h0
  rw [← banachMazur_linearImage T]
  exact in_john_position (smooth_linearImage hK T) (hasOriginInInterior_linearImage h0)
    (Planar.symmetric_image hs T) he.le he' (hp.image T) hj

end Plane
