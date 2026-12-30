import LpStability.PlanarAttainment
import LpStability.ProductEstimates
import PaperLib.Geometry.Convex.Centroid
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The volume product at the centroid

The first moment of a polar body is the spherical moment of the inverse
cube of the support function divided by three. Hence if the centroid of
K is the origin, the Santaló point of K° is the origin.
-/

noncomputable section

open CurvatureImageIterations LpStability MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology

namespace Plane

variable {K : ConvexBody (E 2)}

private theorem polar_ray_moment (h0 : HasOriginInInterior K) (u : Sphere 2) :
    (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (E 2) - 1) •
      (polarBody K h0 : Set (E 2)).indicator (fun z ↦ z) (r • u.val)) =
    (1/3 : ℝ) • ((supportOnSphere K u ^ 3)⁻¹ • u.val) := by
  let a := (supportOnSphere K u)⁻¹
  have hp := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have ha : 0 < a := inv_pos.mpr hp
  have he (r : ℝ) (hr : 0 < r) : r • u.val ∈ (polarBody K h0 : Set (E 2)) ↔ r ≤ a := by
    rw [SetLike.mem_coe,mem_polarBody_iff_supportFn_le_one,supportFn_smul_vec K hr.le]
    change r * supportOnSphere K u ≤ 1 ↔ r ≤ (supportOnSphere K u)⁻¹
    rw [← one_div,le_div_iff₀ hp]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator (fun r ↦ r^2 • u.val) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      by_cases h : r ≤ a
      · simp only [indicator_of_mem ((he r hr).mpr h),indicator_of_mem (show r ∈ Iic a from h),
          show Module.finrank ℝ (E 2) - 1 = 1 by simp, pow_one, smul_smul, sq]
      · simp only [indicator_of_notMem (mt (he r hr).mp h),
          indicator_of_notMem (show r ∉ Iic a from h),smul_zero]
    _ = (∫ r in (0:ℝ)..a, r^2) • u.val := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_smul_const,
        intervalIntegral.integral_of_le ha.le]
    _ = _ := by
      rw [integral_pow,smul_smul]
      congr 1
      norm_num [a, inv_pow]
      ring

theorem polar_moment (h0 : HasOriginInInterior K) :
    (∫ z in (polarBody K h0 : Set (E 2)), z) = (1/3 : ℝ) •
      ∫ u : Sphere 2, (supportOnSphere K u ^ 3)⁻¹ • u.val ∂sphereMeasure 2 := by
  have hm := (polarBody K h0).isCompact.measurableSet
  have hi : IntegrableOn (fun z : E 2 ↦ z) (polarBody K h0 : Set (E 2)) volume :=
    continuous_id.continuousOn.integrableOn_compact (polarBody K h0).isCompact
  rw [← integral_indicator hm,TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    (integrable_indicator_iff hm |>.mpr hi),← integral_smul]
  exact integral_congr_ae (Eventually.of_forall (polar_ray_moment h0))

private theorem bipolar (h0 : HasOriginInInterior K) :
    polarBody (K.polarBody h0) (K.zero_mem_interior_polarBody h0) = K := by
  exact (polarBody_eq_paperLib (K.polarBody h0) (K.zero_mem_interior_polarBody h0)).trans
    (K.polarBody_polarBody h0)

theorem santalo_of_centroid (h0 : HasOriginInInterior K)
    (hc : Convex.centroid (K : Set (E 2)) = 0) :
    IsCenter (-((2:ℕ):ℝ)) (K.polarBody h0) 0 := by
  rw [Convex.centroid_def,smul_eq_zero] at hc
  have hz := hc.resolve_left (inv_ne_zero (vol_pos_of_hasOriginInInterior h0).ne')
  have hp := K.zero_mem_interior_polarBody h0
  have hi := polar_moment (K := K.polarBody h0) hp
  rw [bipolar h0,hz,eq_comm,smul_eq_zero] at hi
  refine ⟨hp,?_⟩
  rw [neg_zero,translate_zero,SatisfiesCentroidCond]
  simp only [PosContSphere.one_apply,one_mul,
    show (1:ℝ) - -((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact hi.resolve_left (by norm_num)

theorem centroid_product (h0 : HasOriginInInterior K)
    (hc : Convex.centroid (K : Set (E 2)) = 0) :
    vol K * vol (polarBody K h0) ≤ Real.pi^2 := by
  have h := santalo_product le_rfl (santalo_of_centroid h0 hc)
  rw [bipolar h0,Planar.disk_area] at h
  rw [polarBody_eq_paperLib,mul_comm]
  exact h

end Plane
