import Plane.ImageWeak
import LpStability.FirstVariation
import LpStability.AffineCenter
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

/-!
# Affine covariance of the curvature image

Differentiate the transformation law for polar volume along a Minkowski
sum. The resulting identity for the density in (2.2), together with
Minkowski uniqueness, proves covariance up to translation.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory
open LpStability CurvatureImageIterations

namespace Plane

variable {n : ℕ} {K L : ConvexBody (E n)}

private theorem image_sum (T : E n ≃ₗ[ℝ] E n) (A B : ConvexBody (E n)) (t : ℝ) :
    linearImage T.toLinearMap (A + t • B) =
      linearImage T.toLinearMap A + t • linearImage T.toLinearMap B := by
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    exact ⟨T a,⟨a,ha,rfl⟩,t • T b,⟨T b,⟨b,hb,rfl⟩,rfl⟩,
      (show T (a+t • b) = T a + t • T b by rw [map_add,map_smul]).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    exact ⟨a+t • b,⟨a,ha,t • b,⟨b,hb,rfl⟩,rfl⟩,
      show T (a+t • b) = T a + t • T b by rw [map_add,map_smul]⟩

private theorem mixed_covariant (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n)
    (A B : ConvexBody (E n)) :
    (mixedVolumeContext hn).V₁ (linearImage T.toLinearMap A) (linearImage T.toLinearMap B) =
      |LinearMap.det T.toLinearMap| * (mixedVolumeContext hn).V₁ A B := by
  have hd (X Y : ConvexBody (E n)) :
      HasDerivWithinAt (fun t : ℝ ↦ vol (X + max t 0 • Y))
        ((n:ℝ) * (mixedVolumeContext hn).V₁ X Y) (Ici 0) 0 := by
    change HasDerivWithinAt _ ((n:ℝ) * ConvexBody.mixedQuermassintegral 0 X Y) _ _
    rw [ConvexBody.mixedQuermassintegral_def]
    refine (ConvexBody.hasDerivWithinAt_volume_real_add_smul (by omega) X Y).congr_deriv ?_
    congr 2
    funext i
    by_cases h : i.val < n-1
    · simp [h,show i.val + 0 + 1 < n by omega]
    · simp [h,show i.val + 0 + 1 = n by omega]
  have h₁ := hd (linearImage T.toLinearMap A) (linearImage T.toLinearMap B)
  have h₂ := (hd A B).const_mul |LinearMap.det T.toLinearMap|
  have he (t : ℝ) : vol (linearImage T.toLinearMap A + max t 0 • linearImage T.toLinearMap B) =
      |LinearMap.det T.toLinearMap| * vol (A + max t 0 • B) := by
    rw [← image_sum,vol_linearImage]
  have h := (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((h₂.congr (fun t _ ↦ he t) (he 0)).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [mul_left_comm |LinearMap.det T.toLinearMap|] at h
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) h

open FirstVariation

private theorem first_moment_covariant (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hL : HasOriginInInterior L) (T : E n ≃ₗ[ℝ] E n) :
    avg (fun u ↦ supportOnSphere (linearImage T.toLinearMap K) u ^ (-(n:ℝ) - 1) *
      supportOnSphere (linearImage T.toLinearMap L) u) =
    |LinearMap.det T.symm.toLinearMap| *
      avg (fun u ↦ supportOnSphere K u ^ (-(n:ℝ) - 1) * supportOnSphere L u) := by
  have hd (A B : ConvexBody (E n)) (hA : HasOriginInInterior A) :
      HasDerivWithinAt (fun t : ℝ ↦ powerMean (-(n:ℝ)) (A+t • B))
        (-(n:ℝ) * avg (fun u ↦ supportOnSphere A u ^ (-(n:ℝ)-1) * supportOnSphere B u))
        (Ici 0) 0 := by
    have hh := moment_deriv hA (continuous_supportOnSphere B) (-(n:ℝ))
    have he (t : ℝ) (ht : 0 ≤ t) :
        powerMean (-(n:ℝ)) (A+t • B) =
          moment (-(n:ℝ)) (perturb A (supportOnSphere B) t) := by
      refine congrArg avg (funext fun u ↦ ?_)
      have hv : supportOnSphere (A+t • B) u = supportOnSphere A u + supportOnSphere (t • B) u :=
        ConvexBody.innerSupportFun_add A _ u.val
      rw [hv,supportOnSphere_smul_body B ht,perturb]
    exact hh.hasDerivWithinAt.congr (fun t ht ↦ he t ht) (he 0 le_rfl)
  have h₁ := hd (linearImage T.toLinearMap K) (linearImage T.toLinearMap L)
    (hasOriginInInterior_linearImage h0)
  have h₂ := (hd K L h0).const_mul |LinearMap.det T.symm.toLinearMap|
  have he (t : ℝ) (ht : 0 ≤ t) :
      powerMean (-(n:ℝ)) (linearImage T.toLinearMap K + t • linearImage T.toLinearMap L) =
      |LinearMap.det T.symm.toLinearMap| * powerMean (-(n:ℝ)) (K+t • L) := by
    rw [← image_sum]
    apply Affine.mean_image T hn
    obtain ⟨a,_,ha,hb⟩ := exists_bounds_supportOnSphere h0
    refine hasOriginInInterior_of_pos_lower_bound ha fun u ↦ ?_
    have hv : supportOnSphere (K+t • L) u = supportOnSphere K u + supportOnSphere (t • L) u :=
      ConvexBody.innerSupportFun_add K _ u.val
    rw [hv,supportOnSphere_smul_body L ht]
    exact le_add_of_le_of_nonneg (hb u).1 (mul_nonneg ht (supportOnSphere_pos_of_hasOriginInInterior hL u).le)
  have h := (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((h₂.congr (fun t ht ↦ he t ht) (he 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [mul_left_comm |LinearMap.det T.symm.toLinearMap|] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (n:ℝ) ≠ 0)) h

private theorem image_integral (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (B : ConvexBody (E n)) :
    (1 / (n:ℝ)) * (∫ u, supportOnSphere B u * imageDensity hn K h0 u ∂sphereMeasure n) =
    vol K * avg (fun u ↦ supportOnSphere K u ^ (-(n:ℝ)-1) * supportOnSphere B u) /
      powerMean (-(n:ℝ)) K := by
  let c := vol K / ((1 / (n:ℝ)) * lpSupportIntegral (-(n:ℝ)) (PosContSphere.one n) K)
  have he : (fun u : Sphere n ↦ supportOnSphere B u * imageDensity hn K h0 u) =
      fun u ↦ c * (supportOnSphere K u ^ (-(n:ℝ)-1) * supportOnSphere B u) := by
    ext u
    simp only [c,imageDensity,curvatureImageFn,PosContSphere.one_apply,div_one]
    ring
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := vol_unitBall_pos n
  have hi := lpSupportIntegral_pos (by omega : 0 < n) (-(n:ℝ)) (PosContSphere.one n) h0
  simp only [lpSupportIntegral,PosContSphere.one_apply,div_one] at hi
  rw [he,integral_const_mul,avg,powerMean,avg,sphereMeasure_real_univ (by omega)]
  simp only [c,lpSupportIntegral,PosContSphere.one_apply,div_one]
  field_simp

theorem image_covariance (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (T : E n ≃ₗ[ℝ] E n)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0)) :
    (mixedVolumeContext hn).HasCurvatureFn (linearImage T.toLinearMap L)
      (imageDensity hn (linearImage T.toLinearMap K) (hasOriginInInterior_linearImage h0)) := by
  intro B hB
  let A := linearImage T.symm.toLinearMap B
  have hA : HasOriginInInterior A := hasOriginInInterior_linearImage hB
  have he : B = linearImage T.toLinearMap A := by
    unfold A
    rw [← linearImage_comp,T.comp_symm,linearImage_id]
  rw [he,mixed_covariant hn,hf A hA,image_integral,image_integral,vol_linearImage,
    Affine.mean_image T hn h0,first_moment_covariant hn h0 hA T]
  have hs := abs_pos.mpr (Affine.det_ne_zero T.symm)
  rw [mul_left_comm (|LinearMap.det T.toLinearMap| * vol K) |LinearMap.det T.symm.toLinearMap|,
    mul_div_mul_left _ _ hs.ne']
  ring

theorem image_covariance_up_to_translation (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hL : HasOriginInInterior L) (T : E n ≃ₗ[ℝ] E n) {M : ConvexBody (E n)}
    (hM : HasOriginInInterior M)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0))
    (hg : (mixedVolumeContext hn).HasCurvatureFn M
      (imageDensity hn (linearImage T.toLinearMap K) (hasOriginInInterior_linearImage h0))) :
    ∃ x, M = translate (linearImage T.toLinearMap L) x :=
  image_unique hn (hasOriginInInterior_linearImage h0) (hasOriginInInterior_linearImage hL) hM
    (image_covariance hn h0 T hf) hg

end Plane
