import CurvatureImageIterations.ConvexGeometry.IsotropicEntropyAndOp
import LpStability.PlanarAttainment

/-!
# The curvature image and Lutwak's inequality

The choice p = −n, φ = 1 in the curvature image operator gives (2.2).
A translation of the image preserves its curvature function, mixed
volumes and volume. For symmetric bodies the image is symmetric too.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory
open LpStability CurvatureImageIterations

namespace Plane

variable {n : ℕ} {K L : ConvexBody (E n)}

/-- The right hand side of (2.2) in Santaló position. -/
def imageDensity (hn : 2 ≤ n) (K : ConvexBody (E n)) (h0 : HasOriginInInterior K) :
    PosContSphere n :=
  curvatureImageFn (by omega) (-(n : ℝ)) (PosContSphere.one n) K h0

theorem eq_2_2 (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (u : Sphere n) :
    imageDensity hn K h0 u =
      (vol K / vol (polarBody K h0)) / (supportOnSphere K u) ^ (n + 1) := by
  have hp := supportOnSphere_pos_of_hasOriginInInterior h0 u
  rw [vol_polarBody (by omega)]
  simp only [imageDensity,curvatureImageFn,lpSupportIntegral,PosContSphere.one,div_one]
  rw [show -(n:ℝ) - 1 = -((n+1:ℕ):ℝ) by push_cast; ring,Real.rpow_neg hp.le,
    Real.rpow_natCast,← div_eq_mul_inv]

theorem mixed_image (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0)) :
    ConvexBody.mixedQuermassintegral 0 L K = vol K :=
  (mixedVolumeContext hn).V₁_curvatureImage_self (by omega) h0 hf

/-- Equation (2.3) follows from the affine isoperimetric inequality
applied to the curvature image. -/
theorem eq_2_3 (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0)) :
    vol K * vol (polarBody K h0) ≤ (vol (unitBall n))^2 * (vol L / vol K)^(n-1) := by
  have ha := affine_isoperimetric_ineq hn _ (blaschke_santalo hn) hL hf
  unfold imageDensity at ha
  rw [affineSurfaceArea_image_pow (by omega) h0 hL] at ha
  have hv := vol_pos_of_hasOriginInInterior h0
  have hc : 0 < (n : ℝ)^(n+1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hv (n-1))]
  apply le_of_mul_le_mul_left _ hc
  rw [show vol K ^ n = vol K ^ (n-1) * vol K by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at ha
  convert ha using 1 <;> ring

/-- The weak solution of the curvature prescription in Santaló position. -/
theorem image_exists (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) :
    ∃ L : ConvexBody (E n), HasOriginInInterior L ∧
      (IsOriginSymmetric K → IsOriginSymmetric L) ∧
      (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0) ∧
      vol L ≤ vol K := by
  let op := curvatureImageOp_isotropic hn (p := -(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨op.op K,op.op_hasOriginInInterior h0 hc,fun hs ↦ op.op_symmetric
    (fun _ ↦ rfl) hs h0,op.op_hasCurvatureFn h0 hc,vol_curvatureImage_le hn _ op h0 hc⟩

theorem image_unique (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    {A B : ConvexBody (E n)} (hA : HasOriginInInterior A) (hB : HasOriginInInterior B)
    (hf : (mixedVolumeContext hn).HasCurvatureFn A (imageDensity hn K h0))
    (hg : (mixedVolumeContext hn).HasCurvatureFn B (imageDensity hn K h0)) :
    ∃ x, B = translate A x :=
  (mixedVolumeContext hn).minkowski_unique hA hB hf hg

theorem image_volume_eq_iff (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K)
    (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0)) :
    vol L = vol K ↔ ∃ x, L = translate K x := by
  let op := curvatureImageOp_isotropic hn (p := -(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  obtain ⟨x,hx⟩ := image_unique hn h0 (op.op_hasOriginInInterior h0 hc) hL
    (op.op_hasCurvatureFn h0 hc) hf
  constructor
  · intro he
    rw [hx,vol_translate] at he
    have hh := (vol_curvatureImage_eq_iff hn _ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      op h0 hc).mp he
    exact ⟨x,by rwa [← hh]⟩
  · rintro ⟨y,rfl⟩
    exact vol_translate _ _

end Plane
