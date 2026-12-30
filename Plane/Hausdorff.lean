import Plane.Distance
import LpStability.PlanarAttainment

/-!
# The Hausdorff distance after normalization

For a body of area π, take a minimizing affine sandwich. Send its
comparison ellipse to a unit disk and rescale to restore the area.
For an origin-symmetric body the translation can be taken to be zero.
-/

noncomputable section

open LpStability CurvatureImageIterations Metric Set
open scoped RealInnerProductSpace Pointwise

namespace Plane

variable {K P : ConvexBody (E 2)} {c t r : ℝ}

open private image_translate image_dilation from LpStability.BanachMazur
open private scale_shift from Plane.Distance

private theorem affine_sandwich (hc : IsFactor K (unitBall 2) c) :
    ∃ (T : E 2 ≃ₗ[ℝ] E 2) (x y : E 2),
      (IsOriginSymmetric K → x = 0 ∧ y = 0) ∧
      linearImage T.toLinearMap (translate K (-x)) ≤ translate (unitBall 2) (-y) ∧
      translate (unitBall 2) (-y) ≤ c • linearImage T.toLinearMap (translate K (-x)) := by
  have hex : ∃ (A : E 2 ≃ₗ[ℝ] E 2) (x y : E 2),
      (IsOriginSymmetric K → x = 0 ∧ y = 0) ∧
      translate K (-x) ≤ linearImage A.toLinearMap (translate (unitBall 2) (-y)) ∧
      linearImage A.toLinearMap (translate (unitBall 2) (-y)) ≤ c • translate K (-x) := by
    by_cases hs : IsOriginSymmetric K
    · obtain ⟨A,hi,ho⟩ := centered_factor hs (isOriginSymmetric_unitBall 2) hc
      exact ⟨A,0,0,fun _ ↦ ⟨rfl,rfl⟩,by simpa only [neg_zero,translate_zero] using And.intro hi ho⟩
    · obtain ⟨_,A,x,y,hi,ho⟩ := hc
      exact ⟨A,x,y,fun h ↦ (hs h).elim,hi,ho⟩
  obtain ⟨A,x,y,hs,hi,ho⟩ := hex
  have hl : linearImage A.symm.toLinearMap (translate K (-x)) ≤
      linearImage A.symm.toLinearMap (linearImage A.toLinearMap (translate (unitBall 2) (-y))) :=
    Set.image_mono hi
  have hu : linearImage A.symm.toLinearMap
      (linearImage A.toLinearMap (translate (unitBall 2) (-y))) ≤
      linearImage A.symm.toLinearMap (c • translate K (-x)) := Set.image_mono ho
  rw [← linearImage_comp,A.symm_comp,linearImage_id] at hl hu
  rw [image_dilation] at hu
  exact ⟨A.symm,x,y,hs,hl,hu⟩

private theorem restore_area {y : E 2} (hc : 1 ≤ c)
    (hi : P ≤ translate (unitBall 2) (-y)) (ho : translate (unitBall 2) (-y) ≤ c • P) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ c ∧ vol (r • translate P y) = Real.pi := by
  have hc' := zero_lt_one.trans_le hc
  have hl := vol_mono hi
  have hu := vol_mono ho
  rw [vol_translate,Planar.disk_area] at hl hu
  rw [vol_smul_of_nonneg hc'.le] at hu
  have hv : 0 < vol P := pos_of_mul_pos_right (Real.pi_pos.trans_le hu) (sq_nonneg _)
  let r := Real.sqrt (Real.pi / vol P)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr ((one_le_div hv).mpr hl)
  refine ⟨r,hr,Real.sqrt_le_iff.mpr ⟨hc'.le,(div_le_iff₀ hv).mpr hu⟩,?_⟩
  rw [vol_smul_of_nonneg (zero_le_one.trans hr),vol_translate]
  exact ((congrArg (· * vol P) (Real.sq_sqrt (div_pos Real.pi_pos hv).le))).trans
    (div_mul_cancel₀ _ hv.ne')

private theorem support_sandwich {y : E 2} (hc : 1 ≤ c)
    (hi : P ≤ translate (unitBall 2) (-y)) (ho : translate (unitBall 2) (-y) ≤ c • P)
    (hr : 1 ≤ r) (hrc : r ≤ c) (u : Sphere 2) :
    |supportOnSphere (r • translate P y) u - 1| ≤ 2*(c-1) := by
  have hb (v : Sphere 2) : supportOnSphere P v ≤ 1 - ⟪y,v.val⟫ ∧
      1 - ⟪y,v.val⟫ ≤ c * supportOnSphere P v := by
    have hh := And.intro (le_iff_supportOnSphere_le.mp hi v) (le_iff_supportOnSphere_le.mp ho v)
    rw [supportOnSphere_smul_body _ (zero_le_one.trans hc)] at hh
    simpa only [supportOnSphere,supportFn_translate,supportFn_unitBall,norm_eq_of_mem_sphere v,
      inner_neg_left,sub_eq_add_neg] using hh
  let v : Sphere 2 := ⟨-u.val,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_neg,norm_eq_of_mem_sphere u])⟩
  have hn := (hb v).2.trans (mul_le_mul_of_nonneg_left (hb v).1 (zero_le_one.trans hc))
  rw [show v.val = -u.val from rfl,inner_neg_right] at hn
  obtain ⟨hla,hua⟩ := hb u
  have he : c * (1-(supportOnSphere P u + ⟪y,u.val⟫)) ≤ 2*(c-1) := by
    linarith only [hn,hua]
  have hL : supportOnSphere P u + ⟪y,u.val⟫ ≤ 1 := by linarith
  have hl := (mul_le_mul_of_nonneg_right hrc (sub_nonneg.mpr hL)).trans he
  have hu := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hr)
  rw [supportOnSphere_smul_body _ (zero_le_one.trans hr),supportOnSphere,
    supportFn_translate,abs_le]
  change _ ≤ r * (supportOnSphere P u + ⟪y,u.val⟫) - 1 ∧
    r * (supportOnSphere P u + ⟪y,u.val⟫) - 1 ≤ _
  constructor <;> linarith

/-- Hausdorff form of the Banach–Mazur estimate for a body of area π.
The linear part preserves area. No translation is needed for an
origin-symmetric body. -/
theorem hausdorff (hV : vol K = Real.pi) (ht : 0 ≤ t)
    (h : BanachMazur K (unitBall 2) ≤ 1 + t) :
    ∃ (A : E 2 ≃ₗ[ℝ] E 2) (x : E 2), |LinearMap.det A.toLinearMap| = 1 ∧
      (IsOriginSymmetric K → x = 0) ∧
      dist (translate (linearImage A.toLinearMap K) x) (unitBall 2) ≤ 2*t := by
  have hK := Negative.interior_nonempty (hV.trans Planar.disk_area.symm)
  have hc := banachMazur_attained (K := K) (L := unitBall 2) hK
    ⟨0,hasOriginInInterior_unitBall 2⟩
  obtain ⟨T,x,y,hs,hi,ho⟩ := affine_sandwich hc
  obtain ⟨r,hr,hrc,hv⟩ := restore_area hc.1 hi ho
  let S : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.smulOfUnit (Units.mk0 r (zero_lt_one.trans_le hr).ne')
  let A := T.trans S
  let z := r • (-T x + y)
  have he : r • translate (linearImage T.toLinearMap (translate K (-x))) y =
      translate (linearImage A.toLinearMap K) z := by
    rw [image_translate,translate_translate,scale_shift]
    have ha : linearImage A.toLinearMap K = r • linearImage T.toLinearMap K := by
      change linearImage (S.toLinearMap.comp T.toLinearMap) K = _
      rw [linearImage_comp]
      ext
      rfl
    rw [ha]
  refine ⟨A,z,?_,?_,?_⟩
  · rw [he,vol_translate,vol_linearImage,hV] at hv
    exact mul_right_cancel₀ Real.pi_pos.ne' (hv.trans (one_mul Real.pi).symm)
  · intro hs'
    obtain ⟨hx,hy⟩ := hs hs'
    simp [z,hx,hy]
  · rw [← he]
    refine dist_le_of_abs_supportOnSphere_sub_le (by positivity) fun u ↦ ?_
    rw [supportOnSphere_unitBall]
    exact (support_sandwich hc.1 hi ho hr hrc u).trans (by linarith)

end Plane
