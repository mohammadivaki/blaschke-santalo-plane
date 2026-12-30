import LpStability.Curvature
import LpStability.UrysohnMixed
import PaperLib.Geometry.Convex.MixedVolume.Bonnesen

/-!
# Groemer's estimate in the plane

For symmetric bodies the ratio of the two support functions lies between
the relative radii. Apply the relative Bonnesen inequality at this ratio.
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open ConvexBody (relativeInradius relativeOutradius mixedQuermassintegral)

theorem mixed_area (K L : ConvexBody (E 2)) :
    vol (K+L) = vol K + 2 * mixedQuermassintegral 0 K L + vol L := by
  simp only [vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2)]
  exact Urysohn.second_add le_rfl _ _

theorem bonnesen (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    {t : ℝ} (hl : relativeInradius K L ≤ t) (hu : t ≤ relativeOutradius K L) :
    vol K + t^2 * vol L ≤ 2 * mixedQuermassintegral 0 K L * t := by
  have ht := (ConvexBody.relativeInradius_pos ⟨0,hK⟩ ⟨0,hL⟩).trans_le hl
  have h := ConvexBody.relative_bonnesen_add_fin_two K L ⟨0,hK⟩ ⟨0,hL⟩ hl hu
  change (1+1/t) * vol K + (1+t) * vol L ≤ vol (K+L) at h
  rw [mixed_area] at h
  field_simp at h
  linarith

theorem support_ratio_radii (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L) (u : Sphere 2) :
    relativeInradius L K ≤ supportOnSphere L u / supportOnSphere K u ∧
    supportOnSphere L u / supportOnSphere K u ≤ relativeOutradius L K := by
  have hk : (interior (K : Set (E 2))).Nonempty := ⟨0,hK⟩
  have hj : (interior (L : Set (E 2))).Nonempty := ⟨0,hL⟩
  obtain ⟨_,_,hi,ho⟩ := ConvexBody.inDilationPosition_of_isOriginSymmetric hj hk ht hs
  have hp := supportOnSphere_pos_of_hasOriginInInterior hK u
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  rw [← supportOnSphere_smul_body K (ConvexBody.relativeInradius_pos hj hk).le,
    ← supportOnSphere_smul_body K (ConvexBody.relativeOutradius_pos hj hk).le]
  exact ⟨le_iff_supportOnSphere_le.mp hi u,le_iff_supportOnSphere_le.mp ho u⟩

private theorem algebra {a b m t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : b + t^2 * a ≤ 2 * m * t) :
    (1 - t * Real.sqrt a / Real.sqrt b)^2 ≤ 4 * (m^2 / (a*b) - 1) := by
  have hs := pow_le_pow_left₀ (show 0 ≤ b + t^2 * a by positivity) h 2
  have hh : (t^2 * a - b)^2 ≤ 4*t^2*(m^2-a*b) := by linarith only [hs]
  have hu : (Real.sqrt b - t*Real.sqrt a)^2 * (t*Real.sqrt a)^2 ≤
      (Real.sqrt b - t*Real.sqrt a)^2 * (Real.sqrt b + t*Real.sqrt a)^2 := by
    gcongr
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  nth_rw 2 [← mul_pow] at hu
  rw [show (Real.sqrt b-t*Real.sqrt a)*(Real.sqrt b+t*Real.sqrt a) =
      -(t^2*a-b) by
        have hsq := congrArg (fun x : ℝ ↦ t^2*x) (Real.sq_sqrt ha.le)
        linarith only [Real.sq_sqrt hb.le,hsq],neg_sq] at hu
  have hv := hu.trans hh
  rw [mul_pow,Real.sq_sqrt ha.le] at hv
  rw [show 1-t*Real.sqrt a/Real.sqrt b = (Real.sqrt b-t*Real.sqrt a)/Real.sqrt b by
    rw [sub_div,div_self (Real.sqrt_pos.mpr hb).ne'],div_pow,Real.sq_sqrt hb.le]
  field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [hv]

/-- Theorem 1, (2.1), pointwise in u. One can take d = 2 max h_K. -/
theorem groemer (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L)
    {d : ℝ} (hd : ∀ u, 2 * supportOnSphere K u ≤ d) (u : Sphere 2) :
    vol K / (4*d^2) *
        (supportOnSphere K u / Real.sqrt (vol K) - supportOnSphere L u / Real.sqrt (vol L))^2 ≤
      mixedQuermassintegral 0 L K ^ 2 / (vol K * vol L) - 1 := by
  have ha := vol_pos_of_hasOriginInInterior hK
  have hb := vol_pos_of_hasOriginInInterior hL
  have hx := supportOnSphere_pos_of_hasOriginInInterior hK u
  have hy := supportOnSphere_pos_of_hasOriginInInterior hL u
  have hdp : 0 < d := by linarith [hd u]
  obtain ⟨hl,hu⟩ := support_ratio_radii hK hL hs ht u
  have hh := algebra ha hb (div_pos hy hx) (bonnesen hL hK hl hu)
  have he : supportOnSphere K u / Real.sqrt (vol K) - supportOnSphere L u / Real.sqrt (vol L) =
      supportOnSphere K u / Real.sqrt (vol K) *
        (1 - supportOnSphere L u / supportOnSphere K u * Real.sqrt (vol K) / Real.sqrt (vol L)) := by
    field_simp
  rw [he,mul_pow,div_pow,Real.sq_sqrt ha.le]
  have hc : vol K / (4*d^2) * (supportOnSphere K u ^ 2 / vol K) ≤ 1 / 4 := by
    field_simp
    nlinarith [hd u]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  linarith only [hh]

/-- Theorem 1 in the maximum form (2.1). -/
theorem theorem_one (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hs : IsOriginSymmetric K) (ht : IsOriginSymmetric L) :
    let d := 2 * ⨆ u, supportOnSphere K u
    vol K / (4*d^2) *
      (⨆ u, |supportOnSphere K u / Real.sqrt (vol K) -
        supportOnSphere L u / Real.sqrt (vol L)|^2) ≤
      mixedQuermassintegral 0 K L ^ 2 / (vol K * vol L) - 1 := by
  intro d
  have hn := sphere_nonempty (show 2 ≤ 2 from le_rfl)
  let f (u : Sphere 2) := |supportOnSphere K u / Real.sqrt (vol K) -
        supportOnSphere L u / Real.sqrt (vol L)|^2
  have hf : Continuous f :=
    (((continuous_supportOnSphere K).div_const _).sub
      ((continuous_supportOnSphere L).div_const _)).abs.pow _
  obtain ⟨u,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  have he : (⨆ v, f v) = f u := le_antisymm
    (ciSup_le fun v ↦ hu.2 (mem_univ v)) (le_ciSup (isCompact_range hf).bddAbove u)
  have hd (v : Sphere 2) : 2 * supportOnSphere K v ≤ d :=
    mul_le_mul_of_nonneg_left (le_ciSup (isCompact_range (continuous_supportOnSphere K)).bddAbove v) (by norm_num)
  have hm : mixedQuermassintegral 0 K L = mixedQuermassintegral 0 L K := by
    have ha := mixed_area L K
    rw [add_comm L K,mixed_area] at ha
    linarith
  rw [hm,he]
  simpa only [f,sq_abs] using groemer hK hL hs ht hd u

end Plane
