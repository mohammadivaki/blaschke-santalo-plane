import Plane.ImageLine
import Plane.ImageWeak
import Plane.ImagePatch

/-!
# Smoothness of the planar curvature image

In a gnomonic chart the density h_K⁻³ cancels the spherical Jacobian.
The resulting one-dimensional Monge–Ampère equation has a smooth,
bounded, positive right hand side. Its integral controls the derivative
on every interval, allowing the interior regularity theorem to apply.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
open Set Metric Filter MeasureTheory InnerProductSpace TauCeti
open LpStability CurvatureImageIterations

namespace Plane

variable {K L : ConvexBody (E 2)}

theorem image_chart (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext le_rfl).HasCurvatureFn L (imageDensity le_rfl K h0))
    (Q : E 2 ≃ₗᵢ[ℝ] E 2) :
    let u := gnomonicSupportFn (m := 1) L Q
    ContDiff ℝ ∞ u ∧
    (∀ y : E 1, ∀ v : E 1, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
    (fderiv ℝ (∇ u) 0).det =
      (vol K / vol (polarBody K h0)) / (gnomonicSupportFn (m := 1) K Q 0)^3 := by
  intro u
  let c := vol K / vol (polarBody K h0)
  let v := gnomonicSupportFn (m := 1) K Q
  let g : E 1 → ℝ := fun y ↦ c / v y ^ 3
  have hc : 0 < c := div_pos (vol_pos_of_hasOriginInInterior h0)
    (vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0))
  have hv : ∀ y, 0 < v y := gnomonicSupportFn_pos_of_hasOriginInInterior h0 Q
  have hv' : ContDiff ℝ ∞ v := by
    have heq : v = fun y : E 1 ↦ K.innerSupportFun (Q (gnomonicLift y)) :=
      funext fun _ ↦ supportFn_eq_innerSupportFun K _
    rw [heq]
    apply contDiffOn_univ.mp
    refine hK.contDiffOn.comp (Q.contDiff.comp (contDiff_gnomonicLift 1)).contDiffOn ?_
    intro y _
    exact (map_ne_zero_iff Q Q.injective).mpr (gnomonicLift_ne_zero y)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.div (hv'.pow 3) fun y ↦ (pow_pos (hv y) 3).ne'
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hpos : ∀ y ∈ (Set.univ : Set (E 1)), 0 < g y :=
    fun y _ ↦ div_pos hc (pow_pos (hv y) 3)
  obtain ⟨a,_,ha,hb⟩ := exists_bounds_supportOnSphere h0
  have hbound (y : E 1) : g y ≤ c / a^3 := by
    have hle : a ≤ v y := by
      unfold v
      rw [gnomonicSupportFn_eq_mul_supportOnSphere]
      exact (hb _).1.trans (le_mul_of_one_le_left
        (supportOnSphere_pos_of_hasOriginInInterior h0 _).le (Real.one_le_sqrt.mpr (by nlinarith)))
    exact div_le_div_of_nonneg_left hc.le (pow_pos ha 3) (pow_le_pow_left₀ ha.le hle 3)
  have hu : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn le_rfl hL hf Q
  have hcv : ConvexOn ℝ univ u := convexOn_gnomonicSupportFn L Q
  have hma : mongeAmpereMeasure (volume : Measure (E 1)) (fun y ↦ (u y : EReal)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
    unfold u
    rw [mongeAmpereMeasure_gnomonicSupportFn_eq le_rfl hL hf Q]
    refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g,v,c]
    congr 1
    have ht : 0 ≤ (1 : ℝ) + ‖y‖^2 := by positivity
    rw [eq_2_2,gnomonicSupportFn_eq_mul_supportOnSphere,mul_pow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast ht,Real.rpow_neg ht]
    norm_num
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hLip := derivative_bound hcv hu (div_pos hc (pow_pos ha 3)) hbound hma
  have hloc : ∀ x ∈ (Set.univ : Set (E 1)), ∃ r > 0, Metric.closedBall x r ⊆ Set.univ ∧
      ∃ M : ℝ≥0, LipschitzOnWith M g (Metric.closedBall x r) := by
    intro x _
    obtain ⟨M,hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      (hg1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨1,one_pos,subset_univ _,(max 0 M).toNNReal,
      (convex_closedBall x 1).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ ↦ hg1.differentiable one_ne_zero y) fun y hy ↦ ?_⟩
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM y hy).trans (le_max_right _ _)
  obtain ⟨α,hα,hα',hu₂,hhol,hpd,hdet⟩ :=
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere le_rfl isOpen_univ
      (div_pos hc (pow_pos ha 3)) hcv hu hLip hpos hloc hma
  have hsm := contDiffOn_infty_of_mongeAmpere_rpow le_rfl hα hα' isOpen_univ hu₂ hhol
    (fun y _ ↦ gnomonicSupportFn_pos_of_hasOriginInInterior hL Q y) hpd hg
      (r := 0) (by simpa only [Real.rpow_zero,mul_one] using hdet)
  exact ⟨contDiffOn_univ.mp hsm,fun y ↦ hpd y (mem_univ y),hdet 0 (mem_univ 0)⟩

/-- Remark 2 for the smooth planar input in Section 3. -/
theorem remark_2 (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext le_rfl).HasCurvatureFn L (imageDensity le_rfl K h0)) :
    L.IsSmoothStrictlyConvex ∧
    ∀ x : Sphere 2, L.gaussCurvature x = ((vol K / vol (polarBody K h0)) /
      supportOnSphere K x ^ 3)⁻¹ :=
  image_of_charts (m := 1) (K := K) (c := vol K / vol (polarBody K h0)) (image_chart hK h0 hL hf)

end Plane
