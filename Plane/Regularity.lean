import Plane.Charts

/-!
# Remark 2 for the curvature image in dimension n ≥ 2

The Jacobian of the gnomonic chart cancels the normalizing factor
of the homogeneous support function in (2.2).
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
open Set Metric Filter MeasureTheory InnerProductSpace TauCeti
open LpStability CurvatureImageIterations

namespace Plane.ImageRegularity

variable {m : ℕ} {K L : ConvexBody (E (m+1))}

private theorem chart_rhs (hm : 1 ≤ m) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext (by omega : 2 ≤ m+1)).HasCurvatureFn L
      (imageDensity (by omega) K h0)) (Q : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) :
    let c := vol K / vol (polarBody K h0)
    let g : E m → ℝ := fun y ↦ c / gnomonicSupportFn K Q y ^ (m+2)
    (∀ y, 0 < g y) ∧ ContDiff ℝ ∞ g ∧
    mongeAmpereMeasure (volume : Measure (E m)) (fun y ↦ (gnomonicSupportFn L Q y : EReal)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  intro c g
  have hc : 0 < c := div_pos (vol_pos_of_hasOriginInInterior h0)
    (vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0))
  have hv := gnomonicSupportFn_pos_of_hasOriginInInterior h0 Q
  have hs : ContDiff ℝ ∞ (gnomonicSupportFn K Q) := by
    have heq : gnomonicSupportFn K Q = fun y : E m ↦ K.innerSupportFun (Q (gnomonicLift y)) :=
      funext fun _ ↦ supportFn_eq_innerSupportFun K _
    rw [heq]
    apply contDiffOn_univ.mp
    refine hK.contDiffOn.comp (Q.contDiff.comp (contDiff_gnomonicLift m)).contDiffOn ?_
    intro y _
    exact (map_ne_zero_iff Q Q.injective).mpr (gnomonicLift_ne_zero y)
  refine ⟨fun y ↦ div_pos hc (pow_pos (hv y) _),contDiff_const.div (hs.pow (m+2))
    (fun y ↦ (pow_pos (hv y) _).ne'),?_⟩
  rw [mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hf Q]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [g,c]
  congr 1
  have ht : 0 ≤ (1 : ℝ) + ‖y‖^2 := by positivity
  rw [eq_2_2,gnomonicSupportFn_eq_mul_supportOnSphere,mul_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast ht,Real.rpow_neg ht,
    show (1/2:ℝ) * ((m+2:ℕ):ℝ) = ((m:ℝ)+2)/2 by push_cast; ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem regular_chart (hm : 1 ≤ m) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext (by omega : 2 ≤ m+1)).HasCurvatureFn L
      (imageDensity (by omega) K h0)) (Q : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) :
    let u := gnomonicSupportFn L Q
    ContDiff ℝ ∞ u ∧
    (∀ y : E m, ∀ v : E m, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v,v⟫) ∧
    (fderiv ℝ (∇ u) 0).det =
      (vol K / vol (polarBody K h0)) / (gnomonicSupportFn K Q 0)^(m+2) := by
  intro u
  have data : ChartData L := by
    intro W
    obtain ⟨hp,hs,he⟩ := chart_rhs hm hK h0 hL hf W
    exact ⟨_,hp,hs.of_le (by simp),he⟩
  let g : E m → ℝ := fun y ↦
    (vol K / vol (polarBody K h0)) / (gnomonicSupportFn K Q y)^(m+2)
  obtain ⟨hp,hg,he⟩ := chart_rhs hm hK h0 hL hf Q
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hu : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hf Q
  have hcv : ConvexOn ℝ univ u := convexOn_gnomonicSupportFn L Q
  obtain ⟨A,hA,hLip⟩ := chart_global hm hL hf data Q
  have hloc : ∀ x ∈ (Set.univ : Set (E m)), ∃ r > 0, Metric.closedBall x r ⊆ Set.univ ∧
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
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere hm isOpen_univ
      hA hcv hu hLip (fun y _ ↦ hp y) hloc he
  have hsm := contDiffOn_infty_of_mongeAmpere_rpow hm hα hα' isOpen_univ hu₂ hhol
    (fun y _ ↦ gnomonicSupportFn_pos_of_hasOriginInInterior hL Q y) hpd hg
      (r := 0) (by simpa only [Real.rpow_zero,mul_one] using hdet)
  exact ⟨contDiffOn_univ.mp hsm,fun y ↦ hpd y (mem_univ y),hdet 0 (mem_univ 0)⟩

end Plane.ImageRegularity

namespace Plane

theorem remark_two {n : ℕ} (hn : 2 ≤ n) {K L : ConvexBody (E n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext hn).HasCurvatureFn L (imageDensity hn K h0)) :
    L.IsSmoothStrictlyConvex ∧ ∀ x : Sphere n, L.gaussCurvature x =
      ((vol K / vol (polarBody K h0)) / supportOnSphere K x ^ (n + 1))⁻¹ := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
  exact image_of_charts (m := m) (K := K) (c := vol K / vol (polarBody K h0))
    (ImageRegularity.regular_chart (by omega) hK h0 hL hf)

end Plane
