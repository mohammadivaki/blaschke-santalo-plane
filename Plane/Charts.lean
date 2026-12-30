import Plane.ImagePatch
import Plane.ImageWeak

/-!
# Interior regularity for the curvature image in arbitrary dimension

We adapt the local section estimate and the covering argument from
CurvatureImageIterations/PDE/GnomonicC11.lean to prescribed data in
gnomonic charts. In each chart the equation for the curvature image
has density c / h_K^(m+2) evaluated on the lifted argument.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace Plane.ImageRegularity

open private convexOn_comp_affineEquiv convexOn_const_mul
  local_lipschitz_grad_of_quad_upper norm_gnomonicSphere_sub_le from
  CurvatureImageIterations.PDE.GnomonicC11

def ChartData {m : ℕ} (L : ConvexBody (E (m+1))) : Prop :=
  ∀ Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1), ∃ g : E m → ℝ, (∀ y, 0 < g y) ∧ ContDiff ℝ 1 g ∧
    TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y ↦ (gnomonicSupportFn L Q y : EReal)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (g y))

set_option maxHeartbeats 800000 in
theorem chart_local {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hdata : ChartData L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ r_loc > 0, ∃ L_loc > 0,
      ∀ x ∈ Metric.ball (0 : E m) r_loc, ∀ y ∈ Metric.ball (0 : E m) r_loc,
        ‖∇ (gnomonicSupportFn L Q) y - ∇ (gnomonicSupportFn L Q) x‖ ≤ L_loc * ‖y - x‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let u : Ed → ℝ := gnomonicSupportFn L Q
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hu_cd : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  obtain ⟨g,hg_pos,hg_cd,hMA_u⟩ := hdata Q
  have hK2_comp : IsCompact (Metric.closedBall (0 : Ed) 2) := isCompact_closedBall 0 2
  obtain ⟨y_min, hy_min, hg_min⟩ :=
    hK2_comp.exists_isMinOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  obtain ⟨y_max, hy_max, hg_max⟩ :=
    hK2_comp.exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  set g_lo : ℝ := g y_min
  set g_hi : ℝ := g y_max
  have hg_lo_pos : 0 < g_lo := hg_pos y_min
  have hg_hi_pos : 0 < g_hi := hg_pos y_max
  obtain ⟨M_dg, hM_dg⟩ := hK2_comp.exists_bound_of_continuousOn
    (hg_cd.continuous_fderiv one_ne_zero).continuousOn
  set L_g : ℝ := max 0 M_dg
  have hg_lip2 : ∀ a ∈ Metric.closedBall (0 : Ed) 2, ∀ b ∈ Metric.closedBall (0 : Ed) 2,
      |g a - g b| ≤ L_g * ‖a - b‖ := by
    have hlip : LipschitzOnWith L_g.toNNReal g (Metric.closedBall (0 : Ed) 2) :=
      (convex_closedBall (0 : Ed) 2).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ => hg_cd.differentiable one_ne_zero y)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
          exact (hM_dg y hy).trans (le_max_right _ _))
    intro a ha b hb
    have h := hlip.dist_le_mul a ha b hb
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_left _ _)] at h
  set K_g : ℝ := L_g / g_lo
  have hKg_nn : 0 ≤ K_g := div_nonneg (le_max_left _ _) hg_lo_pos.le
  obtain ⟨δ_s, hδs_pos, hδs_le, hStep0⟩ := exists_quad_upper_of_small_section d hKg_nn
  have hgrad_cont : Continuous (∇ u) :=
    (toDual ℝ Ed).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  let D_gap : Ed × Ed → ℝ := fun q => u (q.1 + q.2) - u q.1 - ⟪∇ u q.1, q.2⟫
  have hD_cont : Continuous D_gap :=
    ((hu_cd.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hu_cd.continuous.comp continuous_fst)).sub
      ((hgrad_cont.comp continuous_fst).inner continuous_snd)
  let K_prod : Set (Ed × Ed) := Metric.closedBall (0 : Ed) (1 / 2) ×ˢ Metric.sphere (0 : Ed) δ_s
  have hK_prod_comp : IsCompact K_prod :=
    (isCompact_closedBall 0 (1 / 2)).prod (isCompact_sphere 0 δ_s)
  have hK_prod_ne : K_prod.Nonempty := by
    refine ⟨(0, δ_s • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℝ)),
      mem_closedBall_self (by norm_num), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hδs_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK_prod_comp.exists_isMinOn hK_prod_ne hD_cont.continuousOn
  have hq₀_ne : q₀.1 ≠ q₀.1 + q₀.2 := fun heq => by
    have h0 : q₀.2 = 0 := by
      have : q₀.1 + 0 = q₀.1 + q₀.2 := by simpa using heq
      exact (add_left_cancel this).symm
    have h1 := mem_sphere_zero_iff_norm.mp hq₀K.2
    rw [h0, norm_zero] at h1; linarith
  have hD_pos : 0 < D_gap q₀ := by
    have hst := strict_support_ineq_gnomonicSupportFn hm hL hfL Q hq₀_ne
    rw [add_sub_cancel_left] at hst; dsimp only [D_gap, u]; linarith
  set h₀ : ℝ := D_gap q₀ / 2
  have hh₀_pos : 0 < h₀ := half_pos hD_pos
  obtain ⟨R_lip, hR_lip⟩ := lipschitz_gnomonicSupportFn L Q
  obtain ⟨M_gr, hM_gr⟩ := (isCompact_closedBall (0 : Ed) (1 / 2)).exists_bound_of_continuousOn
    hgrad_cont.continuousOn
  set M_tot : ℝ := (R_lip : ℝ) + max 0 M_gr + 1
  have hM_tot_pos : 0 < M_tot := by
    have : 0 ≤ (R_lip : ℝ) := NNReal.coe_nonneg _
    have : 0 ≤ max 0 M_gr := le_max_left _ _
    dsimp only [M_tot]; linarith
  set r_low : ℝ := min (δ_s / 2) (h₀ / M_tot)
  have hr_low_pos : 0 < r_low := lt_min (half_pos hδs_pos) (div_pos hh₀_pos hM_tot_pos)
  obtain ⟨r_unif, C_unif, hr_unif_pos, hC_unif_pos, hQuad⟩ := hStep0 hr_low_pos
  set r_eff : ℝ := min (1 / 2) r_unif
  have hr_eff_pos : 0 < r_eff := lt_min (by norm_num) hr_unif_pos
  set C_eff : ℝ := g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * C_unif
  have hC_eff_pos : 0 < C_eff := mul_pos (Real.rpow_pos_of_pos hg_hi_pos _) hC_unif_pos
  have hquad_all : ∀ x ∈ Metric.ball (0 : Ed) r_eff, ∀ h ∈ Metric.closedBall (0 : Ed) r_eff,
      u (x + h) - u x - ⟪∇ u x, h⟫ ≤ C_eff * ‖h‖ ^ 2 := by
    intro x hx h hh
    have hx_half : x ∈ Metric.closedBall (0 : Ed) (1 / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hx2 : x ∈ Metric.closedBall (0 : Ed) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) hx_half
    set c_x : ℝ := (g x) ^ (-(((d + 1 : ℕ) : ℝ)⁻¹))
    have hgx_pos : 0 < g x := hg_pos x
    have hcx_pos : 0 < c_x := Real.rpow_pos_of_pos hgx_pos _
    have hcx_pow : c_x ^ (d + 1) = (g x)⁻¹ := by
      dsimp only [c_x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgx_pos.le, neg_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_neg_one]
    let ux : Ed → ℝ := fun y => c_x * (u (x + y) - u x - ⟪∇ u x, y⟫)
    let gx : Ed → ℝ := fun y => g (x + y) / g x
    set h₀x : ℝ := c_x * h₀
    have hux_conv : ConvexOn ℝ Set.univ ux := by
      have h1 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y)) := by
        have hcomp := convexOn_comp_affineEquiv (AffineEquiv.constVAdd ℝ Ed x) hu_conv
        exact hcomp
      have h2 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y) + (-u x - ⟪∇ u x, y⟫)) := by
        refine h1.add ⟨convex_univ, fun a _ b _ s t _ _ hst => ?_⟩
        simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
        have hlin : s * (-u x - ⟪∇ u x, a⟫) + t * (-u x - ⟪∇ u x, b⟫) =
            -(s + t) * u x - (s * ⟪∇ u x, a⟫ + t * ⟪∇ u x, b⟫) := by ring
        rw [hlin, hst]; linarith
      have heq : ux = fun y => c_x * (u (x + y) + (-u x - ⟪∇ u x, y⟫)) :=
        funext fun y => by dsimp only [ux]; ring
      rw [heq]
      exact convexOn_const_mul hcx_pos.le h2
    have hux_cd : ContDiff ℝ 1 ux :=
      contDiff_const.mul (((hu_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
        (innerSL ℝ (∇ u x)).contDiff)
    have hux0 : ux 0 = 0 := by simp [ux]
    have hux_grad0 : ∇ ux 0 = 0 := by
      have hmin : IsLocalMin ux 0 := Filter.Eventually.of_forall fun y => by
        rw [hux0]; dsimp only [ux]
        have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
          (hu_cd.differentiable one_ne_zero x) (y := x + y)
        rw [add_sub_cancel_left] at h1
        exact mul_nonneg hcx_pos.le (by linarith)
      simp [gradient, hmin.fderiv_eq_zero]
    have hMA_ux : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun y => (ux y : EReal)) =
        (volume : Measure Ed).withDensity (fun y => ENNReal.ofReal (gx y)) := by
      ext s hs
      let Tx : Ed ≃ᵃ[ℝ] Ed := AffineEquiv.constVAdd ℝ Ed x
      have hux_er : (fun y : Ed => (ux y : EReal)) =
          fun y => (c_x : EReal) * (((fun w => (u w : EReal)) ∘ Tx) y +
            ((inner ℝ y (-(∇ u x)) + (-u x) : ℝ) : EReal)) := funext fun y => by
        simp only [Function.comp_apply, Tx, AffineEquiv.constVAdd_apply, vadd_eq_add,
          ← EReal.coe_add, ← EReal.coe_mul]
        congr 1
        dsimp only [ux]
        rw [inner_neg_right, real_inner_comm]; ring
      rw [hux_er, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ hcx_pos, smul_apply, smul_eq_mul,
        TauCeti.mongeAmpereMeasure_add_affine volume _ (-(∇ u x)) (-u x),
        TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ Tx hs,
        finrank_euclideanSpace_fin, hcx_pow, hMA_u]
      have hTx_det : |LinearMap.det (Tx.linear : Ed →ₗ[ℝ] Ed)| = 1 := by
        have : (Tx.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one]
      have hTs_meas : MeasurableSet (Tx '' s) := by
        rw [show Tx '' s = Tx.symm ⁻¹' s from Tx.toEquiv.image_eq_preimage_symm s]
        exact hs.preimage Tx.symm.continuous_of_finiteDimensional.measurable
      rw [hTx_det, ENNReal.ofReal_one, one_mul, withDensity_apply _ hTs_meas, withDensity_apply _ hs]
      have hmeas_emb : MeasurableEmbedding (Tx : Ed → Ed) :=
        (AffineEquiv.toContinuousAffineEquiv Tx).toHomeomorph.measurableEmbedding
      have hmap_vol : Measure.map Tx (volume : Measure Ed) = (volume : Measure Ed) := by
        ext t ht
        rw [Measure.map_apply hmeas_emb.measurable ht,
          show Tx ⁻¹' t = Tx.symm '' t from (Tx.symm.toEquiv.image_eq_preimage_symm t).symm,
          Measure.addHaar_image_affineEquiv volume Tx.symm t]
        have : (Tx.symm.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one, ENNReal.ofReal_one, one_mul]
      have hchange : ∫⁻ y in Tx '' s, ENNReal.ofReal (g y) ∂volume =
          ∫⁻ y in s, ENNReal.ofReal (g (x + y)) ∂volume := by
        conv_lhs => rw [← hmap_vol]
        rw [← lintegral_indicator hTs_meas, hmeas_emb.lintegral_map, ← lintegral_indicator hs]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ s
        · rw [Set.indicator_of_mem (mem_image_of_mem Tx hy), Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem (fun hm => hy ((Tx.injective.mem_set_image).mp hm)),
            Set.indicator_of_notMem hy]
      rw [hchange, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hs fun y _ => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hgx_pos.le)]
      congr 1; dsimp only [gx]; ring
    have hgx_lip : ∀ y ∈ Metric.ball (0 : Ed) 1, |gx y - 1| ≤ K_g * ‖y‖ := fun y hy => by
      have hxy2 : x + y ∈ Metric.closedBall (0 : Ed) 2 := by
        rw [mem_closedBall_zero_iff]
        have h1 := mem_closedBall_zero_iff.mp hx_half
        have h2 := mem_ball_zero_iff.mp hy
        exact (norm_add_le x y).trans (by linarith)
      have hdiff : gx y - 1 = (g (x + y) - g x) / g x := by
        dsimp only [gx]; field_simp [hgx_pos.ne']
      rw [hdiff, abs_div, abs_of_pos hgx_pos]
      have h1 := hg_lip2 (x + y) hxy2 x hx2
      rw [add_sub_cancel_left] at h1
      have h2 : g_lo ≤ g x := hg_min hx2
      calc |g (x + y) - g x| / g x ≤ (L_g * ‖y‖) / g_lo :=
            div_le_div₀ (by positivity) h1 hg_lo_pos h2
        _ = K_g * ‖y‖ := by dsimp only [K_g]; ring
    have hS_lo_x : Metric.ball (0 : Ed) r_low ⊆ {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} := by
      intro y hy
      have hyn : ‖y‖ < r_low := mem_ball_zero_iff.mp hy
      have hy1 : y ∈ Metric.ball (0 : Ed) 1 := by
        rw [mem_ball_zero_iff]
        have : r_low ≤ δ_s / 2 := min_le_left _ _
        linarith
      refine ⟨hy1, ?_⟩
      dsimp only [ux, h₀x]
      refine mul_lt_mul_of_pos_left ?_ hcx_pos
      have hlip_y : u (x + y) - u x ≤ (R_lip : ℝ) * ‖y‖ := by
        have h1 := hR_lip.dist_le_mul (x + y) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h1
        exact (le_abs_self _).trans h1
      have hgr_y : -⟪∇ u x, y⟫ ≤ max 0 M_gr * ‖y‖ := by
        have h1 := abs_real_inner_le_norm (∇ u x) y
        have h2 : ‖∇ u x‖ ≤ max 0 M_gr := (hM_gr x hx_half).trans (le_max_right _ _)
        have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
        linarith [(abs_le.mp h3).1]
      have hlt_h₀ : M_tot * ‖y‖ < h₀ := by
        have hr2 : r_low ≤ h₀ / M_tot := min_le_right _ _
        calc M_tot * ‖y‖ < M_tot * r_low := mul_lt_mul_of_pos_left hyn hM_tot_pos
          _ ≤ M_tot * (h₀ / M_tot) := mul_le_mul_of_nonneg_left hr2 hM_tot_pos.le
          _ = h₀ := mul_div_cancel₀ _ hM_tot_pos.ne'
      have : u (x + y) - u x - ⟪∇ u x, y⟫ ≤ M_tot * ‖y‖ := by
        dsimp only [M_tot]; nlinarith [norm_nonneg y]
      linarith
    have hS_hi_x : {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} ⊆ Metric.ball (0 : Ed) δ_s := by
      intro y hy
      by_contra hnot
      rw [mem_ball_zero_iff, not_lt] at hnot
      have hyn_pos : 0 < ‖y‖ := hδs_pos.trans_le hnot
      set t : ℝ := δ_s / ‖y‖
      have ht_pos : 0 < t := div_pos hδs_pos hyn_pos
      have ht_le1 : t ≤ 1 := (div_le_one hyn_pos).mpr hnot
      set w : Ed := t • y
      have hw_sph : w ∈ Metric.sphere (0 : Ed) δ_s := by
        rw [mem_sphere_zero_iff_norm]; dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hyn_pos.ne']
      have hDw : D_gap q₀ ≤ D_gap (x, w) := hq₀_min ⟨hx_half, hw_sph⟩
      have hconv_w : ux w ≤ t * ux y := by
        have h1 := hux_conv.2 (mem_univ (0 : Ed)) (mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
        simpa [hux0, w, smul_eq_mul] using h1
      have hux_w_ge : c_x * D_gap q₀ ≤ ux w := by
        dsimp only [ux, D_gap] at hDw ⊢
        exact mul_le_mul_of_nonneg_left hDw hcx_pos.le
      have hux_y_lt : ux y < c_x * (D_gap q₀ / 2) := hy.2
      have ht_ux_lt : t * ux y < c_x * D_gap q₀ := by
        have hnn : 0 ≤ ux y := by
          have := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hux_conv
            (hux_cd.differentiable one_ne_zero 0) (y := y)
          simpa [hux0, hux_grad0] using this
        calc t * ux y ≤ 1 * ux y := mul_le_mul_of_nonneg_right ht_le1 hnn
          _ = ux y := one_mul _
          _ < c_x * (D_gap q₀ / 2) := hux_y_lt
          _ ≤ c_x * D_gap q₀ := by nlinarith [hcx_pos, hD_pos]
      linarith
    have hq_ux := hQuad (mul_pos hcx_pos hh₀_pos) hux_conv hux_cd hux0 hux_grad0 hMA_ux hgx_lip
      hS_lo_x hS_hi_x h (Metric.closedBall_subset_closedBall (min_le_right _ _) hh)
    have hcx_inv : c_x⁻¹ = (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
      dsimp only [c_x]; rw [Real.rpow_neg hgx_pos.le, inv_inv]
    have hgx_le : (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hgx_pos.le (hg_max hx2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hq_ux (inv_nonneg.mpr hcx_pos.le)
    dsimp only [ux] at hmul
    rw [← mul_assoc, inv_mul_cancel₀ hcx_pos.ne', one_mul, hcx_inv] at hmul
    calc u (x + h) - u x - ⟪∇ u x, h⟫ ≤ (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) := hmul
      _ ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hgx_le (by positivity)
      _ = C_eff * ‖h‖ ^ 2 := by dsimp only [C_eff]; ring
  exact ⟨r_eff / 4, by positivity, 4 * C_eff, by positivity,
    local_lipschitz_grad_of_quad_upper hr_eff_pos hC_eff_pos hu_conv hu_cd hquad_all⟩

set_option maxHeartbeats 800000 in
theorem chart_global {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hdata : ChartData L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ L_glob > 0, ∀ x y : E m,
      ‖∇ (gnomonicSupportFn L Q) x - ∇ (gnomonicSupportFn L Q) y‖ ≤ L_glob * ‖x - y‖ := by
  choose suppPt hsupp_mem hsupp_eq using fun v : Sphere (m + 1) => exists_mem_supportFn_eq L v.1
  have hsupp_chart : ∀ (Q' : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m),
      let w : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q' (gnomonicSphere y)
      gnomonicProj m (Q'.symm (suppPt w)) = ∇ (gnomonicSupportFn L Q') y ∧
      (Q'.symm (suppPt w)) (Fin.last m) =
        gnomonicSupportFn L Q' y - ⟪∇ (gnomonicSupportFn L Q') y, y⟫ := by
    intro Q' y w
    set u' := gnomonicSupportFn L Q'
    have hdiff' : Differentiable ℝ u' :=
      (contDiff_one_gnomonicSupportFn hm hL hfL Q').differentiable one_ne_zero
    have hpos := norm_gnomonicLift_pos y
    have hvec : Q' (gnomonicLift y) = ‖gnomonicLift y‖ • w.1 := by
      change Q' (gnomonicLift y) = ‖gnomonicLift y‖ • Q' (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hp_eq : ⟪suppPt w, Q' (gnomonicLift y)⟫ = u' y := by
      change ⟪suppPt w, Q' (gnomonicLift y)⟫ = supportFn L (Q' (gnomonicLift y))
      rw [hvec, real_inner_smul_right, supportFn_smul_vec L hpos.le, hsupp_eq w]
    have hg_sub : ∀ z : E m, u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ ≤ u' z := fun z => by
      have h1 : ⟪suppPt w, Q' (gnomonicLift z)⟫ ≤ u' z := inner_le_supportFn (hsupp_mem w) _
      have h2 : ⟪suppPt w, Q' (gnomonicLift z)⟫ = u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ := by
        have hdiff_lift : Q' (gnomonicLift z) = Q' (gnomonicLift y) + Q' (gnomonicEmbed m (z - y)) := by
          rw [← map_add]; congr 1; simp only [gnomonicLift, map_sub]; abel
        rw [hdiff_lift, inner_add_right, hp_eq, ← Q'.symm.inner_map_map, Q'.symm_apply_apply,
          inner_gnomonicEmbed_right, real_inner_comm]
      linarith
    have hg_eq : gnomonicProj m (Q'.symm (suppPt w)) = ∇ u' y := by
      have hmem : gnomonicProj m (Q'.symm (suppPt w)) ∈
          TauCeti.subdifferential (innerₗ (E m)) (fun z => (u' z : EReal)) y := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _
          (fun _ => EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
        intro z _
        simpa only [EReal.toReal_coe, innerₗ_apply_apply] using hg_sub z
      exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hmem
        (Eventually.of_forall fun _ => EReal.coe_ne_top _) (hdiff' y)).gradient.symm
    refine ⟨hg_eq, ?_⟩
    have hsplit : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ =
        ⟪gnomonicProj m (Q'.symm (suppPt w)), y⟫ + (Q'.symm (suppPt w)) (Fin.last m) := by
      rw [gnomonicLift, inner_add_right, inner_gnomonicEmbed_right, northPoleVec,
        EuclideanSpace.inner_single_right]; simp
    have hinner_eq : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ = u' y := by
      rw [← hp_eq, ← Q'.inner_map_map, Q'.apply_symm_apply]
    rw [hg_eq] at hsplit; linarith
  have hloc_supp : ∀ v : Sphere (m + 1), ∃ δ > 0, ∃ K > 0,
      ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖suppPt w₁ - suppPt w₂‖ ≤ K * dist w₁ w₂ := by
    intro v
    obtain ⟨Qv, hQv⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp v.2)
    obtain ⟨r_loc, hr_loc, L_loc, hL_loc, hlip_grad⟩ :=
      chart_local hm hL hfL hdata Qv
    set r₀ : ℝ := min 1 r_loc
    have hr₀_pos : 0 < r₀ := lt_min one_pos hr_loc
    obtain ⟨R_u, hR_u⟩ := lipschitz_gnomonicSupportFn L Qv
    obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : E m) r₀).exists_bound_of_continuousOn
      ((toDual ℝ (E m)).symm.continuous.comp
        ((contDiff_one_gnomonicSupportFn hm hL hfL Qv).continuous_fderiv one_ne_zero)).continuousOn
    set δ : ℝ := min (1 / 2) (r₀ / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hinv_props : ∀ w ∈ Metric.ball v δ,
        let w' : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w
        (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) ∧ gnomonicSphereInv w' ∈ Metric.ball (0 : E m) r₀ := by
      intro w hw w'
      have hdist : ‖w'.1 - northPoleVec m‖ < δ := by
        have h1 : dist w v < δ := Metric.mem_ball.mp hw
        change ‖w.1 - v.1‖ < δ at h1
        have h2 : w'.1 - northPoleVec m = Qv.symm (w.1 - v.1) := by
          rw [map_sub, show Qv.symm v.1 = northPoleVec m from by rw [← hQv, Qv.symm_apply_apply]]; rfl
        rw [h2, Qv.symm.norm_map]; exact h1
      have hlast_diff : |w'.1 (Fin.last m) - 1| < δ := by
        have h1 := PiLp.norm_apply_le (w'.1 - northPoleVec m) (Fin.last m)
        simpa [Real.norm_eq_abs, northPoleVec] using h1.trans_lt hdist
      have hlast_ge : (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) := by
        have := (abs_lt.mp hlast_diff).1; linarith [min_le_left (1 / 2 : ℝ) (r₀ / 4)]
      refine ⟨hlast_ge, ?_⟩
      rw [mem_ball_zero_iff, gnomonicSphereInv, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hproj_lt : ‖gnomonicProj m w'.1‖ < δ := by
        have heq : gnomonicProj m w'.1 = gnomonicProj m (w'.1 - northPoleVec m) := by
          ext j; simp [gnomonicProj, Fin.init, northPoleVec]
        rw [heq]
        have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
          rw [← (gnomonicEmbed m).norm_map]
          have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
                ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
            rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
          nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
        exact (hproj_le _).trans_lt hdist
      have hinv_le : (w'.1 (Fin.last m))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      calc (w'.1 (Fin.last m))⁻¹ * ‖gnomonicProj m w'.1‖
          < 2 * δ := by
            have := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (gnomonicProj m w'.1))
            linarith [mul_lt_mul_of_pos_left hproj_lt zero_lt_two]
        _ ≤ r₀ := by linarith [min_le_right (1 / 2 : ℝ) (r₀ / 4)]
    have hinv_lip : ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁) -
          gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)‖ ≤ 6 * dist w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      set a := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁
      set b := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂
      have ha_last : (1 / 2 : ℝ) ≤ a.1 (Fin.last m) := (hinv_props w₁ hw₁).1
      have hb_last : (1 / 2 : ℝ) ≤ b.1 (Fin.last m) := (hinv_props w₂ hw₂).1
      have hab : ‖a.1 - b.1‖ = dist w₁ w₂ := by
        change ‖Qv.symm w₁.1 - Qv.symm w₂.1‖ = ‖w₁.1 - w₂.1‖
        rw [← map_sub, Qv.symm.norm_map]
      have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
        rw [← (gnomonicEmbed m).norm_map]
        have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
              ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
          rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
        nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
      have hsplit : gnomonicSphereInv a - gnomonicSphereInv b =
          (a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1) +
            ((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1 := by
        simp only [gnomonicSphereInv, map_sub, smul_sub, sub_smul]; abel
      rw [hsplit]
      have h1 : ‖(a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1)‖ ≤ 2 * dist w₁ w₂ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        have hinv : (a.1 (Fin.last m))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc (a.1 (Fin.last m))⁻¹ * ‖gnomonicProj m (a.1 - b.1)‖
            ≤ 2 * ‖a.1 - b.1‖ := mul_le_mul hinv (hproj_le _) (norm_nonneg _) zero_le_two
          _ = 2 * dist w₁ w₂ := by rw [hab]
      have h2 : ‖((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1‖ ≤ 4 * dist w₁ w₂ := by
        have ha_pos : 0 < a.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) ha_last
        have hb_pos : 0 < b.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) hb_last
        rw [norm_smul, Real.norm_eq_abs,
          show (a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹ =
            (b.1 (Fin.last m) - a.1 (Fin.last m)) / (a.1 (Fin.last m) * b.1 (Fin.last m)) by
              field_simp [ha_pos.ne', hb_pos.ne'],
          abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
        have hnum : |b.1 (Fin.last m) - a.1 (Fin.last m)| ≤ dist w₁ w₂ := by
          rw [abs_sub_comm, ← hab]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a.1 - b.1) (Fin.last m)
        have hden : (1 / 4 : ℝ) ≤ a.1 (Fin.last m) * b.1 (Fin.last m) := by nlinarith
        have hpb : ‖gnomonicProj m b.1‖ ≤ 1 := by
          exact (hproj_le b.1).trans (mem_sphere_zero_iff_norm.mp b.2).le
        calc |b.1 (Fin.last m) - a.1 (Fin.last m)| / (a.1 (Fin.last m) * b.1 (Fin.last m)) *
              ‖gnomonicProj m b.1‖
            ≤ (dist w₁ w₂ / (1 / 4 : ℝ)) * 1 :=
              mul_le_mul (div_le_div₀ dist_nonneg hnum (by norm_num) hden) hpb (norm_nonneg _) (by positivity)
          _ = 4 * dist w₁ w₂ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    set K_v : ℝ := 6 * (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) + 1
    refine ⟨δ, hδ_pos, K_v, by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      dsimp only [K_v]; linarith, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    set y₁ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁)
    set y₂ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)
    have hy₁_in : y₁ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₁ hw₁).2
    have hy₂_in : y₂ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₂ hw₂).2
    have hw₁_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₁) = w₁ := by
      have hu1 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁).1 (Fin.last m)
        linarith [(hinv_props w₁ hw₁).1]
      rw [gnomonicSphere_gnomonicSphereInv hu1]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    have hw₂_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₂) = w₂ := by
      have hu2 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂).1 (Fin.last m)
        linarith [(hinv_props w₂ hw₂).1]
      rw [gnomonicSphere_gnomonicSphereInv hu2]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    obtain ⟨hp1, hl1⟩ := hsupp_chart Qv y₁
    obtain ⟨hp2, hl2⟩ := hsupp_chart Qv y₂
    rw [hw₁_eq] at hp1 hl1; rw [hw₂_eq] at hp2 hl2
    have hsplit_norm : ∀ z : E (m + 1), ‖z‖ ≤ ‖gnomonicProj m z‖ + |z (Fin.last m)| := fun z => by
      have hsq : ‖z‖ ^ 2 = ‖gnomonicProj m z‖ ^ 2 + |z (Fin.last m)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
          Real.norm_eq_abs, sq_abs]
        rfl
      nlinarith [norm_nonneg z, norm_nonneg (gnomonicProj m z), abs_nonneg (z (Fin.last m))]
    have hnorm_eq : ‖suppPt w₁ - suppPt w₂‖ = ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ := by
      rw [← map_sub, Qv.symm.norm_map]
    rw [hnorm_eq]
    have h1 := hsplit_norm (Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂))
    rw [map_sub, hp1, hp2, PiLp.sub_apply, hl1, hl2] at h1
    have hgrad_d : ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ ≤ L_loc * ‖y₁ - y₂‖ := by
      rw [norm_sub_rev, norm_sub_rev y₁ y₂]
      exact hlip_grad y₁ (Metric.ball_subset_ball (min_le_right _ _) hy₁_in)
        y₂ (Metric.ball_subset_ball (min_le_right _ _) hy₂_in)
    have hu_d : |gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂| ≤ (R_u : ℝ) * ‖y₁ - y₂‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hR_u.dist_le_mul y₁ y₂
    have hinner_d : |⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫| ≤
        (L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have hsplit_i : ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫ =
          ⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫ +
          ⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit_i]
      have ha : |⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫| ≤
          L_loc * ‖y₁ - y₂‖ := by
        have hy₁_le1 : ‖y₁‖ ≤ 1 := (mem_ball_zero_iff.mp hy₁_in).le.trans (min_le_left _ _)
        calc _ ≤ ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ * ‖y₁‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L_loc * ‖y₁ - y₂‖) * 1 := mul_le_mul hgrad_d hy₁_le1 (norm_nonneg _) (by positivity)
          _ = L_loc * ‖y₁ - y₂‖ := mul_one _
      have hb : |⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫| ≤ max 0 M_g * ‖y₁ - y₂‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((hM_g y₂ (Metric.ball_subset_closedBall hy₂_in)).trans (le_max_right _ _)) (norm_nonneg _))
      exact (abs_add_le _ _).trans (by linarith)
    have hlast_d : |(gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
        (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫)| ≤
        ((R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have heq : (gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
          (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) =
          (gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂) -
          (⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) := by ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have htot_y : ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ ≤
        (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by linarith
    have hy_lip := hinv_lip w₁ hw₁ w₂ hw₂
    have hcoeff_nn : 0 ≤ L_loc + (R_u : ℝ) + L_loc + max 0 M_g := by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      linarith
    calc ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖
        ≤ (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * (6 * dist w₁ w₂) :=
          htot_y.trans (mul_le_mul_of_nonneg_left hy_lip hcoeff_nn)
      _ ≤ K_v * dist w₁ w₂ := by
          dsimp only [K_v]; nlinarith [dist_nonneg (x := w₁) (y := w₂)]
  have : CompactSpace (Sphere (m + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E (m + 1)) 1)
  have hcomp_sph : IsCompact (Set.univ : Set (Sphere (m + 1))) := isCompact_univ
  choose δ_f hδ_f_pos K_f hK_f_pos hlip_f using hloc_supp
  obtain ⟨t, ht_cov⟩ := hcomp_sph.elim_nhds_subcover (fun v => Metric.ball v (δ_f v / 2))
    (fun v _ => Metric.ball_mem_nhds v (half_pos (hδ_f_pos v)))
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv₀ : (⟨northPoleVec m, by simp [northPoleVec]⟩ : Sphere (m + 1)) ∈
        ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ _)
    simp [hemp] at hv₀
  set δ_min : ℝ := t.inf' ht_ne (fun v => δ_f v / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun v _ => half_pos (hδ_f_pos v)
  set K_max : ℝ := t.sup' ht_ne K_f
  have hK_max_pos : 0 < K_max := by
    obtain ⟨v₀, hv₀⟩ := ht_ne; exact (hK_f_pos v₀).trans_le (Finset.le_sup' K_f hv₀)
  obtain ⟨R_L, hR_L_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
  set L_supp : ℝ := max K_max (2 * R_L / δ_min)
  have hL_supp_pos : 0 < L_supp := lt_of_lt_of_le hK_max_pos (le_max_left _ _)
  have hsupp_glob : ∀ w₁ w₂ : Sphere (m + 1), ‖suppPt w₁ - suppPt w₂‖ ≤ L_supp * dist w₁ w₂ := by
    intro w₁ w₂
    by_cases hclose : dist w₁ w₂ < δ_min
    · have hw₁_mem : w₁ ∈ ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ w₁)
      simp only [Set.mem_iUnion, exists_prop] at hw₁_mem
      obtain ⟨v, hvt, hw₁_ball⟩ := hw₁_mem
      have hδ_le : δ_min ≤ δ_f v / 2 := Finset.inf'_le (fun u => δ_f u / 2) hvt
      have hw₁_v : w₁ ∈ Metric.ball v (δ_f v) := Metric.ball_subset_ball (by linarith [hδ_f_pos v]) hw₁_ball
      have hw₂_v : w₂ ∈ Metric.ball v (δ_f v) := by
        rw [Metric.mem_ball]
        have h1 : dist w₁ v < δ_f v / 2 := Metric.mem_ball.mp hw₁_ball
        have h2 : dist w₂ w₁ < δ_f v / 2 := by rw [dist_comm]; exact hclose.trans_le hδ_le
        linarith [dist_triangle w₂ w₁ v]
      have hKv : K_f v ≤ L_supp := (Finset.le_sup' K_f hvt).trans (le_max_left _ _)
      exact (hlip_f v w₁ hw₁_v w₂ hw₂_v).trans (mul_le_mul_of_nonneg_right hKv dist_nonneg)
    · push Not at hclose
      have hbd : ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L :=
        (norm_sub_le _ _).trans (by linarith [hR_L _ (hsupp_mem w₁), hR_L _ (hsupp_mem w₂)])
      calc ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L := hbd
        _ = (2 * R_L / δ_min) * δ_min := (div_mul_cancel₀ _ hδ_min_pos.ne').symm
        _ ≤ (2 * R_L / δ_min) * dist w₁ w₂ := mul_le_mul_of_nonneg_left hclose (by positivity)
        _ ≤ L_supp * dist w₁ w₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  refine ⟨2 * L_supp, by positivity, fun x y => ?_⟩
  set wx := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere x)
  set wy := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hgx := (hsupp_chart Q x).1
  have hgy := (hsupp_chart Q y).1
  rw [← hgx, ← hgy, ← map_sub]
  have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
    rw [← (gnomonicEmbed m).norm_map]
    have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
          ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
      rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
    nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
  have hdist_w : dist wx wy ≤ 2 * ‖x - y‖ := by
    change ‖Q (gnomonicSphere x).1 - Q (gnomonicSphere y).1‖ ≤ 2 * ‖x - y‖
    rw [← map_sub, Q.norm_map]
    exact norm_gnomonicSphere_sub_le x y
  calc ‖gnomonicProj m (Q.symm (suppPt wx) - Q.symm (suppPt wy))‖
      ≤ ‖Q.symm (suppPt wx) - Q.symm (suppPt wy)‖ := hproj_le _
    _ = ‖suppPt wx - suppPt wy‖ := by rw [← map_sub, Q.symm.norm_map]
    _ ≤ L_supp * dist wx wy := hsupp_glob wx wy
    _ ≤ L_supp * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hdist_w hL_supp_pos.le
    _ = (2 * L_supp) * ‖x - y‖ := by ring

end Plane.ImageRegularity
