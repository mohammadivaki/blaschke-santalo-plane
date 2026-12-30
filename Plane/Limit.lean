import Plane.SmoothApprox
import Plane.Distance
import LpStability.PlanarLimit

/-!
# Passage to arbitrary origin-symmetric bodies

At a fixed ε' > ε the volume-product inequality holds along a tail
of the approximating sequence. We first let the bodies converge and
then let ε' decrease to ε.
-/

noncomputable section

open CurvatureImageIterations LpStability LpStability.Planar Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K : ConvexBody (E 2)} {A : ℕ → ConvexBody (E 2)} {ε : ℝ}

open private product_tendsto from LpStability.PlanarLimit

private theorem product_at_origin (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    {b : ℝ} (hb : b ≤ Convex.polarVolumeProduct (K : Set (E 2)) / vol (unitBall 2)^2) :
    Planar.ProductBound K b := by
  intro x hx
  rw [Planar.product_eq hx,vol_translate]
  rw [Planar.product_eq h0] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_
    (div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos 2)).le)
  rw [← Planar.polar_average h0,← Planar.polar_average hx]
  have hx' : -x ∈ interior (K : Set (E 2)) :=
    mem_interior_of_hasOriginInInterior_translate_neg (by rwa [neg_neg])
  simpa only [neg_zero,translate_zero,neg_neg] using
    Negative.center_min le_rfl (by norm_num) (symmetric_center h0 hs (-2)) hx'

private theorem product_eventually (h0 : HasOriginInInterior K)
    (hi : ∀ i, HasOriginInInterior (A i)) (hs : ∀ i, IsOriginSymmetric (A i))
    (hA : Tendsto A atTop (𝓝 K)) (he : 0 ≤ ε) (hp : Planar.ProductBound K (1+ε)⁻¹)
    {t : ℝ} (ht : ε < t) : ∀ᶠ i in atTop, Planar.ProductBound (A i) (1+t)⁻¹ := by
  have hb : (1+ε)⁻¹ ≤ vol K * vol (polarBody K h0) / vol (unitBall 2)^2 := by
    have hh := hp.test h0
    rwa [Planar.polar_average h0,div_mul_div_comm,← sq] at hh
  have hi' : (1+t)⁻¹ < (1+ε)⁻¹ :=
    (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  filter_upwards [(product_tendsto h0 hi hA).eventually (lt_mem_nhds (hi'.trans_le hb))]
    with i h
  exact product_at_origin (hi i) (hs i) (le_of_lt h)

private theorem bm_limit (h0 : HasOriginInInterior K)
    (hi : ∀ i, HasOriginInInterior (A i)) (hs : ∀ i, IsOriginSymmetric (A i))
    (hA : Tendsto A atTop (𝓝 K)) {c : ℝ}
    (hc : ∀ᶠ i in atTop, BanachMazur (A i) (unitBall 2) ≤ c) :
    BanachMazur K (unitBall 2) ≤ c := by
  obtain ⟨a,_,ha,h⟩ := exists_bounds_supportOnSphere h0
  let d (i : ℕ) := dist (A i) K / a
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,zero_div] using (tendsto_iff_dist_tendsto_zero.mp hA).div_const a
  have hf : Tendsto (fun i ↦ (1+d i)/(1-d i) * c) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add hd).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hd) (by norm_num)).mul_const c
  apply ge_of_tendsto hf
  filter_upwards [hc,hd.eventually (gt_mem_nhds zero_lt_one)] with i hi' hd'
  have hn : 0 ≤ d i := div_nonneg dist_nonneg ha.le
  have hp : 0 < 1-d i := sub_pos.mpr hd'
  have hb (u : Sphere 2) : (1-d i)*supportOnSphere K u ≤ supportOnSphere (A i) u ∧
      supportOnSphere (A i) u ≤ (1+d i)*supportOnSphere K u := by
    have hdist : dist (A i) K ≤ d i * supportOnSphere K u :=
      (div_mul_cancel₀ _ ha.ne').symm.le.trans (mul_le_mul_of_nonneg_left (h u).1 hn)
    obtain ⟨hl,hu⟩ := abs_le.mp ((abs_supportOnSphere_sub_le_dist _ _ u).trans hdist)
    constructor <;> linarith
  have hab : 1 - d i ≤ 1 + d i := by linarith
  have hl : (1-d i) • K ≤ A i := le_iff_supportOnSphere_le.mpr fun u ↦ by
    rw [supportOnSphere_smul_body _ hp.le]
    exact (hb u).1
  have hu : A i ≤ (1+d i) • K := le_iff_supportOnSphere_le.mpr fun u ↦ by
    rw [supportOnSphere_smul_body _ (hp.le.trans hab)]
    exact (hb u).2
  obtain ⟨T,hl',hu'⟩ := support_factor hp hab hl hu
  have hq := (one_le_div hp).mpr hab
  exact (compose_bound (hi i) (hs i) hq T hl' hu').trans
    (mul_le_mul_of_nonneg_left hi' (zero_le_one.trans hq))

/-- The approximation argument on p. 458, including the case ε = 0. -/
theorem pass_to_limit
    (h : ∀ {K : ConvexBody (E 2)} {ε : ℝ},
      K.IsSmoothStrictlyConvex → HasOriginInInterior K → IsOriginSymmetric K →
      0 < ε → Real.sqrt ε ≤ 1 / 512 → Planar.ProductBound K (1+ε)⁻¹ →
      BanachMazur K (unitBall 2) ≤ 1 + 1024 * Real.sqrt ε)
    {K : ConvexBody (E 2)} {ε : ℝ} (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (he : 0 ≤ ε) (he' : Real.sqrt ε < 1 / 512)
    (hp : Planar.ProductBound K (1+ε)⁻¹) :
    BanachMazur K (unitBall 2) ≤ 1 + 1024 * Real.sqrt ε := by
  obtain ⟨A,hb,hA⟩ := smooth_approx h0 hs
  have hi i := (hb i).2.1
  have hs' i := (hb i).2.2
  let t (j : ℕ) := ε + 1 / (j + 1 : ℝ)
  have ht : Tendsto t atTop (𝓝 ε) := by
    simpa [t] using (tendsto_const_nhds (x := ε)).add tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto ((ht.sqrt.const_mul 1024).const_add 1)
  filter_upwards [ht.sqrt.eventually (gt_mem_nhds he')] with j hj
  have ht' : ε < t j := lt_add_of_pos_right _ (by positivity)
  apply bm_limit h0 hi hs' hA
  filter_upwards [product_eventually h0 hi hs' hA he hp ht'] with i hp'
  exact h (hb i).1 (hi i) (hs' i) (he.trans_lt ht') (le_of_lt hj) hp'

end Plane
