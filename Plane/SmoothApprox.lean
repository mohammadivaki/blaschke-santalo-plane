import LpStability.PlanarGeometry
import LpStability.LpMixedVariation
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

/-!
# Approximation by smooth symmetric bodies

For the density argument on p. 458 take a finite net in the body.
Starting with a small disk, add the symmetric segments corresponding to
the net points by Firey addition with large even exponents. The resulting
support function is smooth off the origin. Adding a final disk makes the
radii of curvature positive.
-/

noncomputable section

open CurvatureImageIterations LpStability LpStability.Planar Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L : ConvexBody (E 2)} {δ : ℝ}

namespace Approx

private def Regular (L : ConvexBody (E 2)) : Prop :=
  ContDiffOn ℝ ∞ L.innerSupportFun ({0}ᶜ : Set (E 2)) ∧
  HasOriginInInterior L ∧ IsOriginSymmetric L

private theorem symmetric (h : ∀ u : E 2, K.innerSupportFun (-u) = K.innerSupportFun u) :
    IsOriginSymmetric K := by
  intro x hx
  apply mem_iff_forall_inner_le_supportOnSphere.mpr
  intro u
  rw [inner_neg_left,← inner_neg_right,supportOnSphere,supportFn_eq_innerSupportFun,← h]
  exact K.inner_le_innerSupportFun _ hx

private theorem ball_eq {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall (0 : E 2) r hr).innerSupportFun = fun x ↦ r * ‖x‖ := by
  ext x
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,ConvexBody.supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.norm_map,inner_zero_right,zero_add]

private theorem ball_smooth {r : ℝ} (hr : 0 ≤ r) :
    ContDiffOn ℝ ∞ (ConvexBody.closedBall (0 : E 2) r hr).innerSupportFun
      ({0}ᶜ : Set (E 2)) := by
  rw [ball_eq]
  exact contDiffOn_const.mul (fun _ hx ↦ (contDiffAt_norm (n := ∞) ℝ hx).contDiffWithinAt)

private theorem ball_support {r : ℝ} (hr : 0 ≤ r) (u : Sphere 2) :
    supportOnSphere (ConvexBody.closedBall (0 : E 2) r hr) u = r := by
  simp only [supportOnSphere,supportFn_eq_innerSupportFun,ball_eq,norm_eq_of_mem_sphere u,mul_one]

private theorem ball_regular {r : ℝ} (hr : 0 < r) :
    Regular (ConvexBody.closedBall (0 : E 2) r hr.le) := by
  refine ⟨ball_smooth _,hasOriginInInterior_of_pos_lower_bound hr ?_,symmetric ?_⟩
  · intro u
    exact (ball_support hr.le u).ge
  · intro u
    simp only [ball_eq,norm_neg]

private theorem power_choice {b : ℝ} (_hb : 0 < b) (hδ : 0 < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ (2 : ℝ) ^ (1 / ((2*n : ℕ) : ℝ)) * b ≤ b + δ := by
  have ht : Tendsto (fun n : ℕ ↦ 1 / ((2*n : ℕ) : ℝ)) atTop (𝓝 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id)
  have hc : Continuous (fun t : ℝ ↦ (2:ℝ) ^ t * b) := by fun_prop (disch := norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ (2:ℝ) ^ (1 / ((2*n : ℕ) : ℝ)) * b) atTop (𝓝 b) := by
    simpa [Function.comp_def] using (hc.tendsto 0).comp ht
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (show b < b+δ by linarith)))).exists
  exact ⟨n,hn,le_of_lt hh⟩

private theorem estimate {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 < p) :
    max a b ≤ (a ^ p + b ^ p) ^ (1 / p) ∧
    (a ^ p + b ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1/p) * max a b := by
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have he : c^p ≤ a^p + b^p := by
    rcases le_total a b with h | h
    · rw [show c = b from max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)
    · rw [show c = a from max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hi : a^p + b^p ≤ 2 * c^p := by
    rw [two_mul]
    exact add_le_add (Real.rpow_le_rpow ha.le (le_max_left _ _) hp.le)
      (Real.rpow_le_rpow hb (le_max_right _ _) hp.le)
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) he (one_div_pos.mpr hp).le
  have hu := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb _)) hi (one_div_pos.mpr hp).le
  rw [← Real.rpow_mul hc.le,mul_one_div_cancel hp.ne',Real.rpow_one] at hr
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hc.le _),
    ← Real.rpow_mul hc.le,mul_one_div_cancel hp.ne',Real.rpow_one] at hu
  exact ⟨hr,hu⟩

private theorem join_segment (hL : Regular L) (x : E 2) (n : ℕ) (hn : 1 ≤ n) :
    let p : ℝ := ((2*n : ℕ) : ℝ)
    ∃ B : ConvexBody (E 2), Regular B ∧
      ∀ u : Sphere 2, max (supportOnSphere L u) |⟪x,u.val⟫| ≤ supportOnSphere B u ∧
        supportOnSphere B u ≤ 2 ^ (1/p) * max (supportOnSphere L u) |⟪x,u.val⟫| := by
  intro p
  have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ 2*n by omega)
  have hp' := zero_lt_one.trans_le hp
  have hx : (0:E 2) ∈ ConvexBody.symmSegment x :=
    ⟨0,⟨by norm_num,by norm_num⟩,zero_smul _ _⟩
  let B := ConvexBody.lpMinkowskiSum (ENNReal.one_le_ofReal.mpr hp)
    L (ConvexBody.symmSegment x) (interior_subset hL.2.1) hx
  have hf (u : E 2) :
      B.innerSupportFun u = (L.innerSupportFun u ^ p + |⟪x,u⟫| ^ p) ^ (1/p) := by
    unfold B
    rw [ConvexBody.innerSupportFun_lpMinkowskiSum,Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp'.le,Convex.supportFun_eq_innerSupportFun,
      Convex.supportFun_eq_innerSupportFun,ConvexBody.innerSupportFun_symmSegment]
  have hb (u : Sphere 2) : max (supportOnSphere L u) |⟪x,u.val⟫| ≤ supportOnSphere B u ∧
        supportOnSphere B u ≤ 2 ^ (1/p) * max (supportOnSphere L u) |⟪x,u.val⟫| := by
    have hu := estimate (supportOnSphere_pos_of_hasOriginInInterior hL.2.1 u)
      (abs_nonneg ⟪x,u.val⟫) hp'
    simp only [supportOnSphere,supportFn_eq_innerSupportFun,hf]
    exact hu
  refine ⟨B,⟨?_,?_,symmetric ?_⟩,hb⟩
  · have he : B.innerSupportFun =
        fun u ↦ (L.innerSupportFun u ^ (2*n) + (⟪x,u⟫ ^ 2) ^ n) ^ (1/p) := by
      funext u
      rw [hf]
      unfold p
      rw [Real.rpow_natCast,Real.rpow_natCast,pow_mul |⟪x,u⟫|,sq_abs]
    rw [he]
    have hi : ContDiffOn ℝ ∞ (fun u ↦ ⟪x,u⟫) ({0}ᶜ : Set (E 2)) :=
      (InnerProductSpace.toDual ℝ (E 2) x).contDiff.contDiffOn
    refine ContDiffOn.rpow_const_of_ne ((hL.1.pow _).add ((hi.pow 2).pow n)) ?_
    intro u hu
    exact (add_pos_of_pos_of_nonneg (pow_pos (supp_pos hL.2.1 hu) _)
      (pow_nonneg (sq_nonneg _) _)).ne'
  · obtain ⟨a,_,ha,h⟩ := exists_bounds_supportOnSphere hL.2.1
    exact hasOriginInInterior_of_pos_lower_bound ha fun u ↦
      (h u).1.trans ((le_max_left _ _).trans (hb u).1)
  · intro u
    have h := supportFn_neg_of_symmetric hL.2.2 u
    rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at h
    rw [hf,hf,h,inner_neg_right,abs_neg]

private theorem finite (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    {s : Set (E 2)} (hf : s.Finite) (hk : s ⊆ K) (hδ : 0 < δ) :
    ∃ B : ConvexBody (E 2), Regular B ∧ s ⊆ B ∧
      ∀ u, supportOnSphere B u ≤ supportOnSphere K u + δ := by
  induction s, hf using Set.Finite.induction_on generalizing δ with
  | empty =>
    refine ⟨_,ball_regular hδ,empty_subset _,fun u ↦ ?_⟩
    rw [ball_support]
    exact le_add_of_nonneg_left (supportOnSphere_pos_of_hasOriginInInterior h0 u).le
  | @insert x s _ _ ih =>
    obtain ⟨hx,hk'⟩ := insert_subset_iff.mp hk
    obtain ⟨L,hL,hLs,hLK⟩ := ih hk' (half_pos hδ)
    obtain ⟨a,b,ha,hb⟩ := exists_bounds_supportOnSphere h0
    obtain ⟨u⟩ := sphere_nonempty (show 2 ≤ 2 from le_rfl)
    obtain ⟨n,hn,hp⟩ := power_choice
      (show 0 < b+δ/2 by linarith [(hb u).1,(hb u).2]) (half_pos hδ)
    obtain ⟨B,hB,h⟩ := join_segment hL x n hn
    refine ⟨B,hB,insert_subset_iff.mpr ⟨?_,?_⟩,fun w ↦ ?_⟩
    · exact mem_iff_forall_inner_le_supportOnSphere.mpr fun w ↦
        (le_abs_self _).trans ((le_max_right _ _).trans (h w).1)
    · have h' : L ≤ B := le_iff_supportOnSphere_le.mpr fun w ↦
        (le_max_left _ _).trans (h w).1
      exact hLs.trans h'
    · have hx' : |⟪x,w.val⟫| ≤ supportOnSphere K w := by
        refine abs_le.mpr ⟨?_,inner_le_supportFn hx _⟩
        have hnx := inner_le_supportFn (hs _ hx) w.val
        rw [inner_neg_left] at hnx
        exact neg_le.mp hnx
      have hm : max (supportOnSphere L w) |⟪x,w.val⟫| ≤ supportOnSphere K w + δ/2 :=
        max_le (hLK w) (hx'.trans (le_add_of_nonneg_right (half_pos hδ).le))
      let c := (2:ℝ) ^ (1 / ((2*n : ℕ) : ℝ))
      have hc : 1 ≤ c := Real.one_le_rpow (by norm_num) (by positivity)
      refine (h w).2.trans ((mul_le_mul_of_nonneg_left hm (zero_le_one.trans hc)).trans ?_)
      change c * (supportOnSphere K w + δ/2) ≤ _
      change c * (b+δ/2) ≤ _ at hp
      linarith only [hp,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (hb w).2)]

private theorem thicken (hL : Regular L) (hδ : 0 < δ) :
    ∃ A : ConvexBody (E 2), A.IsSmoothStrictlyConvex ∧ HasOriginInInterior A ∧
      IsOriginSymmetric A ∧ ∀ u, supportOnSphere A u = supportOnSphere L u + δ := by
  let B := ConvexBody.closedBall (0 : E 2) δ hδ.le
  have he : (L+B).innerSupportFun = fun x ↦ L.innerSupportFun x + B.innerSupportFun x :=
    funext (ConvexBody.innerSupportFun_add L B)
  have he' (u : Sphere 2) : supportOnSphere (L+B) u = supportOnSphere L u + δ := by
    change (L+B).innerSupportFun u.val = L.innerSupportFun u.val + δ
    rw [he]
    exact congrArg (L.innerSupportFun u.val + ·) (ball_support hδ.le u)
  have h2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E 2)) :=
    hL.1.of_le (by simp)
  refine ⟨L+B,⟨?_,ConvexBody.IsC2Plus.add_closedBall_of_contDiffOn h2 0 hδ⟩,
    hasOriginInInterior_of_pos_lower_bound hδ ?_,symmetric ?_,he'⟩
  · rw [he]
    exact hL.1.add (ball_smooth _)
  · intro u
    rw [he']
    exact le_add_of_nonneg_left (supportOnSphere_pos_of_hasOriginInInterior hL.2.1 u).le
  · intro u
    have hs := supportFn_neg_of_symmetric hL.2.2 u
    rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at hs
    simp only [he,hs,B,ball_eq,norm_neg]

theorem approx (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) (hδ : 0 < δ) :
    ∃ A : ConvexBody (E 2), A.IsSmoothStrictlyConvex ∧ HasOriginInInterior A ∧
      IsOriginSymmetric A ∧ dist A K ≤ δ := by
  obtain ⟨s,hk,hf,hcov⟩ := finite_cover_balls_of_compact K.isCompact (half_pos hδ)
  obtain ⟨L,hL,hLs,hLK⟩ := finite h0 hs hf hk (half_pos hδ)
  obtain ⟨A,hA,hA0,hAs,hAL⟩ := thicken hL (half_pos hδ)
  refine ⟨A,hA,hA0,hAs,dist_le_of_abs_supportOnSphere_sub_le hδ.le fun u ↦ ?_⟩
  obtain ⟨x,hx,he⟩ := exists_mem_supportFn_eq K u.val
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hy' := inner_le_supportFn (hLs hy) u.val
  have hh := real_inner_le_norm (x-y) u.val
  rw [mem_ball,dist_eq_norm] at hd
  rw [inner_sub_left,he,norm_eq_of_mem_sphere u,mul_one] at hh
  rw [hAL,abs_le]
  change supportOnSphere K u - _ ≤ _ at hh
  change _ ≤ supportOnSphere L u at hy'
  constructor <;> linarith [hLK u]

end Approx

/-- Smooth symmetric approximation in the Hausdorff metric, p. 458. -/
theorem smooth_approx (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) :
    ∃ A : ℕ → ConvexBody (E 2),
      (∀ i, (A i).IsSmoothStrictlyConvex ∧ HasOriginInInterior (A i) ∧ IsOriginSymmetric (A i)) ∧
      Tendsto A atTop (𝓝 K) := by
  choose A hA hA0 hAs hd using
    fun i : ℕ ↦ Approx.approx h0 hs (by positivity : 0 < 1 / (i+1 : ℝ))
  exact ⟨A,fun i ↦ ⟨hA i,hA0 i,hAs i⟩,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end Plane
