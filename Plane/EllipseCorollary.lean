import Plane.EllipseAxes

/-!
# Theorem 3 and Corollary 4

We construct the inner and outer ellipses in special linear coordinates.
After sending the outer ellipse to a disk, the ratio of their areas
bounds the Banach–Mazur distance.
-/

noncomputable section

open CurvatureImageIterations LpStability LpStability.Planar Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K : ConvexBody (E 2)} {m M : ℝ}

private def wedge (x v : E 2) := x 0 * v 1 - x 1 * v 0

private theorem gram_wedge (x v : E 2) : gram x v = wedge x v ^ 2 := by
  simp [gram,wedge,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fin.sum_univ_two]
  rw [Sharp.norm_sq,Sharp.norm_sq]
  ring

private def chart (x v : E 2) (c d : ℝ) : E 2 →ₗ[ℝ] E 2 :=
  Matrix.toEuclideanLin !![c * x 0,d * v 0;c * x 1,d * v 1]

private theorem chart_apply (x v : E 2) (c d : ℝ) (u : E 2) :
    chart x v c d u = (c * u 0) • x + (d * u 1) • v := by
  ext i
  fin_cases i <;>
    simp [chart,Matrix.toEuclideanLin,Matrix.toLpLin_apply,dotProduct,Fin.sum_univ_two] <;> ring

private theorem det_chart (x v : E 2) (c d : ℝ) :
    LinearMap.det (chart x v c d) = c * d * wedge x v := by
  simp [chart,wedge,Matrix.toEuclideanLin,LinearMap.det_toLpLin,Matrix.det_fin_two]
  ring

private theorem change_axes {R A D : ℝ} (ha : 0 < A) (hr : 0 < R) (hd : D ≠ 0)
    {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    A ^ 2 * (R / A * u) ^ 2 + t ^ 3 * D ^ 2 / A ^ 2 * (A / (D * R) * w) ^ 2 =
      R ^ 2 * u ^ 2 + (t ^ (3/2 : ℝ) / R) ^ 2 * w ^ 2 := by
  have he : (t ^ (3/2 : ℝ)) ^ 2 = t ^ 3 := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  rw [div_pow,he]
  field_simp

private theorem scale_outer {M : ℝ} (hM : 0 < M) :
    M ^ (3/2 : ℝ) / M ^ (3/4 : ℝ) = M ^ (3/4 : ℝ) := by
  rw [← Real.rpow_sub hM]
  norm_num

theorem ellipse_chart (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hm : 0 < m) (hM : 0 < M)
    (hd : ∀ u, m^3 ≤ density (-2) K u ∧ density (-2) K u ≤ M^3) :
    let R := M ^ (3/4 : ℝ)
    let r := m ^ (3/2 : ℝ) / R
    ∃ T : E 2 ≃ₗ[ℝ] E 2, LinearMap.det T.toLinearMap = 1 ∧
      axes R r ≤ linearImage T.toLinearMap K ∧ linearImage T.toLinearMap K ≤ axes R R := by
  intro R r
  obtain ⟨x,v,hg,hle,hv,hw⟩ := antipodal_pair hK h0
  have he := supportFn_neg_of_symmetric hs x
  rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at he
  let A := K.innerSupportFun x
  let D := wedge x v
  have ha : 0 < A := supp_pos h0 (gram_ne hg)
  have hr : 0 < R := Real.rpow_pos_of_pos hM _
  have hn : D ≠ 0 := by
    rw [gram_wedge] at hg
    exact (sq_pos_iff.mp hg)
  let F := chart x v (R/A) (A/(D*R))
  have hdet : LinearMap.det (LinearMap.adjoint F) = 1 := by
    rw [LinearMap.det_adjoint,star_trivial,det_chart]
    change R/A * (A/(D*R)) * D = 1
    field_simp
  let T := LinearMap.equivOfDetNeZero _ (hdet.trans_ne one_ne_zero)
  have ht := hasOriginInInterior_linearImage (A := T) h0
  have hbound (u : Sphere 2) :
      supportOnSphere (axes R r) u ≤ supportOnSphere (linearImage T.toLinearMap K) u ∧
      supportOnSphere (linearImage T.toLinearMap K) u ≤ supportOnSphere (axes R R) u := by
    have hh := (ellipse_pair hK h0 (pow_pos hm 3) ((hd u).1.trans (hd u).2) hd hg hle hv hw).2
      (R/A * u.val 0) (A/(D*R) * u.val 1)
    have hF : K.innerSupportFun ((R/A * u.val 0) • x + (A/(D*R) * u.val 1) • v) =
        supportOnSphere (linearImage T.toLinearMap K) u := by
      change _ = supportFn (linearImage (LinearMap.adjoint F) K) u.val
      rw [support_adjoint,supportFn_eq_innerSupportFun,chart_apply]
    rw [he,hF,gram_wedge,change_axes ha hr hn hm,change_axes ha hr hn hM,scale_outer hM,
      ← support_axes_sq,← support_axes_sq] at hh
    have hp := supportOnSphere_pos_of_hasOriginInInterior ht u
    have hp' : 0 ≤ supportOnSphere (axes R R) u := by rw [support_axes]; positivity
    exact ⟨le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp.le hh.1,
      le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp' hh.2⟩
  exact ⟨T,hdet,le_iff_supportOnSphere_le.mpr fun u ↦ (hbound u).1,
    le_iff_supportOnSphere_le.mpr fun u ↦ (hbound u).2⟩

private theorem affine_cube (hK : K.IsSmoothStrictlyConvex)
    (_h0 : HasOriginInInterior K) (u : Sphere 2) :
    (supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ)) ^ 3 =
      density (-2) K u := by
  have hf : 0 < curvatureFn le_rfl hK.isC2Plus u :=
    inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)
  rw [density,show (1:ℝ) - -2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    mul_pow,show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hf.le (by decide : (3:ℕ) ≠ 0)]
  rfl

private theorem pullback_ellipse {I : ConvexBody (E 2)}
    (hi : IsEllipse I) (T : E 2 ≃ₗ[ℝ] E 2) :
    IsEllipse (linearImage T.symm.toLinearMap I) := by
  obtain ⟨A,rfl⟩ := hi
  refine ⟨A.trans T.symm,?_⟩
  exact (linearImage_comp T.symm.toLinearMap A.toLinearMap _).symm

private theorem area_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (he : a * b = m ^ (3/2 : ℝ)) :
    (vol (axes a b) / Real.pi) ^ (2/3 : ℝ) = m := by
  rw [area_axes ha hb,mul_div_cancel_right₀ _ Real.pi_pos.ne',he,← Real.rpow_mul hm.le]
  norm_num

/-- The two comparison ellipses of Theorem 3. In the coordinates
supplied by the last assertion the outer ellipse is a disk. -/
theorem theorem_three (hK : K.IsSmoothStrictlyConvex) (hs : IsOriginSymmetric K)
    (hm : 0 < m) (hM : 0 < M)
    (h : ∀ u, m ≤ supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ∧
      supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ≤ M) :
    ∃ I O : ConvexBody (E 2), IsEllipse I ∧ IsEllipse O ∧ I ≤ K ∧ K ≤ O ∧
      (vol I / Real.pi) ^ (2/3 : ℝ) = m ∧ (vol O / Real.pi) ^ (2/3 : ℝ) = M ∧
      ∃ (T : E 2 ≃ₗ[ℝ] E 2) (R r : ℝ), LinearMap.det T.toLinearMap = 1 ∧ 0 < r ∧ r ≤ R ∧
        linearImage T.toLinearMap I = axes R r ∧ linearImage T.toLinearMap O = axes R R := by
  have h0 := hasOriginInInterior_of_symmetric hs
    (hK.isC2Plus.interior_nonempty (by simp [E]))
  have hd (u : Sphere 2) : m^3 ≤ density (-2) K u ∧ density (-2) K u ≤ M^3 := by
    rw [← affine_cube hK h0]
    exact ⟨pow_le_pow_left₀ hm.le (h u).1 _,pow_le_pow_left₀ (hm.le.trans (h u).1) (h u).2 _⟩
  obtain ⟨T,ht,hi,ho⟩ := ellipse_chart hK h0 hs hm hM hd
  let R := M ^ (3/4 : ℝ)
  let r := m ^ (3/2 : ℝ) / R
  let I := linearImage T.symm.toLinearMap (axes R r)
  let O := linearImage T.symm.toLinearMap (axes R R)
  have hi' : linearImage T.toLinearMap I = axes R r := by
    unfold I
    rw [← linearImage_comp,T.comp_symm,linearImage_id]
  have ho' : linearImage T.toLinearMap O = axes R R := by
    unfold O
    rw [← linearImage_comp,T.comp_symm,linearImage_id]
  have hR : 0 < R := Real.rpow_pos_of_pos hM _
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hm _) hR
  have hRR : R*R = M ^ (3/2 : ℝ) := by
    unfold R
    rw [← Real.rpow_add hM]
    norm_num
  have hRr : R*r = m ^ (3/2 : ℝ) := mul_div_cancel₀ _ hR.ne'
  have hrR : r ≤ R := by
    obtain ⟨u⟩ := sphere_nonempty (show 2 ≤ 2 from le_rfl)
    apply le_of_mul_le_mul_left _ hR
    rw [hRr,hRR]
    exact Real.rpow_le_rpow hm.le ((h u).1.trans (h u).2) (by norm_num)
  refine ⟨I,O,pullback_ellipse (ellipse_axes hR hr) T,pullback_ellipse (ellipse_axes hR hR) T,
    ?_,?_,?_,?_,T,R,r,ht,hr,hrR,hi',ho'⟩
  · have hh : I ≤ linearImage T.symm.toLinearMap (linearImage T.toLinearMap K) :=
      Set.image_mono hi
    rwa [← linearImage_comp,T.symm_comp,linearImage_id] at hh
  · have hh : linearImage T.symm.toLinearMap (linearImage T.toLinearMap K) ≤ O :=
      Set.image_mono ho
    rwa [← linearImage_comp,T.symm_comp,linearImage_id] at hh
  · rw [← vol_linearImage_of_det_eq_one ht I,hi']
    exact area_power hR hr hm hRr
  · rw [← vol_linearImage_of_det_eq_one ht O,ho']
    exact area_power hR hR hM hRR

/-- With the outer ellipse a disk, the area ratio dilates the
inner ellipse to contain the outer one. -/
theorem disk_in_dilated_ellipse {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    R • unitBall 2 ≤ (vol (axes R R) / vol (axes R r)) • axes R r := by
  have hR := hr.trans_le hrR
  have hq : vol (axes R R) / vol (axes R r) = R/r := by
    rw [area_axes hR hR,area_axes hR hr]
    have hπ := Real.pi_pos
    field_simp
  rw [hq]
  refine le_iff_supportOnSphere_le.mpr fun u ↦ ?_
  rw [supportOnSphere_smul_body _ hR.le,supportOnSphere_unitBall,mul_one,
    supportOnSphere_smul_body _ (div_pos hR hr).le]
  exact (div_mul_cancel₀ _ hr.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (axes_support_lower hr hrR u) (div_pos hR hr).le)

/-- The special linear map sends the outer ellipse to a disk and
preserves the ratio of the two areas. -/
private theorem distance_by_area {I O : ConvexBody (E 2)} (hi : I ≤ K) (ho : K ≤ O)
    {T : E 2 ≃ₗ[ℝ] E 2} {R r : ℝ} (ht : LinearMap.det T.toLinearMap = 1)
    (hr : 0 < r) (hrR : r ≤ R) (hi' : linearImage T.toLinearMap I = axes R r)
    (ho' : linearImage T.toLinearMap O = axes R R) :
    BanachMazur K (unitBall 2) ≤ vol O / vol I := by
  let L := linearImage T.toLinearMap K
  have hR := hr.trans_le hrR
  have hu : L ≤ R • unitBall 2 := by
    rw [← axes_disk hR,← ho']
    exact Set.image_mono ho
  have hl : axes R r ≤ L := hi' ▸ (show linearImage T.toLinearMap I ≤ L from Set.image_mono hi)
  have hc : R • unitBall 2 ≤ (vol O / vol I) • L := by
    rw [← vol_linearImage_of_det_eq_one ht I,← vol_linearImage_of_det_eq_one ht O,hi',ho']
    refine (disk_in_dilated_ellipse hr hrR).trans ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hl hx,rfl⟩
  have hv : 0 < vol I := by
    rw [← vol_linearImage_of_det_eq_one ht I,hi',area_axes hR hr]
    exact mul_pos (mul_pos hR hr) Real.pi_pos
  let A : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.smulOfUnit (Units.mk0 R hR.ne')
  rw [← banachMazur_linearImage T]
  apply IsFactor.bound
  refine ⟨(one_le_div hv).mpr (vol_mono (hi.trans ho)),A,0,0,?_⟩
  rw [neg_zero,translate_zero,translate_zero]
  exact ⟨hu,hc⟩

/-- Corollary 4, pp. 454–455. -/
theorem corollary_four (hK : K.IsSmoothStrictlyConvex) (hs : IsOriginSymmetric K)
    (hm : 0 < m) (hM : 0 < M)
    (h : ∀ u, m ≤ supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ∧
      supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ≤ M) :
    (vol K = Real.pi → m ≤ 1 ∧ 1 ≤ M) ∧
      BanachMazur K (unitBall 2) ≤ (M / m) ^ (3 / 2 : ℝ) := by
  obtain ⟨I,O,_,_,hi,ho,hm',hM',T,R,r,ht,hr,hrR,hi',ho'⟩ := theorem_three hK hs hm hM h
  have hπ := Real.pi_pos
  have hvi := vol_nonneg I
  have hvo := vol_nonneg O
  constructor
  · intro hV
    have hu := Real.rpow_le_rpow (div_nonneg hvi hπ.le)
      (div_le_div_of_nonneg_right (vol_mono hi) hπ.le) (by norm_num : (0:ℝ) ≤ 2/3)
    have hl := Real.rpow_le_rpow (div_nonneg (vol_nonneg K) hπ.le)
      (div_le_div_of_nonneg_right (vol_mono ho) hπ.le) (by norm_num : (0:ℝ) ≤ 2/3)
    rw [hm',hV,div_self hπ.ne',Real.one_rpow] at hu
    rw [hM',hV,div_self hπ.ne',Real.one_rpow] at hl
    exact ⟨hu,hl⟩
  refine (distance_by_area hi ho ht hr hrR hi' ho').trans_eq ?_
  rw [← hm',← hM',← Real.div_rpow (div_nonneg hvo hπ.le) (div_nonneg hvi hπ.le),
    div_div_div_cancel_right₀ hπ.ne',← Real.rpow_mul (div_nonneg hvo hvi)]
  norm_num

end Plane
