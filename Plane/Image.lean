import Plane.ImageRegular

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory
open LpStability CurvatureImageIterations

namespace Plane

/-- The smooth curvature image of a symmetric planar body, with (2.2),
the mixed-area identity, volume monotonicity and (2.3). -/
theorem exists_image {K : ConvexBody (E 2)}
    (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) :
    ∃ L : ConvexBody (E 2), ∃ hL : L.IsSmoothStrictlyConvex, HasOriginInInterior L ∧
      IsOriginSymmetric L ∧
      (∀ u, curvatureFn le_rfl hL.isC2Plus u = (vol K / vol (polarBody K h0)) /
        (supportOnSphere K u)^3) ∧
      ConvexBody.mixedQuermassintegral 0 L K = vol K ∧ vol L ≤ vol K ∧
      vol K * vol (polarBody K h0) ≤ Real.pi^2 * (vol L / vol K) := by
  obtain ⟨L,hL,hLs,hf,hv⟩ := image_exists le_rfl h0
    (satisfiesCentroidCond_of_even_symmetric _ (fun _ ↦ rfl) hs)
  obtain ⟨hsm,hg⟩ := remark_2 hK h0 hL hf
  refine ⟨L,hsm,hL,hLs hs,?_,mixed_image le_rfl h0 hf,hv,?_⟩
  · intro u
    change (L.gaussCurvature u)⁻¹ = _
    rw [hg,inv_inv]
  · simpa only [Planar.disk_area,show 2 - 1 = (1:ℕ) by decide,pow_one] using eq_2_3 le_rfl h0 hL hf

end Plane
