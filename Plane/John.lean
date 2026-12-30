import LpStability.PlanarSandwich
import LpStability.PlanarSymmetric
import LpStability.AffineCenter

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


private theorem centered_john (hs : IsOriginSymmetric K) (h0 : HasOriginInInterior K) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, Convex.IsAffineJohnPosition (linearImage T.toLinearMap K : Set (E 2)) := by
  obtain ⟨e,he⟩ := Convex.exists_affineEquiv_isAffineJohnPosition K.isCompact ⟨0,h0⟩
  let L := linearImage e.linear.toLinearMap K
  have hh (z : E 2) : e z = e.linear z + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 z
  have hi {x : E 2} (hx : x ∈ closedBall (0 : E 2) 1) : x - e 0 ∈ L := by
    obtain ⟨z,hz,rfl⟩ := he.1 hx
    exact ⟨z,hz,by rw [hh,add_sub_cancel_right]; rfl⟩
  refine ⟨e.linear,?_,?_⟩
  · intro x hx
    have hm := Planar.symmetric_image hs e.linear _ (hi (x := -x)
      (by simpa only [mem_closedBall_zero_iff, norm_neg] using hx))
    have hz := L.convex (hi hx) hm (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert hz using 1
    module
  · intro S v hv
    apply he.2 S (v + e 0)
    intro x hx
    obtain ⟨z,hz,heq⟩ := hv hx
    refine ⟨z,hz,?_⟩
    change e.linear z = S x + v at heq
    rw [hh,heq,add_assoc]

private theorem john_outer (hs : IsOriginSymmetric K)
    (hj : Convex.IsAffineJohnPosition (K : Set (E 2))) :
    (K : Set (E 2)) ⊆ closedBall 0 (Real.sqrt 2) := by
  obtain ⟨m,u,c,hu,hc,hcs,hid,_⟩ :=
    hj.exists_sum_rankOne_eq_id_and_sum_eq_zero K.convex K.isCompact
  intro x hx
  rw [mem_closedBall_zero_iff,Real.le_sqrt (norm_nonneg _) (by norm_num)]
  have he := congrArg (fun A : E 2 →L[ℝ] E 2 ↦ ⟪x,A x⟫) hid
  simp only [_root_.sum_apply,_root_.smul_apply,InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply,inner_sum,inner_smul_right,real_inner_self_eq_norm_sq] at he
  rw [← he]
  refine (Finset.sum_le_sum (g := fun i ↦ c i) ?_).trans_eq ?_
  · intro i _
    have hl := (hu i).2 (-x) (hs x hx)
    rw [inner_neg_left] at hl
    have hr := (hu i).2 x hx
    rw [real_inner_comm x (u i)]
    exact mul_le_of_le_one_right (hc i).le (by nlinarith)
  · simpa only [E,finrank_euclideanSpace_fin,Nat.cast_ofNat] using hcs

/-- John's normalization (3.1). -/
theorem john_position (hs : IsOriginSymmetric K) (h0 : HasOriginInInterior K) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, ∀ u, 1 ≤ supportOnSphere (linearImage T.toLinearMap K) u ∧
      supportOnSphere (linearImage T.toLinearMap K) u ≤ Real.sqrt 2 := by
  obtain ⟨T,hT⟩ := centered_john hs h0
  have hh : unitBall 2 ≤ linearImage T.toLinearMap K := hT.1
  refine ⟨T,fun u ↦ ⟨?_,?_⟩⟩
  · simpa only [supportOnSphere_unitBall] using le_iff_supportOnSphere_le.mp hh u
  · exact (subset_closedBall_iff_supportOnSphere_le (Real.sqrt_nonneg _)).mp
      (john_outer (Planar.symmetric_image hs T) hT) u

end Plane
