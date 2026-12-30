import Plane.Groemer
import Plane.Distance

/-!
# Comparing a body with its central symmetral

Write D = (K − K)/2. Since V(K,D) = V(D), the relative Bonnesen
inequality at the inradius a gives V(D)(1−a)² ≤ V(D)−V(K).
If x + aD ⊆ K, then K − x ⊆ (2−a)D with the same center.
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open ConvexBody (relativeInradius mixedQuermassintegral)

def difference (K : ConvexBody (E 2)) := (1/2 : ℝ) • (K + (-1 : ℝ) • K)

theorem mem_difference {x y : E 2} (hx : x ∈ K) (hy : y ∈ K) :
    (1/2 : ℝ) • (x-y) ∈ difference K := by
  refine ⟨x + (-1:ℝ) • y,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
  rw [neg_one_smul,sub_eq_add_neg]

theorem difference_symm (K : ConvexBody (E 2)) : IsOriginSymmetric (difference K) := by
  rintro _ ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  change -((1/2:ℝ) • (x + (-1:ℝ) • y)) ∈ difference K
  rw [neg_one_smul,← smul_neg,← sub_eq_add_neg,neg_sub]
  exact mem_difference hy hx

theorem difference_interior (h0 : HasOriginInInterior K) : HasOriginInInterior (difference K) := by
  have hh : (1/2:ℝ) • K ≤ difference K := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using mem_difference hx (show (0 : E 2) ∈ K from interior_subset h0)
  exact interior_mono (show ((1/2:ℝ) • K : ConvexBody (E 2)) ≤ difference K from hh)
    (hasOriginInInterior_smul (by norm_num : (0:ℝ) < 1/2) h0)

theorem difference_mixed (K : ConvexBody (E 2)) :
    mixedQuermassintegral 0 K (difference K) = vol (difference K) := by
  have hv : vol ((-1 : ℝ) • K) = vol K := by rw [vol_smul]; norm_num
  have he : mixedQuermassintegral 0 K K = vol K := by
    rw [ConvexBody.mixedQuermassintegral_self,vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2)]
  unfold difference
  rw [ConvexBody.mixedQuermassintegral_smul_right (by decide : 0 < 2) (by norm_num : (0:ℝ) ≤ 1/2),
    ConvexBody.mixedQuermassintegral_add_right (by decide : 0 < 2),he,
    vol_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mixed_area,hv]
  ring

theorem difference_inradius (h0 : HasOriginInInterior K) :
    vol (difference K) * (1 - relativeInradius K (difference K))^2 ≤
      vol (difference K) - vol K := by
  have hD := difference_interior h0
  have hc := bonnesen h0 hD le_rfl (ConvexBody.relativeInradius_le_relativeOutradius
    (K := K) (L := difference K) ⟨0,h0⟩ ⟨0,hD⟩)
  rw [difference_mixed] at hc
  linarith only [hc]

theorem difference_vol (h0 : HasOriginInInterior K) : vol K ≤ vol (difference K) :=
  sub_nonneg.mp ((mul_nonneg (vol_nonneg _) (sq_nonneg _)).trans (difference_inradius h0))

private theorem common_center (h0 : HasOriginInInterior K) :
    let D := difference K
    let a := relativeInradius K D
    a ≤ 1 ∧ ∃ x : E 2, a • D ≤ translate K (-x) ∧ translate K (-x) ≤ (2-a) • D := by
  intro D a
  have hD : HasOriginInInterior D := difference_interior h0
  have ha : 0 < a := ConvexBody.relativeInradius_pos ⟨0,h0⟩ ⟨0,hD⟩
  obtain ⟨x,hx⟩ := ConvexBody.exists_vadd_smul_le_of_relativeInradius
    (K := K) (L := D) ⟨0,h0⟩ ⟨0,hD⟩
  have hsub {v : E 2} (hv : v ∈ a • D) : x + v ∈ K :=
    hx (Set.mem_vadd_set.mpr ⟨v,hv,rfl⟩)
  have hi : a • D ≤ translate K (-x) := by
    intro v hv
    exact ⟨x+v,hsub hv,by abel_nf⟩
  have hu : a ≤ 1 := by
    have hh := vol_mono hi
    rw [vol_translate,vol_smul_of_nonneg ha.le] at hh
    have hh' : a^2 * vol D ≤ vol D := hh.trans (difference_vol h0)
    have hsq : a^2 ≤ 1 :=
      le_of_mul_le_mul_right (by rwa [one_mul]) (vol_pos_of_hasOriginInInterior hD)
    nlinarith
  refine ⟨hu,x,hi,?_⟩
  have hadd : translate K (-x) + a • D ≤ (2:ℝ) • D := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,w,hw,rfl⟩
    have hw' := hsub (symmetric_scale (difference_symm K) a w hw)
    exact ⟨_,mem_difference hz hw',by dsimp only; rw [smul_smul]; norm_num; abel⟩
  refine le_iff_supportOnSphere_le.mpr fun u ↦ ?_
  have h := le_iff_supportOnSphere_le.mp hadd u
  rw [show supportOnSphere (translate K (-x) + a • D) u =
    supportOnSphere (translate K (-x)) u + supportOnSphere (a • D) u from
    ConvexBody.innerSupportFun_add _ _ _] at h
  rw [supportOnSphere_smul_body _ ha.le,supportOnSphere_smul_body _ (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [supportOnSphere_smul_body _ (by linarith : 0 ≤ 2-a)]
  linarith

theorem difference_distance (h0 : HasOriginInInterior K) :
    let D := difference K
    let a := relativeInradius K D
    BanachMazur K (unitBall 2) ≤ (2-a)/a * BanachMazur D (unitBall 2) := by
  intro D a
  have hD : HasOriginInInterior D := difference_interior h0
  have ha : 0 < a := ConvexBody.relativeInradius_pos ⟨0,h0⟩ ⟨0,hD⟩
  obtain ⟨hu,x,hi,ho⟩ := common_center h0
  change a ≤ 1 at hu
  let T : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.smulOfUnit (Units.mk0 (2-a) (by linarith : 2-a ≠ 0))
  have he : linearImage T.toLinearMap D = (2-a) • D := by ext; rfl
  rw [← Planar.bm_translate K (-x)]
  refine compose_bound hD (difference_symm K) ((one_le_div ha).mpr (by linarith)) T
    (by rw [he]; exact ho) ?_
  rw [he]
  have h := scale_mono ((2-a)/a) hi
  rw [smul_smul,div_mul_cancel₀ _ ha.ne'] at h
  exact h

end Plane
