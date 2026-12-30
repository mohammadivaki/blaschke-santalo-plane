import Plane.ImageGeneral
import Plane.SteinerMeyer

/-!
# The theorem of Meyer and Pajor [18] on p. 458

Reflection in the hyperplane fixes the Santaló point of the symmetral.
To compare the two polar volumes we translate the original body by its
Santaló point. Steiner symmetrization then translates the symmetral by
the orthogonal projection of that point.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology
open CurvatureImageIterations LpStability EuclideanGeometry

namespace Plane

open private santalo_volume_product_le_steiner from
  CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo

variable {n : ℕ} {K : ConvexBody (E n)} {s t u : E n}

private theorem center_minimum (hn : 2 ≤ n) (h : IsCenter (-(n:ℝ)) K s) :
    ∀ x ∈ K, negEnergy (-(n:ℝ)) (PosContSphere.one n) K s ≤
      negEnergy (-(n:ℝ)) (PosContSphere.one n) K x := by
  obtain ⟨y,hy,hm,hc⟩ := exists_entropyPoint_anisotropic hn (p := -(n:ℝ)) (by linarith)
    (PosContSphere.one n) (M := K) ⟨s,h.1⟩
  have he : s = y := h.unique ⟨hy,hc⟩ (by
    have : 0 ≤ (n:ℝ) := by positivity
    linarith)
  rwa [he]

private theorem centered_polar_comparison (hn : 2 ≤ n) (hK : HasOriginInInterior K)
    (hu : ‖u‖ = 1) (hs : IsCenter (-(n:ℝ)) K s)
    (ht : IsCenter (-(n:ℝ)) (K.steinerSymmetral u) t) :
    vol (polarBody (translate K (-s)) (hasOriginInInterior_translate_neg hs.1)) ≤
      vol (polarBody (translate (K.steinerSymmetral u) (-t))
        (hasOriginInInterior_translate_neg ht.1)) := by
  have h := santalo_volume_product_le_steiner hn hK hu hs.1 (center_minimum hn hs)
    ht.1 (center_minimum hn ht)
  rw [show vol (K.steinerSymmetral u) = vol K from ConvexBody.volume_steinerSymmetral u K] at h
  exact le_of_mul_le_mul_left h (vol_pos_of_hasOriginInInterior hK)

private theorem symmetral_center (hn : 2 ≤ n)
    (ht : IsSantaloPoint (K.steinerSymmetral u) t) : ⟪u,t⟫ = 0 := by
  let L := K.steinerSymmetral u
  let R := orthReflection u
  have he : linearImage R.toLinearEquiv.toLinearMap L = L :=
    ConvexBody.ext (ConvexBody.orthReflection_image_steinerSymmetral u K)
  have hc : IsSantaloPoint (linearImage R.toLinearEquiv.toLinearMap L) (R t) :=
    santalo_linear hn ht R.toLinearEquiv
  rw [he] at hc
  have hfix : orthReflection u t = t := (exists_unique_santalo (K := L) hn
    ⟨t,((santalo_iff hn).mp ht).1⟩).unique hc ht
  have h := inner_orthReflection_self_right u t
  rw [hfix] at h
  linarith

private theorem shifted_center (hs : IsCenter (-(n:ℝ)) K s) (z : E n) :
    IsCenter (-(n:ℝ)) (translate K (-z)) (s-z) := by
  have he : translate (translate K (-z)) (-(s-z)) = translate K (-s) := by
    rw [translate_translate, show -z + -(s-z) = -s by abel]
  constructor
  · apply mem_interior_of_hasOriginInInterior_translate_neg
    rw [he]
    exact hasOriginInInterior_translate_neg hs.1
  · rw [he]
    exact hs.2

private theorem polar_congr {L : ConvexBody (E n)} {hK : HasOriginInInterior K}
    {hL : HasOriginInInterior L} (he : K = L) :
    vol (polarBody K hK) = vol (polarBody L hL) := by
  subst L
  rfl

/-- Meyer–Pajor [18], for the hyperplane perpendicular to u. -/
theorem meyer_pajor_general (hn : 2 ≤ n) (hu : ‖u‖ = 1)
    (hs : IsSantaloPoint K s) (ht : IsSantaloPoint (K.steinerSymmetral u) t) :
    ⟪u,t⟫ = 0 ∧
    vol (polarBody (translate K (-s)) (hasOriginInInterior_translate_neg
      ((santalo_iff hn).mp hs).1)) ≤
      vol (polarBody (translate (K.steinerSymmetral u) (-t))
        (hasOriginInInterior_translate_neg ((santalo_iff hn).mp ht).1)) := by
  refine ⟨symmetral_center hn ht,?_⟩
  let z := orthComplProj u s
  have he : (translate K (-s)).steinerSymmetral u = translate (K.steinerSymmetral u) (-z) := by
    have hh := steinerSymmetral_translate_orth_add_smul (K := K) hu
      (inner_orthComplProj_right u s) ⟪u,s⟫
    have hp : orthComplProj u s + ⟪u,s⟫ • u = s := by
      rw [orthComplProj_apply_of_norm_eq_one hu,sub_add_cancel]
    rw [hp] at hh
    exact hh
  have hc := (santalo_iff hn).mp hs
  have h0 := hasOriginInInterior_translate_neg hc.1
  have ha : IsCenter (-(n:ℝ)) (translate K (-s)) 0 :=
    ⟨h0,by rw [neg_zero,CurvatureImageIterations.translate_zero]; exact hc.2⟩
  have hb : IsCenter (-(n:ℝ)) ((translate K (-s)).steinerSymmetral u) (t-z) := by
    rw [he]
    exact shifted_center ((santalo_iff hn).mp ht) z
  have h := centered_polar_comparison hn h0 hu ha hb
  refine le_trans (polar_congr ?_).le (h.trans (polar_congr ?_).le)
  · rw [neg_zero,CurvatureImageIterations.translate_zero]
  · rw [he,CurvatureImageIterations.translate_translate,show -z + -(t-z) = -t by abel]

end Plane
