import CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo
import LpStability.PlanarNormalize

/-!
# Monotonicity under a single Steiner symmetrization

The proof of Meyer–Pajor in the *Iterations of curvature images* project
is the intermediate lemma used there to prove the Blaschke–Santaló
inequality. We apply that lemma at the minimizing translations and express
the conclusion as a bound valid at every interior pole.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open CurvatureImageIterations LpStability Set Metric Filter MeasureTheory

namespace Plane

open private santalo_volume_product_le_steiner from
  CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo

variable {K : ConvexBody (E 2)} {u : E 2}

private theorem min_polar {x y : E 2}
    (hx : x ∈ interior (K : Set (E 2))) (hy : y ∈ interior (K : Set (E 2)))
    (hmin : negEnergy (-((2:ℕ):ℝ)) (PosContSphere.one 2) K x ≤
      negEnergy (-((2:ℕ):ℝ)) (PosContSphere.one 2) K y) :
    vol (polarBody (translate K (-x)) (hasOriginInInterior_translate_neg hx)) ≤
      vol (polarBody (translate K (-y)) (hasOriginInInterior_translate_neg hy)) := by
  rw [negEnergy_eq_ofReal_integral _ hx,negEnergy_eq_ofReal_integral _ hy] at hmin
  simp only [PosContSphere.one_apply,div_one,supportOnSphere_sub_inner_eq_translate] at hmin
  have hn := hasOriginInInterior_translate_neg hy
  have hnn : 0 ≤ ∫ v : Sphere 2,
      (supportOnSphere (translate K (-y)) v) ^ (-((2:ℕ):ℝ)) ∂sphereMeasure 2 :=
    integral_nonneg fun v ↦ Real.rpow_nonneg
      (supportOnSphere_pos_of_hasOriginInInterior hn v).le _
  rw [vol_polarBody (by decide : 0 < 2),vol_polarBody (by decide : 0 < 2)]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hnn).mp hmin) (by positivity)

/-- Meyer–Pajor [18] in the form needed on p. 458. -/
theorem meyer_pajor (hK : HasOriginInInterior K) (hu : ‖u‖ = 1) {b : ℝ}
    (hb : Planar.ProductBound K b) : Planar.ProductBound (K.steinerSymmetral u) b := by
  let L := K.steinerSymmetral u
  have hL : HasOriginInInterior L := zero_mem_interior_steinerSymmetral hK u
  obtain ⟨x,hx,hxmin,_⟩ :=
    exists_entropyPoint_anisotropic le_rfl (p := -((2:ℕ):ℝ)) (by linarith)
      (PosContSphere.one 2) (M := K) ⟨0,hK⟩
  obtain ⟨y,hy,hymin,_⟩ :=
    exists_entropyPoint_anisotropic le_rfl (p := -((2:ℕ):ℝ)) (by linarith)
      (PosContSphere.one 2) (M := L) ⟨0,hL⟩
  have h := santalo_volume_product_le_steiner le_rfl hK hu hx hxmin hy hymin
  intro z hz
  obtain ⟨w,rfl⟩ : ∃ w : E 2, z = -w := ⟨-z,(neg_neg z).symm⟩
  have hw : w ∈ interior (L : Set (E 2)) := mem_interior_of_hasOriginInInterior_translate_neg hz
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (min_polar hy hw (hymin _ (interior_subset hw))) (vol_nonneg L))
  have hx0 := hasOriginInInterior_translate_neg hx
  refine (hb (-x) hx0).trans ?_
  change vol (translate K (-x)) * vol (polarBody _ hx0) / vol (unitBall 2)^2 ≤
    vol (translate L (-w)) * vol (polarBody _ hz) / vol (unitBall 2)^2
  rw [vol_translate,vol_translate]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

end Plane
