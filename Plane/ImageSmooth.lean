import Plane.Regularity
import Plane.ImageGeneral

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory
open LpStability CurvatureImageIterations

namespace Plane

/-- Remark 2 for the centroid-normalized image of a smooth convex body
with arbitrary Santaló point. -/
theorem Λ_smooth {n : ℕ} (hn : 2 ≤ n) {K : ConvexBody (E n)} {s : E n}
    (hK : K.IsSmoothStrictlyConvex) (hs : IsSantaloPoint K s) :
    (Λ hn K hs).IsSmoothStrictlyConvex := by
  obtain ⟨hl,_,hf⟩ := Λ_spec hn hs
  have hk : (translate K (-s)).IsSmoothStrictlyConvex := by
    rw [translate_eq_vadd]
    exact hK.vadd _
  exact (remark_two hn hk (hasOriginInInterior_translate_neg ((santalo_iff hn).mp hs).1) hl hf).1

end Plane
