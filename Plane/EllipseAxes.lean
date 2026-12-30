import LpStability.PlanarEllipse
import LpStability.PlanarAttainment
import LpStability.SharpEllipse

/-!
# Ellipses in special linear coordinates

The comparison ellipses have one common semiaxis. We choose coordinates
of determinant one in which the outer ellipse is a disk.
-/

noncomputable section

open CurvatureImageIterations LpStability LpStability.Planar Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K : ConvexBody (E 2)} {m M : ℝ}


/-- An origin-centred ellipse. -/
def IsEllipse (I : ConvexBody (E 2)) : Prop :=
  ∃ A : E 2 ≃ₗ[ℝ] E 2, I = linearImage A.toLinearMap (unitBall 2)

def axes (a b : ℝ) : ConvexBody (E 2) :=
  linearImage (LinearMap.adjoint (Sharp.diagonal a b)) (unitBall 2)

theorem support_adjoint (A : E 2 →ₗ[ℝ] E 2) (u : E 2) :
    supportFn (linearImage (LinearMap.adjoint A) K) u = supportFn K (A u) := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro _ ⟨y,hy,rfl⟩
    rw [LinearMap.adjoint_inner_left]
    exact inner_le_supportFn hy _
  · obtain ⟨y,hy,he⟩ := exists_mem_supportFn_eq K (A u)
    have h := inner_le_supportFn
      (K := linearImage (LinearMap.adjoint A) K)
      (x := LinearMap.adjoint A y) ⟨y,hy,rfl⟩ u
    rwa [LinearMap.adjoint_inner_left,he] at h

theorem support_axes (a b : ℝ) (u : Sphere 2) :
    supportOnSphere (axes a b) u = ‖Sharp.diagonal a b u.val‖ := by
  rw [axes,supportOnSphere,support_adjoint,supportFn_unitBall]

theorem support_axes_sq (a b : ℝ) (u : Sphere 2) :
    supportOnSphere (axes a b) u ^ 2 = a^2 * u.val 0 ^ 2 + b^2 * u.val 1 ^ 2 := by
  rw [support_axes,Sharp.norm_sq,Sharp.diag₀,Sharp.diag₁,mul_pow,mul_pow]

theorem ellipse_axes {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsEllipse (axes a b) := by
  have hd : LinearMap.det (LinearMap.adjoint (Sharp.diagonal a b)) ≠ 0 := by
    rw [LinearMap.det_adjoint,star_trivial,Sharp.det_diag]
    exact (mul_pos ha hb).ne'
  exact ⟨LinearMap.equivOfDetNeZero _ hd,rfl⟩

theorem area_axes {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : vol (axes a b) = a*b*Real.pi := by
  rw [axes,vol_linearImage,LinearMap.det_adjoint,star_trivial,Sharp.det_diag,
    abs_of_pos (mul_pos ha hb),disk_area]

private theorem coord_sq (u : Sphere 2) : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := by
  rw [← Sharp.norm_sq,norm_eq_of_mem_sphere u,one_pow]

theorem axes_disk {a : ℝ} (ha : 0 < a) : axes a a = a • unitBall 2 := by
  have h (u : Sphere 2) : supportOnSphere (axes a a) u = supportOnSphere (a • unitBall 2) u := by
    rw [supportOnSphere_smul_body _ ha.le,supportOnSphere_unitBall,mul_one]
    have h1 := support_axes_sq a a u
    rw [← mul_add,coord_sq,mul_one] at h1
    have h2 : 0 ≤ supportOnSphere (axes a a) u := by rw [support_axes]; positivity
    nlinarith
  exact le_antisymm (le_iff_supportOnSphere_le.mpr (fun u ↦ (h u).le))
    (le_iff_supportOnSphere_le.mpr (fun u ↦ (h u).ge))

theorem axes_support_lower {a b : ℝ} (hb : 0 < b) (h : b ≤ a) (u : Sphere 2) :
    b ≤ supportOnSphere (axes a b) u := by
  have h1 : b^2 ≤ supportOnSphere (axes a b) u ^ 2 := by
    rw [support_axes_sq]
    calc
      _ = b^2 * u.val 0 ^ 2 + b^2 * u.val 1 ^ 2 := by rw [← mul_add,coord_sq,mul_one]
      _ ≤ _ := by gcongr
  have h2 : 0 ≤ supportOnSphere (axes a b) u := by rw [support_axes]; positivity
  nlinarith

end Plane
