import LpStability.BanachAttainment
import LpStability.PlanarAttainment
import Plane.SteinerMeyer

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff
open CurvatureImageIterations LpStability Set Metric Filter MeasureTheory

namespace Plane

variable {K D : ConvexBody (E 2)}

namespace Steiner

open EuclideanGeometry

local instance : Fact (Module.finrank ℝ (E 2) = 2) := ⟨by simp⟩

def orient := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
local notation "ω" => orient.areaForm
local notation "J" => orient.rightAngleRotation

/-- Two successive perpendicular Steiner symmetrizations. -/
def double (K : ConvexBody (E 2)) (u : E 2) :=
  (K.steinerSymmetral u).steinerSymmetral (J u)

variable {u v x y : E 2}

private theorem rot_unit (hu : ‖u‖ = 1) : ‖J u‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans hu

private theorem unit_ne (hu : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hu]; norm_num)

private theorem reflect (hu : ‖u‖ = 1) (z : E 2) :
    orthReflection u z = -orthReflection (J u) z := by
  have he : ⟪u,z⟫ • u + ⟪J u,z⟫ • J u = z := by
    refine ext_inner_left ℝ (fun w ↦ ?_)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm u w,
      real_inner_comm (J u) w,Orientation.inner_rightAngleRotation_left,
      Orientation.inner_rightAngleRotation_left]
    simpa [hu,real_inner_comm w z] using orient.inner_mul_inner_add_areaForm_mul_areaForm u z w
  rw [orthReflection_apply_of_norm_eq_one hu,
    orthReflection_apply_of_norm_eq_one (rot_unit hu)]
  linear_combination (norm := module) (-2 : ℝ) • he

private theorem project_mem (hu : ‖u‖ = 1) (hx : x ∈ K) :
    orthComplProj u x ∈ K.steinerSymmetral u := by
  apply (Set.mem_steinerSymmetral_iff_midpoint (unit_ne hu) K.isCompact K.convex).mpr
  refine ⟨x,hx,x,hx,rfl,?_⟩
  rw [orthComplProj_apply_of_norm_eq_one hu, orthReflection_apply_of_norm_eq_one hu]
  module

private theorem reflected (K : ConvexBody (E 2)) (h : x ∈ K.steinerSymmetral u) :
    orthReflection u x ∈ K.steinerSymmetral u := by
  rw [← SetLike.mem_coe,← ConvexBody.orthReflection_image_steinerSymmetral u K]
  exact ⟨x,h,rfl⟩

theorem double_symm (K : ConvexBody (E 2)) (hu : ‖u‖ = 1) :
    IsOriginSymmetric (double K u) := by
  let L := K.steinerSymmetral u
  intro z hz
  have h := Set.mem_steinerSymmetral_iff_midpoint (x := z) (unit_ne (rot_unit hu)) L.isCompact L.convex
  obtain ⟨p,hp,q,hq,he,hz'⟩ := h.mp hz
  apply (Set.mem_steinerSymmetral_iff_midpoint (unit_ne (rot_unit hu)) L.isCompact L.convex).mpr
  refine ⟨_,reflected K hq,_,reflected K hp,?_,?_⟩
  · rw [reflect hu,reflect hu,map_neg,map_neg,orthComplProj_orthReflection,
      orthComplProj_orthReflection,he]
  · rw [hz',reflect hu,reflect hu,map_neg,orthReflection_orthReflection]
    module

private theorem second_project (hu : ‖u‖ = 1) (x : E 2) :
    orthComplProj (J u) (orthComplProj u x) = 0 := by
  have h : orthReflection (J u) (orthComplProj u x) = -orthComplProj u x := by
    have hr := reflect hu (orthComplProj u x)
    rw [orthReflection_eq_self_of_inner_eq_zero (inner_orthComplProj_right u x)] at hr
    rw [← neg_eq_iff_eq_neg] at hr
    exact hr.symm
  have hv := rot_unit hu
  rw [orthReflection_apply_of_norm_eq_one hv] at h
  rw [orthComplProj_apply_of_norm_eq_one hv]
  linear_combination (norm := module) (1 / 2 : ℝ) • h

private theorem chord (hx : x ∈ (1/2 : ℝ) • (K + (-1 : ℝ) • K)) :
    ∃ p ∈ K, ∃ q ∈ K, x = (1/2:ℝ) • (p-q) := by
  obtain ⟨_,⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩ := hx
  exact ⟨p,hp,q,hq,by simp [sub_eq_add_neg]⟩

private theorem second_chord (hu : ‖u‖ = 1)
    (hy : y ∈ (1/2 : ℝ) • (K + (-1 : ℝ) • K)) :
    orthComplProj u y ∈ double K u := by
  obtain ⟨p,hp,q,hq,rfl⟩ := chord hy
  let L := K.steinerSymmetral u
  apply (Set.mem_steinerSymmetral_iff_midpoint (unit_ne (rot_unit hu)) L.isCompact L.convex).mpr
  refine ⟨_,project_mem hu hp,_,project_mem hu hq,?_,?_⟩
  · rw [second_project hu,second_project hu]
  · have hr := reflect hu (orthComplProj u q)
    rw [orthReflection_eq_self_of_inner_eq_zero (inner_orthComplProj_right u q),
      ← neg_eq_iff_eq_neg] at hr
    rw [map_smul,map_sub,← hr, sub_eq_add_neg]

private theorem first_chord (hu : ‖u‖ = 1)
    (hx : x ∈ (1/2 : ℝ) • (K + (-1 : ℝ) • K)) (hx' : x = ‖x‖ • u) :
    x ∈ double K u := by
  obtain ⟨p,hp,q,hq,hxq⟩ := chord hx
  have he : orthComplProj u p = orthComplProj u q := by
    have hh := congrArg (orthComplProj u) (hxq.symm.trans hx')
    rw [map_smul,map_sub,orthComplProj_smul_self] at hh
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  have hz : (1 / 2 : ℝ) • (p + orthReflection u q) ∈ K.steinerSymmetral u :=
    (Set.mem_steinerSymmetral_iff_midpoint (unit_ne hu) K.isCompact K.convex).mpr
      ⟨p,hp,q,hq,he,rfl⟩
  have hz' := project_mem (rot_unit hu) hz
  have hv : ⟪J u,x⟫ = 0 := by
    rw [hx',real_inner_smul_right,Orientation.inner_rightAngleRotation_self,mul_zero]
  have hb : orthComplProj (J u) x = x := by
    rw [orthComplProj_apply_of_norm_eq_one (rot_unit hu),hv,zero_smul,sub_zero]
  rw [map_smul,map_add,reflect hu,map_neg,orthComplProj_orthReflection,← sub_eq_add_neg,
    ← map_sub,← map_smul,← hxq,hb] at hz'
  exact hz'

private theorem area_image (T : E 2 →ₗ[ℝ] E 2) (x y : E 2) :
    ω (T x) (T y) = LinearMap.det T * ω x y := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he : ![T x,T y] = T ∘ ![x,y] := by ext i; fin_cases i <;> rfl
  rw [Orientation.areaForm_to_volumeForm, Orientation.areaForm_to_volumeForm, he,
      orient.volumeForm.eq_smul_basis_det e, smul_apply,
      smul_apply,e.det_comp,smul_eq_mul,smul_eq_mul]
  ring

private theorem norm_unit {z : E 2} (h : z ∈ unitBall 2) : ‖z‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp h

private theorem ball_inv_bound {T : E 2 ≃ₗ[ℝ] E 2} {a b : E 2}
    (hs : IsOriginSymmetric K)
    (hi : translate K (-a) ≤ linearImage T.toLinearMap (translate (unitBall 2) (-b)))
    (hx : x ∈ K) : ‖T.symm x‖ ≤ 1 := by
  have h (z : E 2) (hz : z ∈ K) : ‖T.symm (z-a) + b‖ ≤ 1 := by
    obtain ⟨w,hw,he⟩ := hi (show z - a ∈ translate K (-a) by
      rwa [mem_translate,sub_neg_eq_add,sub_add_cancel])
    change T w = z - a at he
    rw [← he,T.symm_apply_apply]
    apply norm_unit
    change w ∈ translate (unitBall 2) (-b) at hw
    rwa [mem_translate,sub_neg_eq_add] at hw
  have hh := (norm_sub_le (T.symm (x-a) + b) (T.symm (-x-a) + b)).trans
    (add_le_add (h _ hx) (h _ (hs _ hx)))
  rw [add_sub_add_right_eq_sub, ← map_sub,sub_sub_sub_cancel_right,
    sub_neg_eq_add, ← two_smul ℝ,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
  linarith

/-- Two half-diagonals of a centered inscribed quadrilateral give a
lower bound on the area of every enclosing ellipse. -/
theorem area_bm (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hx : x ∈ K) (hy : y ∈ K) :
    Real.pi * |ω x y| ≤ (BanachMazur K (unitBall 2))^2 * vol K := by
  obtain ⟨hc,T,a,b,hi,ho⟩ := banachMazur_attained (K := K) (L := unitBall 2)
    ⟨0,h0⟩ ⟨0,hasOriginInInterior_unitBall 2⟩
  have hdet : |ω x y| ≤ |LinearMap.det T.toLinearMap| := by
    have hu := (orient.abs_areaForm_le (T.symm x) (T.symm y)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ball_inv_bound hs hi hx)).trans
        (ball_inv_bound hs hi hy))
    have ht := area_image T.toLinearMap (T.symm x) (T.symm y)
    change ω (T (T.symm x)) (T (T.symm y)) = _ at ht
    rw [T.apply_symm_apply,T.apply_symm_apply] at ht
    rw [ht,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  have hh := vol_mono ho
  rw [vol_linearImage,vol_translate,Planar.disk_area,
    vol_smul_of_nonneg (zero_le_one.trans hc),vol_translate] at hh
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hdet Real.pi_pos.le).trans hh

private theorem quarter_turn_area (K : ConvexBody (E 2)) :
    vol (linearImage (J).toLinearEquiv.toLinearMap K) = vol K := by
  have hB : linearImage (J).toLinearEquiv.toLinearMap (unitBall 2) = unitBall 2 := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      change J p ∈ closedBall (0 : E 2) 1
      rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
      exact norm_unit hp
    · intro hz
      refine ⟨(J).symm z,?_,(J).apply_symm_apply _⟩
      change (J).symm z ∈ closedBall (0 : E 2) 1
      rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
      exact norm_unit hz
  have hdet : |LinearMap.det (J).toLinearEquiv.toLinearMap| = 1 := by
    apply mul_right_cancel₀ (vol_unitBall_pos 2).ne'
    rw [← vol_linearImage,hB,one_mul]
  rw [vol_linearImage,hdet,one_mul]

private theorem max_chord_bound (hD : HasOriginInInterior D) {M : ℝ} (hm : 0 < M)
    (h : ∀ (x : E 2), x ∈ D → ∀ y ∈ D, |ω x y| ≤ M) :
    vol D ≤ M^2 * vol (polarBody D hD) := by
  rw [← quarter_turn_area D,← vol_smul_of_nonneg hm.le]
  refine vol_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨M⁻¹ • J x,mem_polarBody.mpr ?_,smul_inv_smul₀ hm.ne' _⟩
  intro y hy
  rw [real_inner_smul_right,real_inner_comm,Orientation.inner_rightAngleRotation_left,
    inv_mul_le_iff₀ hm,mul_one]
  exact (le_abs_self _).trans (h x hx y hy)

private theorem pair_max {f : E 2 → E 2 → ℝ}
    (hc : Continuous (fun z : E 2 × E 2 ↦ f z.1 z.2)) (D : ConvexBody (E 2)) :
    ∃ x ∈ D, ∃ y ∈ D, ∀ p ∈ D, ∀ q ∈ D, f p q ≤ f x y := by
  obtain ⟨z,hz,hmax⟩ := (D.isCompact.prod D.isCompact).exists_isMaxOn
    (D.nonempty.prod D.nonempty) hc.continuousOn
  exact ⟨z.1,hz.1,z.2,hz.2,fun p hp q hq ↦ hmax (show (p,q) ∈ (D : Set (E 2)) ×ˢ
    (D : Set (E 2)) from ⟨hp,hq⟩)⟩

private theorem area_cont (o : Orientation ℝ (E 2) (Fin 2)) :
    Continuous (fun z : E 2 × E 2 ↦ |o.areaForm z.1 z.2|) := by
  simp_rw [← Orientation.inner_rightAngleRotation_left]
  exact ((o.rightAngleRotation.continuous.comp continuous_fst).inner (𝕜 := ℝ) continuous_snd).abs

private theorem positive_pair (hD : HasOriginInInterior D) :
    ∃ x ∈ D, ∃ y ∈ D, 0 < |ω x y| := by
  obtain ⟨r,hr,hB⟩ := closedBall_subset_of_hasOriginInInterior hD
  have hex : ∃ a : E 2, ‖a‖ = r :=
    ⟨EuclideanSpace.single (0:Fin 2) r,by simp [abs_of_pos hr]⟩
  obtain ⟨a,ha⟩ := hex
  have hm : a ∈ D := hB (mem_closedBall_zero_iff.mpr ha.le)
  have hm' : J a ∈ D := hB (mem_closedBall_zero_iff.mpr
    ((LinearIsometryEquiv.norm_map _ _).le.trans ha.le))
  refine ⟨a,hm,J a,hm',?_⟩
  rw [Orientation.areaForm_rightAngleRotation_right,real_inner_self_eq_norm_sq,ha]
  exact abs_pos.mpr (sq_pos_of_pos hr).ne'

private theorem max_chord (hD : HasOriginInInterior D) :
    ∃ x ∈ D, ∃ y ∈ D, 0 < |ω x y| ∧ vol D ≤ |ω x y|^2 * vol (polarBody D hD) := by
  obtain ⟨x,hx,y,hy,h⟩ := pair_max (f := fun a b ↦ |ω a b|) (area_cont orient) D
  obtain ⟨p,hp,q,hq,hpq⟩ := positive_pair hD
  have hpos : 0 < |ω x y| := hpq.trans_le (h p hp q hq)
  exact ⟨x,hx,y,hy,hpos,max_chord_bound hD hpos h⟩

/-- Two perpendicular Steiner symmetrizations preserve the area and produce
a centered symmetric body containing an inscribed quadrilateral whose
diagonals realize the maximal determinant of two half-chords of K. -/
theorem perpendicular (hK : HasOriginInInterior K) (hD : HasOriginInInterior D)
    (he : D = (1/2 : ℝ) • (K + (-1 : ℝ) • K)) :
    ∃ (u : E 2) (M : ℝ), ‖u‖ = 1 ∧ 0 < M ∧
      vol D ≤ M^2 * vol (polarBody D hD) ∧
      Real.pi * M ≤ (BanachMazur (double K u) (unitBall 2))^2 * vol K := by
  obtain ⟨x,hx,y,hy,hpos,hmax⟩ := max_chord hD
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at hpos)
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx0.le),
      inv_mul_cancel₀ hx0.ne']
  have hx' : x = ‖x‖ • u := (smul_inv_smul₀ hx0.ne' _).symm
  have hm : ω x (orthComplProj u y) = ω x y := by
    rw [orthComplProj_apply_of_norm_eq_one hu,map_sub,map_smul,
      show ω x u = 0 by
        change ω x (‖x‖⁻¹ • x) = 0
        rw [map_smul,Orientation.areaForm_apply_self,smul_zero],smul_zero,sub_zero]
  have h0 := zero_mem_interior_steinerSymmetral (zero_mem_interior_steinerSymmetral hK u) (J u)
  have hv : vol (double K u) = vol K :=
    (ConvexBody.volume_steinerSymmetral (J u) _).trans (ConvexBody.volume_steinerSymmetral u K)
  refine ⟨u,_,hu,hpos,hmax,?_⟩
  rw [he] at hx hy
  have h := area_bm h0 (double_symm K hu) (first_chord hu hx hx') (second_chord hu hy)
  rw [hm] at h
  rw [← hv]
  exact h

end Steiner
end Plane

/-!
# A symmetric comparison body for the planar reduction on p. 458

For the difference body D = (K − K)/2, take a pair of half-chords
maximizing their determinant M. The quarter-turn of D lies in M D°.
Steiner symmetrization along one chord and then perpendicular to it
gives a symmetric body C containing a quadrilateral of area 2M. Each
symmetrization increases the volume product or leaves it unchanged.
-/

namespace Plane

local instance : Fact (Module.finrank ℝ (E 2) = 2) := ⟨by simp⟩

theorem steiner_comparison {K D : ConvexBody (E 2)}
    (hK : HasOriginInInterior K) (hD : HasOriginInInterior D)
    (he : D = (1/2 : ℝ) • (K + (-1 : ℝ) • K)) {b : ℝ} (hb : Planar.ProductBound K b) :
    ∃ (C : ConvexBody (E 2)) (M : ℝ), HasOriginInInterior C ∧ IsOriginSymmetric C ∧
      Planar.ProductBound C b ∧ (∃ u, ‖u‖ = 1 ∧ C = Steiner.double K u) ∧
      0 < M ∧ vol D ≤ M^2 * vol (polarBody D hD) ∧
      Real.pi * M ≤ (BanachMazur C (unitBall 2))^2 * vol K := by
  obtain ⟨u,M,hu,hm,hvol,hbm⟩ := Steiner.perpendicular hK hD he
  let v := Steiner.orient.rightAngleRotation u
  have hv : ‖v‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hu
  have hL := zero_mem_interior_steinerSymmetral hK u
  exact ⟨Steiner.double K u,M,zero_mem_interior_steinerSymmetral hL v,
    Steiner.double_symm K hu,meyer_pajor hL hv (meyer_pajor hK hu hb),⟨u,hu,rfl⟩,hm,hvol,hbm⟩

end Plane
