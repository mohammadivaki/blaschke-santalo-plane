import Plane.Difference
import Plane.SteinerComparison
import Plane.SteinerVolumes
import Plane.Limit
import Plane.Smooth
import LpStability.PlanarPole

/-!
# Reduction to the symmetric case

We prove the planar comparison required from Böröczky [6] by two
perpendicular Steiner symmetrizations. The proof uses the symmetric
estimate already obtained, applied to the difference body. The last
step is the contraposition on p. 458.
-/

noncomputable section

open LpStability CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace Plane

variable {K L D : ConvexBody (E 2)}


open Real

theorem symmetric_case {ε : ℝ} (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (he : 0 ≤ ε) (he' : √ε < 1 / 512) (hp : Planar.ProductBound K (1+ε)⁻¹) :
    BanachMazur K (unitBall 2) ≤ 1 + 1024 * √ε :=
  pass_to_limit smooth_symmetric h0 hs he he' hp

private theorem universal_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {K : ConvexBody (E 2)}, HasOriginInInterior K →
      BanachMazur K (unitBall 2) ≤ R := by
  obtain ⟨R,hr,h⟩ := Planar.exists_sandwich
  refine ⟨R,hr,?_⟩
  intro K h0
  obtain ⟨T,x,hi,ho⟩ := h h0
  rw [← banachMazur_linearImage T,← Planar.bm_translate _ x]
  rw [← div_one R]
  refine banachMazur_le_unitBall zero_lt_one hr fun u ↦ ?_
  have h1 := le_iff_supportOnSphere_le.mp hi u
  have h2 := le_iff_supportOnSphere_le.mp ho u
  rw [supportOnSphere_unitBall] at h1
  rw [supportOnSphere_smul_body _ (zero_le_one.trans hr),supportOnSphere_unitBall,mul_one] at h2
  exact ⟨h1,h2⟩

private theorem powers {J : ℝ} (hj : 1 ≤ J) (hs : √(J-1) < 1/4096) :
    J^2 - 1 ≤ 3*(J-1) ∧ √(J^4 - 1) ≤ 4 * √(J-1) := by
  have hh := sq_sqrt (sub_nonneg.mpr hj)
  have hn := sqrt_nonneg (J-1)
  have hu : J ≤ 2 := by nlinarith
  have h2 : J^2-1 ≤ 3*(J-1) := by nlinarith
  refine ⟨h2,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [mul_pow,hh]
  have h4 : J^4-1 = (J^2-1)*(J^2+1) := by ring
  have hx : J^2+1 ≤ 5 := by nlinarith
  rw [h4]
  exact (mul_le_mul h2 hx (by positivity) (by linarith)).trans (by linarith)

private theorem radius_bound {J : ℝ} (h0 : HasOriginInInterior K)
    (hj : 1 ≤ J) (hs : √(J-1) < 1 / 4096) (hv : vol (difference K) ≤ J^2 * vol K) :
    let a := ConvexBody.relativeInradius K (difference K)
    (2-a)/a ≤ 1 + 8 * √(J-1) := by
  intro a
  have hd := difference_interior h0
  have hp := vol_pos_of_hasOriginInInterior hd
  have ha : 0 < a := ConvexBody.relativeInradius_pos ⟨0,h0⟩ ⟨0,hd⟩
  have hi : (1-a)^2 ≤ J^2 - 1 := by
    apply le_of_mul_le_mul_left _ hp
    refine (difference_inradius h0).trans ?_
    have h := difference_vol h0
    have hu := mul_le_mul_of_nonneg_right (show 0 ≤ J^2-1 by nlinarith) (sub_nonneg.mpr h)
    linarith only [hv,hu]
  have hn := sqrt_nonneg (J-1)
  have hu : 1-a ≤ 2*√(J-1) := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hj),(powers hj hs).1]
  rw [div_le_iff₀ ha]
  nlinarith

private theorem near_symmetric {J : ℝ} (h0 : HasOriginInInterior K)
    (hj : 1 ≤ J) (hs : √(J-1) < 1 / 4096) (hv : vol (difference K) ≤ J^2 * vol K)
    (hp : Planar.ProductBound (difference K) (J^4)⁻¹) :
    BanachMazur K (unitBall 2) ≤ 1 + 8192 * √(J-1) := by
  have he := sub_nonneg.mpr (one_le_pow₀ hj (n := 4))
  have hu := (powers hj hs).2
  have he' : √(J^4 - 1) < 1/512 := by linarith
  have hd := difference_interior h0
  have hh := symmetric_case hd (difference_symm K) he he' (by rwa [show 1+(J^4-1) = J^4 by ring])
  have hn := zero_le_one.trans (one_le_banachMazur_unitBall hd)
  refine (difference_distance h0).trans ?_
  refine (mul_le_mul (radius_bound h0 hj hs hv) hh hn (by positivity)).trans ?_
  have hi := mul_le_mul_of_nonneg_left hu (sqrt_nonneg (J-1))
  nlinarith [sqrt_nonneg (J-1)]

/-- The comparison needed from Böröczky and Meyer–Pajor on p. 458.
The symmetric body is obtained by two perpendicular Steiner symmetrizations. -/
theorem boroczky_meyer_pajor :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : ConvexBody (E 2)} {b : ℝ}, HasOriginInInterior K →
      Planar.ProductBound K b → ∃ C : ConvexBody (E 2), HasOriginInInterior C ∧
        IsOriginSymmetric C ∧ Planar.ProductBound C b ∧
        (∃ u, ‖u‖ = 1 ∧ C = Steiner.double K u) ∧
        1 + c * (BanachMazur K (unitBall 2) - 1)^2 ≤ BanachMazur C (unitBall 2) := by
  obtain ⟨R,hR,hr⟩ := universal_bound
  let A := max 8192 (4096*R)
  have hA : 8192 ≤ A := le_max_left _ _
  have hA' : 4096 * R ≤ A := le_max_right _ _
  have ha : 0 < A := by linarith
  refine ⟨(A^2)⁻¹,by positivity,?_⟩
  intro K b h0 hp
  have hd := difference_interior h0
  obtain ⟨C,M,hc,hs,hb,hsteps,hm,hvol,hbm⟩ := steiner_comparison h0 hd rfl hp
  refine ⟨C,hc,hs,hb,hsteps,?_⟩
  let J := BanachMazur C (unitBall 2)
  have hj : 1 ≤ J := one_le_banachMazur_unitBall hc
  have hn := sqrt_nonneg (J-1)
  have hh : BanachMazur K (unitBall 2) - 1 ≤ A * √(J-1) := by
    rcases lt_or_ge (√(J-1)) (1/4096) with hu|hu
    · obtain ⟨hv,ht⟩ := steiner_volumes hd (difference_symm K) hj hm hvol hbm (difference_vol h0)
      linarith only [near_symmetric h0 hj hu hv ht,mul_le_mul_of_nonneg_right hA hn]
    · have h := mul_le_mul_of_nonneg_right hA' hn
      have h' := mul_le_mul_of_nonneg_left hu (show 0 ≤ R by linarith)
      linarith only [h,h',hr h0]
  have hx := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_banachMazur_unitBall h0)) hh 2
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr hj)] at hx
  rw [add_comm,← le_sub_iff_add_le,inv_mul_le_iff₀ (sq_pos_of_pos ha)]
  exact hx


/-- The planar form of Böröczky [6, Theorem 1.4] quoted on p. 458.
One translation and two Steiner symmetrizations suffice. -/
theorem boroczky :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : ConvexBody (E 2)} {ε : ℝ},
      (interior (K : Set (E 2))).Nonempty → 0 < ε →
      1 + ε ≤ BanachMazur K (unitBall 2) →
      ∃ x u : E 2, ‖u‖ = 1 ∧
        let C := Steiner.double (translate K (-x)) u
        HasOriginInInterior C ∧ IsOriginSymmetric C ∧
          1 + c * ε^2 ≤ BanachMazur C (unitBall 2) := by
  obtain ⟨c,hc,H⟩ := boroczky_meyer_pajor
  refine ⟨c,hc,?_⟩
  rintro K ε ⟨x,hx⟩ he hd
  have hp : Planar.ProductBound (translate K (-x)) 0 := by
    intro y hy
    rw [Planar.product_eq hy]
    exact mul_nonneg (div_nonneg (vol_nonneg _) (vol_nonneg _))
      (div_nonneg (vol_nonneg _) (vol_nonneg _))
  obtain ⟨C,h0,hs,_,⟨u,hu,rfl⟩,h⟩ := H (hasOriginInInterior_translate_neg hx) hp
  refine ⟨x,u,hu,h0,hs,?_⟩
  rw [Planar.bm_translate] at h
  refine le_trans ?_ h
  have hgap : ε ≤ BanachMazur K (unitBall 2) - 1 := by linarith
  gcongr

/-- The theorem on p. 452. We apply the symmetric estimate by contraposition
as on p. 458, taking γ large enough for both assertions. -/
theorem stability :
    ∃ γ ε₀ : ℝ, 0 < γ ∧ 0 < ε₀ ∧
      ∀ {K : ConvexBody (E 2)} {s : E 2} {ε : ℝ} (hs : IsSantaloPoint K s),
        0 < ε → ε < ε₀ →
        π^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
          (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) →
        BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4 : ℝ) ∧
        (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2 : ℝ)) := by
  obtain ⟨c,hc,h⟩ := boroczky_meyer_pajor
  let γ := max 1024 (√(1024/c))
  have hg : 1024 ≤ γ := le_max_left _ _
  have hgc : √(1024/c) ≤ γ := le_max_right _ _
  refine ⟨γ,(1/512)^2,by linarith,by norm_num,?_⟩
  intro K s ε hs he he' hv
  have ht : √ε < 1 / 512 := (sqrt_lt he.le (by norm_num)).mpr he'
  have hp := (Planar.santalo_bound_iff hs ε).mpr hv
  have hi := ((santalo_iff le_rfl).mp hs).1
  constructor
  · have h0 := hasOriginInInterior_translate_neg hi
    rw [← Planar.bm_translate K (-s)]
    by_contra! hlarge
    obtain ⟨C,hC,hCs,hp',_,hd⟩ := h h0 (hp.shift (-s))
    have hu := symmetric_case hC hCs he.le ht hp'
    have hgap : √(1024/c) * ε ^ (1/4 : ℝ) <
        BanachMazur (translate K (-s)) (unitBall 2) - 1 := by
      linarith only [hlarge,mul_le_mul_of_nonneg_right hgc (rpow_nonneg he.le (1/4:ℝ))]
    have hsq := pow_lt_pow_left₀ hgap (by positivity) (by decide : (2:ℕ) ≠ 0)
    have hroot : (ε ^ (1/4:ℝ))^2 = √ε := by
      rw [← rpow_mul_natCast he.le,sqrt_eq_rpow]
      norm_num
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 1024/c),hroot,div_mul_eq_mul_div,
      div_lt_iff₀ hc] at hsq
    linarith only [hsq,hd,hu]
  · intro hsym
    rw [← sqrt_eq_rpow]
    exact (symmetric_case (hasOriginInInterior_of_symmetric hsym ⟨s,hi⟩) hsym he.le ht hp).trans
      (by gcongr)

end Plane
