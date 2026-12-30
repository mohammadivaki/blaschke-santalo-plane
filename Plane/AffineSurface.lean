import LpStability.PlanarPole
import LpStability.ProductEstimates

/-!
# The consequence for p-affine surface area on pp. 452–453

We use the variational definition with g the reciprocal radial
function of a star body. The normalized quotient is
(Ω_p(K)/2)^(p+2) / (π^(2p) V(K)^(2−p)).
The article mentions the consequence without giving a proof.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ContDiff
open Set Metric Filter MeasureTheory Real
open LpStability CurvatureImageIterations

namespace Plane.AffineSurface

variable {K L : ConvexBody (E 2)} {p : ℝ} {s : E 2}

def mixed (p : ℝ) (K : ConvexBody (E 2)) (g : PosContSphere 2) : ℝ :=
  1/2 * ∫ u, g u ^ p * supportOnSphere K u ^ (1-p) ∂(ConvexBody.areaMeasure 1 K)

def product (K : ConvexBody (E 2)) (g : PosContSphere 2) : ℝ :=
  ∫ u, (vol K / (2*π^2)) * (g u) ^ (-2 : ℝ) ∂(sphereMeasure 2)

def quotient (p : ℝ) (K : ConvexBody (E 2)) : ℝ :=
  ⨅ g : PosContSphere 2, (mixed p K g / vol K)^2 * product K g ^ p

private theorem product_nn (K : ConvexBody (E 2)) (g : PosContSphere 2) :
    0 ≤ product K g :=
  integral_nonneg fun u ↦ mul_nonneg (div_nonneg (vol_nonneg K) (by positivity))
    (rpow_nonneg (g.pos' u).le _)

private theorem test (p : ℝ) (g : PosContSphere 2) (hv : 0 < vol K)
    (he : mixed p K g = vol K) : quotient p K ≤ product K g ^ p := by
  have hh : BddBelow (Set.range (fun g : PosContSphere 2 ↦
      (mixed p K g / vol K)^2 * product K g ^ p)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,rfl⟩
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg (product_nn K v) _)
  have ht := ciInf_le hh g
  simp only [he,div_self hv.ne',one_pow,one_mul] at ht
  exact ht

def support (hL : HasOriginInInterior L) : PosContSphere 2 :=
  ⟨supportOnSphere L,continuous_supportOnSphere L,supportOnSphere_pos_of_hasOriginInInterior hL⟩

theorem product_support (K : ConvexBody (E 2)) (hL : HasOriginInInterior L) :
    product K (support hL) = vol K * vol (polarBody L hL) / π^2 := by
  rw [vol_polarBody (by decide : 0 < 2),product,integral_const_mul]
  simp only [support,PosContSphere.coe_mk,Nat.cast_ofNat]
  ring

private theorem mixed_shift {g : PosContSphere 2}
    (eq : ∀ u, g u ^ p * supportOnSphere K u ^ (1-p) = supportOnSphere (translate K (-s)) u) :
    mixed p K g = vol K := by
  have hv := ConvexBody.mixedQuermassintegral_vadd 0 (0 : E 2) (-s) K K
  rw [zero_vadd,← translate_eq_vadd,ConvexBody.mixedQuermassintegral_self,
    ← vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2),
    V₁_eq_inv_mul_integral_areaMeasure (by decide : 1 ≤ 2)] at hv
  unfold mixed
  simp only [eq]
  simpa only [Nat.cast_ofNat] using hv

/-- For p = 1 the choice g = h_{K−s} works for every interior point s. -/
theorem one (h : HasOriginInInterior (translate K (-s))) :
    quotient 1 K ≤ vol K * vol (polarBody (translate K (-s)) h) / π^2 := by
  have hv := vol_pos_of_hasOriginInInterior h
  rw [vol_translate] at hv
  rw [← product_support,← rpow_one (product K _)]
  exact test 1 _ hv (mixed_shift (s := s) fun u ↦ by
    simp only [support,PosContSphere.coe_mk,sub_self,rpow_zero,rpow_one,mul_one])

private def interpolate (p : ℝ) (f g : PosContSphere 2) : PosContSphere 2 :=
  ⟨fun u ↦ f u ^ (1/p) * g u ^ ((p-1)/p),
    (f.continuous'.rpow_const fun u ↦ Or.inl (f.pos' u).ne').mul
      (g.continuous'.rpow_const fun u ↦ Or.inl (g.pos' u).ne'),
    fun u ↦ mul_pos (rpow_pos_of_pos (f.pos' u) _) (rpow_pos_of_pos (g.pos' u) _)⟩

private theorem interpolate_eq (hp : 1 < p) (f g : PosContSphere 2) (u : Sphere 2) :
    interpolate p f g u ^ p * g u ^ (1-p) = f u := by
  have h : 0 < p := by linarith
  have ha := f.pos' u
  have hb := g.pos' u
  simp only [interpolate,PosContSphere.coe_mk]
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul ha.le,← rpow_mul hb.le,
    div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne',rpow_one,mul_assoc,← rpow_add hb,
    show p-1+(1-p) = 0 by ring,rpow_zero,mul_one]

private theorem weighted (hp : 1 < p) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c * (a ^ (1/p) * b ^ ((p-1)/p)) ^ (-2:ℝ) =
    (c * a ^ (-2:ℝ)) ^ (1/p) * (c * b ^ (-2:ℝ)) ^ ((p-1)/p) := by
  have h : 0 < p := by linarith
  rw [mul_rpow hc.le (by positivity),mul_rpow hc.le (by positivity),
    mul_mul_mul_comm (c ^ (1/p)),← rpow_add hc,show 1/p + (p-1)/p = 1 by field_simp; ring,
    rpow_one,mul_rpow (by positivity) (by positivity),← rpow_mul ha.le,← rpow_mul hb.le,
    ← rpow_mul ha.le,← rpow_mul hb.le,mul_comm (1/p),mul_comm ((p-1)/p)]

private theorem holder (hp : 1 < p) (hv : 0 < vol K) (f g : PosContSphere 2) :
    product K (interpolate p f g) ^ p ≤ product K f * product K g ^ (p-1) := by
  let q := p/(p-1)
  have hc : p.HolderConjugate q := by
    rw [holderConjugate_iff]
    refine ⟨hp,?_⟩
    unfold q
    field_simp [show p-1 ≠ 0 by linarith,show p ≠ 0 by linarith]
    ring
  let F (f : PosContSphere 2) := fun u ↦ vol K / (2*π^2) * (f u)^(-2 : ℝ)
  have hf (v : PosContSphere 2) (u : Sphere 2) : 0 < F v u :=
    mul_pos (by positivity) (rpow_pos_of_pos (v.pos' u) _)
  have hcont (v : PosContSphere 2) : Continuous (F v) :=
    continuous_const.mul (v.continuous'.rpow_const fun u ↦ Or.inl (v.pos' u).ne')
  have hh := CurvatureImageIterations.integral_mul_le_rpow_mul_rpow hc
    (F := fun u ↦ F f u ^ (1 / p)) (G := fun u ↦ F g u ^ (1 / q))
    ((hcont f).rpow_const fun u ↦ Or.inl (hf f u).ne') (fun u ↦ rpow_nonneg (hf f u).le _)
    ((hcont g).rpow_const fun u ↦ Or.inl (hf g u).ne') (fun u ↦ rpow_nonneg (hf g u).le _)
  have he (u : Sphere 2) :
      F f u ^ (1 / p) * F g u ^ (1 / q) = F (interpolate p f g) u := by
    rw [show 1 / q = (p-1)/p by unfold q; rw [one_div,inv_div]]
    exact (weighted hp (f.pos' u) (g.pos' u) (show 0 < vol K / (2*π^2) by positivity)).symm
  have hu (v : PosContSphere 2) (r : ℝ) (hr : 0 < r) (u : Sphere 2) :
      (F v u ^ (1 / r)) ^ r = F v u := by
    rw [← rpow_mul (hf v u).le,div_mul_cancel₀ _ hr.ne',rpow_one]
  simp only [he,hu f p hc.pos,hu g q hc.symm.pos] at hh
  change product K (interpolate p f g) ≤ product K f ^ (1/p) * product K g ^ (1/q) at hh
  refine (rpow_le_rpow (product_nn K _) hh hc.pos.le).trans_eq ?_
  have hq : 1/q * p = p-1 := by rw [one_div,show q = p/(p-1) from rfl,inv_div,div_mul_cancel₀ _ hc.pos.ne']
  rw [mul_rpow (rpow_nonneg (product_nn K _) _) (rpow_nonneg (product_nn K _) _),
    ← rpow_mul (product_nn K _),← rpow_mul (product_nn K _),hq,
    div_mul_cancel₀ _ hc.pos.ne',rpow_one]

/-- Test the variational quotient with h_{K−s}^(1/p) h_K^((p−1)/p). -/
theorem comparison (hp : 1 < p) (h0 : HasOriginInInterior K)
    (h : HasOriginInInterior (translate K (-s)))
    (hb : vol K * vol (polarBody K h0) ≤ π^2) :
    quotient p K ≤ vol K * vol (polarBody (translate K (-s)) h) / π^2 := by
  have hv := vol_pos_of_hasOriginInInterior h0
  have he := test p (interpolate p (support h) (support h0)) hv
    (mixed_shift (s := s) (interpolate_eq hp (support h) (support h0)))
  refine (he.trans (holder hp hv _ _)).trans ?_
  have hu : product K (support h0) ≤ 1 := by
    rw [product_support,div_le_iff₀ (by positivity),one_mul]
    exact hb
  have hn := product_nn K (support h)
  rw [← product_support]
  exact mul_le_of_le_one_right hn (rpow_le_one (product_nn K _) hu (by linarith))

end Plane.AffineSurface
