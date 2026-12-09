import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Finset
open scoped ENNReal

/-- Unit spins in the real Euclidean space of dimension N. -/
abbrev AbdesselamEquationFive.Spin (N : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

/-- The planar unit spin at a given angle. -/
noncomputable def AbdesselamEquationFive.angleSpin (θ : AddCircle (2 * Real.pi)) :
    AbdesselamEquationFive.Spin 2 :=
  ⟨WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ], by
    rw [Metric.mem_sphere, dist_zero_right]
    have h : ‖WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ]‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact Real.Angle.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.Angle.cos θ, Real.Angle.sin θ])]⟩

/-- The normalized Haar law on angles. -/
noncomputable def AbdesselamEquationFive.angleMeasure : Measure (AddCircle (2 * Real.pi)) :=
  @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

/-- The one-spin uniform sphere law. In dimension two, use the angle parametrization.
In the other positive dimensions, normalize the angular measure of Euclidean volume. -/
noncomputable def AbdesselamEquationFive.spinMeasure :
    (N : ℕ) → Measure (AbdesselamEquationFive.Spin N)
  | 2 => Measure.map AbdesselamEquationFive.angleSpin AbdesselamEquationFive.angleMeasure
  | N =>
    let angular := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
    (angular Set.univ)⁻¹ • angular

/-- A multi-index is even when the total multiplicity at each site is even. -/
def AbdesselamEquationFive.evenPadding {p : ℕ}
    (u : {e : Fin p × Fin p // e.1 < e.2} → ℕ) : Prop :=
  ∀ i : Fin p, (∑ e : {e : Fin p × Fin p // e.1 < e.2},
    ((if e.1.1 = i then u e else 0) + (if e.1.2 = i then u e else 0))) % 2 = 0

/-- Free expectation of the product of pairwise spin inner products to the given powers. -/
noncomputable def AbdesselamEquationFive.moment (N p : ℕ)
    (u : {e : Fin p × Fin p // e.1 < e.2} → ℕ) : ℝ :=
  ∫ x : Fin p → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    ∏ e, dotProduct (WithLp.ofLp (x e.1.1).val) (WithLp.ofLp (x e.1.2).val) ^ u e
    ∂Measure.pi (fun _ => AbdesselamEquationFive.spinMeasure N)

/-- Equation (5) of Abdesselam, arXiv:2207.07603v2, for the O(N) branch of Problem 1. -/
def wishpool_target_prop : Prop :=
  ∀ (N p : ℕ), 0 < N →
    ∀ (u a b : {e : Fin p × Fin p // e.1 < e.2} → ℕ),
    u ≠ 0 → AbdesselamEquationFive.evenPadding u →
    AbdesselamEquationFive.moment N p (u + a + b) *
      AbdesselamEquationFive.moment N p u ≥
      AbdesselamEquationFive.moment N p (u + a) *
        AbdesselamEquationFive.moment N p (u + b)
