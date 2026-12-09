import Target

open MeasureTheory Finset AbdesselamEquationFive
open scoped ComplexConjugate

private abbrev XYAngle := AddCircle (2 * Real.pi)

private noncomputable def angleProduct (p : ℕ) : Measure (Fin p → XYAngle) :=
  Measure.pi (fun _ => angleMeasure)

private noncomputable def xySpin (θ : XYAngle) : Fin 2 → ℝ :=
  WithLp.ofLp (angleSpin θ).val

private def cycleNext : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]

private noncomputable def cycleProduct (x : Fin 5 → XYAngle) : ℝ :=
  ∏ i, dotProduct (xySpin (x i)) (xySpin (x (cycleNext i)))

/-- Fourier evaluation of the five-cycle moments, adapted from
D5.S3.StatisticalMechanics.XYPaddedGinibreRefutation.result at TrureTuring
dd06a8dfa44d985b88bc969d27ca6029e9092e9c. -/
private theorem cycleMoments :
    (∫ x, cycleProduct x ^ 1 ∂angleProduct 5) = 1 / 16 ∧
    (∫ x, cycleProduct x ^ 2 ∂angleProduct 5) = 17 / 512 ∧
    (∫ x, cycleProduct x ^ 3 ∂angleProduct 5) = 61 / 4096 := by
  classical
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let ν : Measure XYAngle := AddCircle.haarAddCircle
  have : ν.IsAddRightInvariant := by dsimp [ν]; infer_instance
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hchar (n : ℤ) : (∫ θ : XYAngle, fourier n θ ∂ν) = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · simp [hn, ν]
    · rw [ite_eq_right hn]
      exact integral_eq_zero_of_add_right_eq_neg
        (fourier_add_half_inv_index hn (by positivity : 0 < 2 * Real.pi))
  have hre (θ : XYAngle) : (fourier 1 θ).re = Real.Angle.cos θ := by
    rw [fourier_one]
    induction θ using QuotientAddGroup.induction_on
    rename_i x
    change ((AddCircle.toCircle (x : XYAngle) : Circle) : ℂ).re = Real.cos x
    rw [AddCircle.toCircle_apply_mk, div_self (by positivity : (2 * Real.pi) ≠ 0), one_mul]
    simp [Circle.coe_exp, Complex.exp_re]
  have hdot (θ φ : XYAngle) : dotProduct (xySpin θ) (xySpin φ) = Real.Angle.cos (θ - φ) := by
    induction θ using QuotientAddGroup.induction_on
    induction φ using QuotientAddGroup.induction_on
    rename_i a b
    simp only [dotProduct, Fin.sum_univ_two]
    change Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (a - b)
    exact (Real.cos_sub a b).symm
  have hdotf (θ φ : XYAngle) : ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) =
      (fourier 1 (θ - φ) + fourier (-1) (θ - φ)) / 2 := by
    rw [hdot, fourier_neg, Complex.add_conj, hre]
    push_cast
    ring
  have hshift (n : ℤ) (θ φ : XYAngle) : fourier n (θ - φ) =
      fourier n θ * fourier (-n) φ := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, neg_smul,
      AddCircle.toCircle_add, Circle.coe_mul]
  have : IsProbabilityMeasure (angleProduct 5) := by
    unfold angleProduct angleMeasure
    infer_instance
  let prev : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]
  have hcycle (n : ℕ) (c : Fin n → ℂ) (t : Fin n → ℤ)
      (ht : Function.Injective t) :
      (∫ x : Fin 5 → XYAngle, ∏ i, ∑ r : Fin n,
        c r * fourier (t r) (x i - x (cycleNext i)) ∂angleProduct 5) = ∑ r : Fin n, c r ^ 5 := by
    have hterm (a : Fin 5 → Fin n) (x : Fin 5 → XYAngle) :
        (∏ i, c (a i) * fourier (t (a i)) (x i - x (cycleNext i))) =
        (∏ i, c (a i)) * ∏ i, fourier (t (a i) - t (a (prev i))) (x i) := by
      simp only [Fin.prod_univ_five]
      change (c (a 0) * fourier (t (a 0)) (x 0 - x 1)) * (c (a 1) * fourier (t (a 1)) (x 1 - x 2)) * (c (a 2) * fourier (t (a 2)) (x 2 - x 3)) * (c (a 3) * fourier (t (a 3)) (x 3 - x 4)) * (c (a 4) * fourier (t (a 4)) (x 4 - x 0)) =
        (c (a 0) * c (a 1) * c (a 2) * c (a 3) * c (a 4)) * (fourier (t (a 0) - t (a 4)) (x 0) * fourier (t (a 1) - t (a 0)) (x 1) * fourier (t (a 2) - t (a 1)) (x 2) * fourier (t (a 3) - t (a 2)) (x 3) * fourier (t (a 4) - t (a 3)) (x 4))
      simp_rw [hshift, sub_eq_add_neg, fourier_add]
      ring
    have htermint (a : Fin 5 → Fin n) :
        Integrable (fun x : Fin 5 → XYAngle => ∏ i,
          c (a i) * fourier (t (a i)) (x i - x (cycleNext i))) (angleProduct 5) := by
      have hc : Continuous (fun x : Fin 5 → XYAngle => ∏ i,
          c (a i) * fourier (t (a i)) (x i - x (cycleNext i))) := by fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heval (a : Fin 5 → Fin n) :
        (∫ x : Fin 5 → XYAngle, ∏ i,
          c (a i) * fourier (t (a i)) (x i - x (cycleNext i)) ∂angleProduct 5) =
        if a = (fun _ => a 0) then c (a 0) ^ 5 else 0 := by
      simp_rw [hterm]
      rw [integral_const_mul]
      change (∏ i, c (a i)) *
        (∫ x : Fin 5 → XYAngle, ∏ i, fourier (t (a i) - t (a (prev i))) (x i)
          ∂Measure.pi (fun _ => ν)) = _
      rw [integral_fintype_prod_eq_prod]
      simp_rw [hchar]
      by_cases ha : a = (fun _ => a 0)
      · rw [ite_eq_left ha]
        conv_lhs => rw [ha]
        simp
      · rw [ite_eq_right ha]
        have hne : ∃ i : Fin 5, a i ≠ a (prev i) := by
          by_contra h
          push Not at h
          have h1 : a 1 = a 0 := h 1
          have h2 : a 2 = a 1 := h 2
          have h3 : a 3 = a 2 := h 3
          have h4 : a 4 = a 3 := h 4
          apply ha
          funext i
          fin_cases i
          · rfl
          · exact h1
          · exact h2.trans h1
          · exact h3.trans (h2.trans h1)
          · exact h4.trans (h3.trans (h2.trans h1))
        obtain ⟨i, hi⟩ := hne
        have hz : t (a i) - t (a (prev i)) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hi (ht h))
        have hp : (∏ j : Fin 5, if t (a j) - t (a (prev j)) = 0
            then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hz)
        rw [hp, mul_zero]
    calc
      _ = ∫ x : Fin 5 → XYAngle, ∑ a : Fin 5 → Fin n,
          ∏ i, c (a i) * fourier (t (a i)) (x i - x (cycleNext i)) ∂angleProduct 5 := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact Fintype.prod_sum _
      _ = ∑ a : Fin 5 → Fin n, ∫ x : Fin 5 → XYAngle,
          ∏ i, c (a i) * fourier (t (a i)) (x i - x (cycleNext i)) ∂angleProduct 5 := by
        exact integral_finsetSum _ (fun a _ => htermint a)
      _ = ∑ a : Fin 5 → Fin n, if a = (fun _ => a 0) then c (a 0) ^ 5 else 0 := by
        simp_rw [heval]
      _ = ∑ a : Fin 5 → Fin n, ∑ r : Fin n,
          if a = (fun _ => r) then c r ^ 5 else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        symm
        apply Finset.sum_eq_single (a 0)
        · intro r hr hne
          have hn : a ≠ (fun _ => r) := by
            intro h
            exact hne ((congrFun h 0).symm)
          simp [hn]
        · simp
      _ = ∑ r : Fin n, c r ^ 5 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r hr
        simp
  have hfpow (n : ℤ) (k : ℕ) (θ : XYAngle) :
      fourier n θ ^ k = fourier ((k : ℤ) * n) θ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← fourier_add]
      congr 2
      push_cast
      ring
  have hpow1 (θ φ : XYAngle) : ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ 1 =
      ∑ r : Fin 2, (1 / 2 : ℂ) * fourier (![1, -1] r) (θ - φ) := by
    simp only [pow_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdotf]
    ring
  have hpow2 (θ φ : XYAngle) : ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ 2 =
      ∑ r : Fin 3, (![1 / 4, 1 / 2, 1 / 4] r : ℂ) *
        fourier (![2, 0, -2] r) (θ - φ) := by
    have h2 : fourier 2 (θ - φ) = fourier 1 (θ - φ) ^ 2 := by
      simpa using (hfpow 1 2 (θ - φ)).symm
    have hn2 : fourier (-2) (θ - φ) = fourier (-1) (θ - φ) ^ 2 := by
      simpa using (hfpow (-1) 2 (θ - φ)).symm
    have hm : fourier 1 (θ - φ) * fourier (-1) (θ - φ) = 1 := by
      rw [← fourier_add]
      norm_num
    rw [Fin.sum_univ_three]
    change ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ 2 = (1 / 4 : ℂ) * fourier 2 (θ - φ) +
      (1 / 2 : ℂ) * fourier 0 (θ - φ) + (1 / 4 : ℂ) * fourier (-2) (θ - φ)
    rw [hdotf, h2, hn2, fourier_zero]
    linear_combination (1 / 2 : ℂ) * hm
  have hpow3 (θ φ : XYAngle) : ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ 3 =
      ∑ r : Fin 4, (![1 / 8, 3 / 8, 3 / 8, 1 / 8] r : ℂ) *
        fourier (![3, 1, -1, -3] r) (θ - φ) := by
    have h3 : fourier 3 (θ - φ) = fourier 1 (θ - φ) ^ 3 := by
      simpa using (hfpow 1 3 (θ - φ)).symm
    have hn3 : fourier (-3) (θ - φ) = fourier (-1) (θ - φ) ^ 3 := by
      simpa using (hfpow (-1) 3 (θ - φ)).symm
    have hm : fourier 1 (θ - φ) * fourier (-1) (θ - φ) = 1 := by
      rw [← fourier_add]
      norm_num
    rw [Fin.sum_univ_four]
    change ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ 3 = (1 / 8 : ℂ) * fourier 3 (θ - φ) +
      (3 / 8 : ℂ) * fourier 1 (θ - φ) + (3 / 8 : ℂ) * fourier (-1) (θ - φ) +
      (1 / 8 : ℂ) * fourier (-3) (θ - φ)
    rw [hdotf, h3, hn3]
    linear_combination (3 / 8 : ℂ) *
      (fourier 1 (θ - φ) + fourier (-1) (θ - φ)) * hm
  have hmoment (k n : ℕ) (c : Fin n → ℂ) (t : Fin n → ℤ)
      (ht : Function.Injective t)
      (hp : ∀ θ φ : XYAngle, ((dotProduct (xySpin θ) (xySpin φ) : ℝ) : ℂ) ^ k =
        ∑ r : Fin n, c r * fourier (t r) (θ - φ)) :
      ((∫ x : Fin 5 → XYAngle, cycleProduct x ^ k ∂angleProduct 5 : ℝ) : ℂ) = ∑ r : Fin n, c r ^ 5 := by
    rw [← integral_complex_ofReal]
    calc
      _ = ∫ x : Fin 5 → XYAngle, ∏ i, ((dotProduct (xySpin (x i)) (xySpin (x (cycleNext i))) : ℝ) : ℂ) ^ k ∂angleProduct 5 := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [cycleProduct, ← Finset.prod_pow, Complex.ofReal_prod, Complex.ofReal_pow]
      _ = ∫ x : Fin 5 → XYAngle, ∏ i, ∑ r : Fin n,
          c r * fourier (t r) (x i - x (cycleNext i)) ∂angleProduct 5 := by simp_rw [hp]
      _ = _ := hcycle n c t ht
  have hM1 : (∫ x : Fin 5 → XYAngle, cycleProduct x ^ 1 ∂angleProduct 5) = 1 / 16 := by
    apply Complex.ofReal_inj.mp
    calc
      _ = ∑ r : Fin 2, (1 / 2 : ℂ) ^ 5 :=
        hmoment 1 2 (fun _ => 1 / 2) ![1, -1]
          (by decide) hpow1
      _ = _ := by norm_num [Fin.sum_univ_two]
  have hM2 : (∫ x : Fin 5 → XYAngle, cycleProduct x ^ 2 ∂angleProduct 5) = 17 / 512 := by
    apply Complex.ofReal_inj.mp
    calc
      _ = ∑ r : Fin 3, (![1 / 4, 1 / 2, 1 / 4] r : ℂ) ^ 5 :=
        hmoment 2 3 ![1 / 4, 1 / 2, 1 / 4] ![2, 0, -2]
          (by decide) hpow2
      _ = _ := by
        rw [Fin.sum_univ_three]
        change (1 / 4 : ℂ) ^ 5 + (1 / 2 : ℂ) ^ 5 + (1 / 4 : ℂ) ^ 5 = ((17 / 512 : ℝ) : ℂ)
        norm_num
  have hM3 : (∫ x : Fin 5 → XYAngle, cycleProduct x ^ 3 ∂angleProduct 5) = 61 / 4096 := by
    apply Complex.ofReal_inj.mp
    calc
      _ = ∑ r : Fin 4, (![1 / 8, 3 / 8, 3 / 8, 1 / 8] r : ℂ) ^ 5 :=
        hmoment 3 4 ![1 / 8, 3 / 8, 3 / 8, 1 / 8] ![3, 1, -1, -3]
          (by decide) hpow3
      _ = _ := by
        rw [Fin.sum_univ_four]
        change (1 / 8 : ℂ) ^ 5 + (3 / 8 : ℂ) ^ 5 + (3 / 8 : ℂ) ^ 5 + (1 / 8 : ℂ) ^ 5 =
          ((61 / 4096 : ℝ) : ℂ)
        norm_num
  exact ⟨hM1, hM2, hM3⟩

private abbrev SitePair := {e : Fin 5 × Fin 5 // e.1 < e.2}

private def e01 : SitePair := ⟨(0, 1), by decide⟩
private def e02 : SitePair := ⟨(0, 2), by decide⟩
private def e03 : SitePair := ⟨(0, 3), by decide⟩
private def e04 : SitePair := ⟨(0, 4), by decide⟩
private def e12 : SitePair := ⟨(1, 2), by decide⟩
private def e13 : SitePair := ⟨(1, 3), by decide⟩
private def e14 : SitePair := ⟨(1, 4), by decide⟩
private def e23 : SitePair := ⟨(2, 3), by decide⟩
private def e24 : SitePair := ⟨(2, 4), by decide⟩
private def e34 : SitePair := ⟨(3, 4), by decide⟩

private def cycleEdges : Finset SitePair := {e01, e12, e23, e34, e04}

private def padding (e : SitePair) : ℕ := if e ∈ cycleEdges then 1 else 0

private theorem angleSpinContinuous : Continuous angleSpin := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.Angle.continuous_cos
  · exact Real.Angle.continuous_sin

private theorem momentFromAngles (v : SitePair → ℕ) :
    moment 2 5 v = ∫ x : Fin 5 → XYAngle,
      ∏ e : SitePair, dotProduct (xySpin (x e.1.1)) (xySpin (x e.1.2)) ^ v e
      ∂angleProduct 5 := by
  let f (x : Fin 5 → XYAngle) (i : Fin 5) := angleSpin (x i)
  have hangle : Measurable angleSpin := angleSpinContinuous.measurable
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => hangle.comp (measurable_pi_apply i))
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  have hmap : (angleProduct 5).map f = Measure.pi (fun _ : Fin 5 => spinMeasure 2) := by
    exact Measure.pi_map_pi (fun _ : Fin 5 => hangle.aemeasurable)
  unfold moment
  rw [← hmap]
  apply integral_map_of_stronglyMeasurable hf
  apply Continuous.stronglyMeasurable
  apply continuous_finsetProd
  intro e _
  apply Continuous.pow
  unfold dotProduct
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
      (continuous_subtype_val.comp (continuous_apply e.1.1))
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
      (continuous_subtype_val.comp (continuous_apply e.1.2))

private theorem paddingMoment (k : ℕ) :
    moment 2 5 (fun e => padding e * k) =
      (∫ x, cycleProduct x ^ k ∂angleProduct 5) := by
  rw [momentFromAngles]
  apply integral_congr_ae
  filter_upwards [] with x
  simp_rw [pow_mul]
  rw [Finset.prod_pow]
  congr 1
  have huniv : (univ : Finset SitePair) =
      {e01, e02, e03, e04, e12, e13, e14, e23, e24, e34} := by decide
  rw [huniv]
  simp [padding, cycleEdges, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34]
  rw [cycleProduct, Fin.prod_univ_five]
  simp [cycleNext, dotProduct, Fin.sum_univ_two]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnonzero : padding ≠ 0 := by
    intro hz
    have he := congrFun hz e01
    change padding e01 = 0 at he
    have hx : padding e01 = 1 := by decide
    omega
  have heven : evenPadding padding := by
    unfold evenPadding
    decide
  have hineq := h 2 5 (by decide) padding padding padding hnonzero heven
  have hone : padding = (fun e => padding e * 1) := by ext e; simp
  have htwo : padding + padding = (fun e => padding e * 2) := by
    ext e
    change padding e + padding e = padding e * 2
    omega
  have hthree : padding + padding + padding = (fun e => padding e * 3) := by
    ext e
    change padding e + padding e + padding e = padding e * 3
    omega
  obtain ⟨hm1, hm2, hm3⟩ := cycleMoments
  rw [hthree, htwo, paddingMoment, paddingMoment, hm3, hm2] at hineq
  have hm : moment 2 5 padding = 1 / 16 := hone ▸ (paddingMoment 1).trans hm1
  rw [hm] at hineq
  norm_num at hineq
