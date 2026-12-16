import Target

open scoped BigOperators

private theorem overlap_choose (n l j : ℕ) :
    (n + l).choose l * n.choose j =
      (j + l).choose l * (n + l).choose (j + l) := by
  have h := Nat.choose_mul (n := n + l) (k := j + l) (s := l) (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_comm] at h
  exact h.symm

theorem photon_weight_decomposition (k l n : ℕ) :
    (n + k).choose k * (n + l).choose l =
      ∑ j ∈ Finset.range (k + 1),
        k.choose j * (j + l).choose l * (n + l).choose (j + l) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  simp only
  rw [Nat.choose_symm hj']
  calc
    _ = k.choose j * ((n + l).choose l * n.choose j) := by ring
    _ = _ := by rw [overlap_choose]; ring


open scoped BigOperators

private noncomputable def inverseSeries (j : ℕ) : PowerSeries ℝ :=
  (PowerSeries.invOneSubPow ℝ j).val

private noncomputable def multiplierTerm (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.X ^ j * inverseSeries j

private noncomputable def multiplierSeries (k l : ℕ) : PowerSeries ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    PowerSeries.C ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) * multiplierTerm j

private theorem inverseSeries_add (j l : ℕ) :
    inverseSeries (j + l) = inverseSeries j * inverseSeries l := by
  simp [inverseSeries, PowerSeries.invOneSubPow_add]

private theorem inverseSeries_coeff_succ (l n : ℕ) :
    PowerSeries.coeff n (inverseSeries (l + 1)) = ((n + l).choose l : ℝ) := by
  simp [inverseSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, Nat.add_comm]

private theorem coeff_shifted_inverse (l n j : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ j * inverseSeries (l + j + 1)) =
      ((n + l).choose (l + j) : ℝ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [inverseSeries_coeff_succ]
    congr 2
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem coeff_unnormalized_product (k l n : ℕ) :
    PowerSeries.coeff n (inverseSeries (l + 1) * multiplierSeries k l) =
      ((n + k).choose k : ℝ) * ((n + l).choose l : ℝ) := by
  unfold multiplierSeries
  rw [Finset.mul_sum, map_sum]
  have h : ((n + k).choose k : ℝ) * ((n + l).choose l : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((j + l).choose l : ℝ) * ((n + l).choose (j + l) : ℝ) := by
    exact_mod_cast photon_weight_decomposition k l n
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold multiplierTerm
  rw [show inverseSeries (l + 1) *
      (PowerSeries.C ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) *
      (PowerSeries.X ^ j * inverseSeries j)) =
      PowerSeries.C ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) *
        (PowerSeries.X ^ j * inverseSeries (l + j + 1)) from by
          rw [show l + j + 1 = (l + 1) + j by omega, inverseSeries_add (l + 1) j]
          ac_rfl]
  rw [PowerSeries.coeff_C_mul, coeff_shifted_inverse, Nat.add_comm j l]

private theorem coeff_source_product_scaled (k l n : ℕ) (lam : ℝ) :
    PowerSeries.coeff n
      (PowerSeries.rescale lam (inverseSeries (l + 1)) *
        PowerSeries.rescale lam (multiplierSeries k l)) =
      photonAdditionWeight k l lam n := by
  rw [← map_mul, PowerSeries.coeff_rescale, coeff_unnormalized_product]
  unfold photonAdditionWeight
  ring

private theorem hasSum_of_zero_tail {f : ℕ → ℝ} (start : ℕ)
    (h : ∀ n ≥ start, f n = 0) :
    HasSum f (∑ j ∈ Finset.range start, f j) := by
  have hshift : (fun n => f (n + start)) = fun _ => 0 := by
    funext n
    exact h _ (by omega)
  have hz : HasSum (fun n => f (n + start)) 0 := by
    rw [hshift]
    exact hasSum_zero
  simpa only [add_zero] using hz.sum_range_add

private theorem majorizes_of_probability_convolution (p q shift : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpsum : HasSum p 1)
    (hq : ∀ n, 0 ≤ q n) (hqsum : HasSum q 1)
    (hs : ∀ n, 0 ≤ shift n) (hssum : HasSum shift 1)
    (hconv : ∀ n, (∑ j ∈ Finset.range (n + 1), p j * shift (n - j)) = q n) :
    photonSpectrumMajorizes p q := by
  let D (i j : ℕ) := if j ≤ i then shift (i - j) else 0
  refine ⟨hp, hpsum, hq, hqsum, D, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j ≤ i
    · simpa [D, h] using hs (i - j)
    · simp [D, h]
  · intro j
    have ht : HasSum (fun i => D (i + j) j) 1 := by
      have heq : (fun i => D (i + j) j) = shift := by
        funext i
        simp [D]
      simpa only [heq] using hssum
    have hzero : (∑ i ∈ Finset.range j, D i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hil : ¬ j ≤ i := by
        have := Finset.mem_range.mp hi
        omega
      simp [D, hil]
    have hfull := HasSum.sum_range_add (f := fun i => D i j) (k := j) ht
    rwa [hzero, zero_add] at hfull
  · intro i
    refine ⟨∑ j ∈ Finset.range (i + 1), D i j, hasSum_of_zero_tail (i + 1) ?_, ?_⟩
    · intro j hj
      have h : ¬ j ≤ i := by omega
      simp [D, h]
    · have heq : (∑ j ∈ Finset.range (i + 1), D i j) =
          ∑ j ∈ Finset.range (i + 1), shift j := by
        rw [← Finset.sum_range_reflect shift (i + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ i := by
          have := Finset.mem_range.mp hj
          omega
        simp [D, hj']
      rw [heq, ← hssum.tsum_eq]
      exact hssum.summable.sum_le_tsum _ (fun j _ => hs j)
  · intro i
    have hzero (j : ℕ) (hj : i + 1 ≤ j) : D i j * p j = 0 := by
      have h : ¬ j ≤ i := by omega
      simp [D, h]
    have hfull := hasSum_of_zero_tail (f := fun j => D i j * p j) (i + 1) hzero
    have heq : (∑ j ∈ Finset.range (i + 1), D i j * p j) = q i := by
      rw [← hconv]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ i := by
        have := Finset.mem_range.mp hj
        omega
      simp [D, hj', mul_comm]
    rwa [heq] at hfull

private noncomputable def scaledKernel (k l : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (PowerSeries.rescale lam (multiplierSeries k l))

private noncomputable def scaledKernelTerm (j : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (PowerSeries.rescale lam (multiplierTerm j))

private theorem scaledKernelTerm_zero (lam : ℝ) (n : ℕ) :
    scaledKernelTerm 0 lam n = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    simp [scaledKernelTerm, multiplierTerm, inverseSeries, PowerSeries.invOneSubPow_zero]
  · simp [scaledKernelTerm, multiplierTerm, inverseSeries, PowerSeries.invOneSubPow_zero,
      PowerSeries.coeff_one, h]

private theorem scaledKernelTerm_succ (j : ℕ) (lam : ℝ) (n : ℕ) :
    scaledKernelTerm (j + 1) lam n =
      if j + 1 ≤ n then lam ^ n * ((n - (j + 1) + j).choose j : ℝ) else 0 := by
  unfold scaledKernelTerm multiplierTerm
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [inverseSeries_coeff_succ]
  · simp

private theorem scaledKernelTerm_nonneg (j : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (n : ℕ) :
    0 ≤ scaledKernelTerm j lam n := by
  cases j
  · rw [scaledKernelTerm_zero]
    split_ifs <;> norm_num
  · rw [scaledKernelTerm_succ]
    split_ifs <;> positivity

private theorem scaledKernelTerm_summable (j : ℕ) {lam : ℝ} (hlt : ‖lam‖ < 1) :
    Summable (scaledKernelTerm j lam) := by
  cases j with
  | zero =>
    apply (hasSum_of_zero_tail 1 ?_).summable
    intro n hn
    rw [scaledKernelTerm_zero, ite_eq_right (by omega)]
  | succ j =>
    apply (summable_nat_add_iff (j + 1)).1
    have hterm (n : ℕ) : scaledKernelTerm (j + 1) lam (n + (j + 1)) =
        lam ^ (j + 1) * (((n + j).choose j : ℝ) * lam ^ n) := by
      rw [scaledKernelTerm_succ, ite_eq_left (by omega), Nat.add_sub_cancel, pow_add]
      ring
    simp_rw [hterm]
    exact (summable_choose_mul_geometric_of_norm_lt_one j hlt).mul_left _

private theorem scaledKernel_eq_sum (k l : ℕ) (lam : ℝ) (n : ℕ) :
    scaledKernel k l lam n = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) * scaledKernelTerm j lam n := by
  unfold scaledKernel multiplierSeries scaledKernelTerm
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  ring

private theorem scaledKernel_nonneg (k l : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (n : ℕ) :
    0 ≤ scaledKernel k l lam n := by
  rw [scaledKernel_eq_sum]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (scaledKernelTerm_nonneg j h0 n)

private theorem scaledKernel_positive_at_zero (k l : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) :
    0 < scaledKernel k l lam 0 := by
  rw [scaledKernel_eq_sum]
  have h := Finset.single_le_sum (f := fun j =>
    ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) * scaledKernelTerm j lam 0)
    (fun j _ => mul_nonneg (by positivity) (scaledKernelTerm_nonneg j h0 0))
    (Finset.mem_range.mpr (Nat.succ_pos k))
  simp [scaledKernelTerm_zero] at h
  linarith

private theorem scaledKernel_summable (k l : ℕ) {lam : ℝ} (hlt : ‖lam‖ < 1) :
    Summable (scaledKernel k l lam) := by
  rw [show scaledKernel k l lam = (fun n => ∑ j ∈ Finset.range (k + 1),
    ((k.choose j : ℝ) * ((j + l).choose l : ℝ)) * scaledKernelTerm j lam n) from
      funext (scaledKernel_eq_sum k l lam)]
  exact summable_sum (s := Finset.range (k + 1))
    (fun j _ => (scaledKernelTerm_summable j hlt).mul_left _)

private theorem base_weight_summable (l : ℕ) {lam : ℝ} (hlt : ‖lam‖ < 1) :
    Summable (photonAdditionWeight 0 l lam) := by
  change Summable (fun n => photonAdditionWeight 0 l lam n)
  simpa [photonAdditionWeight, mul_comm] using
    summable_choose_mul_geometric_of_norm_lt_one l hlt

private theorem weight_convolution (k l n : ℕ) (lam : ℝ) :
    (∑ j ∈ Finset.range (n + 1),
      photonAdditionWeight 0 l lam j * scaledKernel k l lam (n - j)) =
      photonAdditionWeight k l lam n := by
  rw [← coeff_source_product_scaled, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j _
  simp [PowerSeries.coeff_rescale, inverseSeries_coeff_succ, scaledKernel, photonAdditionWeight]

private theorem weight_nonneg (k l : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (n : ℕ) :
    0 ≤ photonAdditionWeight k l lam n := by
  unfold photonAdditionWeight
  positivity

private theorem normalize_summable_weights {a : ℕ → ℝ}
    (hs : Summable a) (h0 : 0 < ∑' n, a n) :
    HasSum (fun n => a n / ∑' j, a j) 1 := by
  simpa only [div_self h0.ne'] using hs.hasSum.div_const (∑' j, a j)

theorem wishpool_solution : wishpool_target_prop := by
  intro k l lam h0 h1
  have hlt : ‖lam‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  let a := photonAdditionWeight 0 l lam
  let b := scaledKernel k l lam
  let s := photonAdditionWeight k l lam
  let A := ∑' n, a n
  let B := ∑' n, b n
  let S := ∑' n, s n
  have ha (n : ℕ) : 0 ≤ a n := weight_nonneg 0 l h0 n
  have hb (n : ℕ) : 0 ≤ b n := scaledKernel_nonneg k l h0 n
  have hsa : Summable a := base_weight_summable l hlt
  have hsb : Summable b := scaledKernel_summable k l hlt
  have ha0 : 0 < A := by
    have hlo := hsa.le_tsum 0 (fun n _ => ha n)
    have hzero : a 0 = 1 := by simp [a, photonAdditionWeight]
    linarith [hlo, hzero]
  have hb0 : 0 < B :=
    (scaledKernel_positive_at_zero k l h0).trans_le (hsb.le_tsum 0 (fun n _ => hb n))
  have han : Summable (fun n => ‖a n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using hsa
  have hbn : Summable (fun n => ‖b n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb _)] using hsb
  have hproduct : HasSum s (A * B) := by
    have h := hasSum_sum_range_mul_of_summable_norm' han hsa hbn hsb
    simpa only [a, b, weight_convolution] using h
  have hS : S = A * B := hproduct.tsum_eq
  have hS0 : 0 < S := hS ▸ mul_pos ha0 hb0
  change photonSpectrumMajorizes (fun n => a n / A) (fun n => s n / S)
  refine majorizes_of_probability_convolution _ _ (fun n => b n / B)
    (fun n => div_nonneg (ha n) ha0.le) (normalize_summable_weights hsa ha0)
    (fun n => div_nonneg (weight_nonneg k l h0 n) hS0.le)
    (normalize_summable_weights hproduct.summable hS0)
    (fun n => div_nonneg (hb n) hb0.le) (normalize_summable_weights hsb hb0) ?_
  intro n
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  rw [show (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) = s n from
    weight_convolution k l n lam, hS]
