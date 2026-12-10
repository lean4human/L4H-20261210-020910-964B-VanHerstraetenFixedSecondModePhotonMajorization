import Mathlib

/-- Squared Schmidt amplitudes for ideal photon addition, up to a factor
    independent of the Schmidt index. -/
noncomputable def photonAdditionWeight (k l : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam ^ n * ((n + k).choose k : ℝ) * ((n + l).choose l : ℝ)

/-- The normalized spectrum in Schmidt index order. -/
noncomputable def photonAdditionSpectrum (k l : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  photonAdditionWeight k l lam n / (∑' m : ℕ, photonAdditionWeight k l lam m)

/-- Section I of arXiv:2312.02066v2 defines p ≻ q by q = Dp for a
    nonnegative matrix D with unit column sums and row sums at most one. -/
def photonSpectrumMajorizes (p q : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
  (∀ n : ℕ, 0 ≤ q n) ∧ HasSum q 1 ∧
  ∃ D : ℕ → ℕ → ℝ,
    (∀ i j : ℕ, 0 ≤ D i j) ∧
    (∀ j : ℕ, HasSum (fun i : ℕ => D i j) 1) ∧
    (∀ i : ℕ, ∃ s : ℝ, HasSum (fun j : ℕ => D i j) s ∧ s ≤ 1) ∧
    (∀ i : ℕ, HasSum (fun j : ℕ => D i j * p j) (q i))

/-- The fixed-second-mode comparison raised in Section V. -/
def wishpool_target_prop : Prop :=
  ∀ (k l : ℕ) (lam : ℝ), 0 ≤ lam → lam < 1 →
    photonSpectrumMajorizes (photonAdditionSpectrum 0 l lam)
      (photonAdditionSpectrum k l lam)
