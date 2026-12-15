import Mathlib

def wishpool_target_prop : Prop := (
by
  classical
  exact
    ∀ X : (n : ℕ) → Set (ZMod n),
      ∃ d : ℝ,
        Filter.Tendsto
          (fun x : ℝ =>
            (Finset.sum
              ((Finset.range (Nat.ceil x)).filter
                (fun m : ℕ => 0 < m ∧
                  ∀ n : ℕ, 0 < n → n < m → (m : ZMod n) ∉ X n))
              (fun m : ℕ => (1 : ℝ) / (m : ℝ))) / Real.log x)
          Filter.atTop (nhds d)
)
