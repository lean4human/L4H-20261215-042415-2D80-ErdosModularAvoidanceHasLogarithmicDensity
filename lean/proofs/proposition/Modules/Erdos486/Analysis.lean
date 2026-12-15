/-
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Shouqiao Wang's formalization in the Lean 4.33 port by Boris Alexeev.
Pinned source https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/Analysis.lean
Adapted for the Lean4Human proof workspace.
-/

import Erdos486.Statement


/-!
Elementary analysis for Erdős Problem 486

This file records a criterion that rules out a finite limit at infinity when
two cofinal sequences force a fixed gap between function values.
-/

open Filter

namespace Erdos486

/-- A real-valued function cannot have a finite limit at `atTop` if its values
along one cofinal sequence are at least `high`, while its values along another
cofinal sequence are at most `low`, for `low < high`. -/
theorem not_tendsto_atTop_of_cofinal_ge_of_cofinal_le
    (f : ℝ → ℝ) {low high : ℝ} (hlow_high : low < high)
    (upper lower : ℕ → ℝ)
    (hupper_cofinal : Tendsto upper atTop atTop)
    (hlower_cofinal : Tendsto lower atTop atTop)
    (hupper : ∀ n, high ≤ f (upper n))
    (hlower : ∀ n, f (lower n) ≤ low) :
    ∀ d : ℝ, ¬Tendsto f atTop (nhds d) := by
  intro d hf
  have hhigh_d : high ≤ d :=
    ge_of_tendsto' (hf.comp hupper_cofinal) hupper
  have hd_low : d ≤ low :=
    le_of_tendsto' (hf.comp hlower_cofinal) hlower
  exact (not_le_of_gt hlow_high) (hhigh_d.trans hd_low)

/-- A specialization of
`not_tendsto_atTop_of_cofinal_ge_of_cofinal_le` to logarithmic averages. -/
theorem not_hasLogDensity_of_cofinal_ge_of_cofinal_le
    (B : Set ℕ) {low high : ℝ} (hlow_high : low < high)
    (upper lower : ℕ → ℝ)
    (hupper_cofinal : Tendsto upper atTop atTop)
    (hlower_cofinal : Tendsto lower atTop atTop)
    (hupper : ∀ n, high ≤ logAverage B (upper n))
    (hlower : ∀ n, logAverage B (lower n) ≤ low) :
    ∀ d : ℝ, ¬HasLogDensity B d := by
  exact not_tendsto_atTop_of_cofinal_ge_of_cofinal_le
    (logAverage B) hlow_high upper lower hupper_cofinal hlower_cofinal hupper hlower

end Erdos486
