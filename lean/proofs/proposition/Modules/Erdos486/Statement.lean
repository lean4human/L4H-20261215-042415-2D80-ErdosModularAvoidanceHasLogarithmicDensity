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
Pinned source https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/Statement.lean
Adapted for the Lean4Human proof workspace.
-/

import Mathlib


/-!
Erdős Problem 486: exact statement

The activation condition is strict: a modulus `n` constrains `m` only when
`n < m`.  Keeping `A` explicit makes the quantifiers match the original
problem verbatim.
-/

open Filter Set

namespace Erdos486

/-- The positive integers surviving the delayed congruence system `(A, X)`.
The subtype index says that residue sets are supplied exactly for moduli in `A`.
-/
def survivors (A : Set ℕ) (X : (n : A) → Set (ZMod (n : ℕ))) : Set ℕ :=
  {m | 0 < m ∧ ∀ n : A, (n : ℕ) < m → (m : ZMod (n : ℕ)) ∉ X n}

/-- The logarithmic counting sum below a real cutoff. -/
noncomputable def logSum (B : Set ℕ) (x : ℝ) : ℝ :=
  by
    classical
    exact ∑ m ∈ Finset.range ⌈x⌉₊,
      if m ∈ B ∧ (m : ℝ) < x then (m : ℝ)⁻¹ else 0

/-- The normalized logarithmic average used in Erdős Problem 486. -/
noncomputable def logAverage (B : Set ℕ) (x : ℝ) : ℝ :=
  logSum B x / Real.log x

/-- A set has logarithmic density `d` in the exact normalization of the problem. -/
def HasLogDensity (B : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (logAverage B) atTop (nhds d)

/-- The original yes/no assertion in Erdős Problem 486. -/
def Erdos486Assertion : Prop :=
  ∀ (A : Set ℕ) (X : (n : A) → Set (ZMod (n : ℕ))), 0 ∉ A →
    ∃ d : ℝ, HasLogDensity (survivors A X) d

/-- The quantitative strengthening claimed in the accompanying manuscript. -/
def QuantitativeCounterexample : Prop :=
  ∃ (A : Set ℕ), A.Infinite ∧ 0 ∉ A ∧
    ∃ X : (n : A) → Set (ZMod (n : ℕ)),
      let B := survivors A X
      (¬ ∃ d : ℝ, HasLogDensity B d) ∧
      liminf (logAverage B) atTop ≤ (177 : ℝ) / 200 ∧
      (49 : ℝ) / 50 ≤ limsup (logAverage B) atTop

theorem quantitativeCounterexample_not_assertion :
    QuantitativeCounterexample → ¬Erdos486Assertion := by
  rintro ⟨A, _, hA, X, hnone, _, _⟩ hall
  exact hnone (hall A X hA)

end Erdos486
