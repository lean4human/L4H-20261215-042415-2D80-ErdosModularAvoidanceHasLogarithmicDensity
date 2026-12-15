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
Pinned source https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/Survivors.lean
Adapted for the Lean4Human proof workspace.
-/

import Erdos486.Statement


/-!
Delayed congruence survivors

Elementary pointwise facts about the strict activation condition in Erdős
Problem 486.
-/

open Set

namespace Erdos486

theorem pos_of_mem_survivors {A : Set ℕ}
    {X : (n : A) → Set (ZMod (n : ℕ))} {m : ℕ}
    (hm : m ∈ survivors A X) : 0 < m :=
  hm.1

theorem not_mem_survivors_of_assigned {A : Set ℕ}
    {X : (n : A) → Set (ZMod (n : ℕ))} {n : A} {m : ℕ}
    (hnm : (n : ℕ) < m) (hm : (m : ZMod (n : ℕ)) ∈ X n) :
    m ∉ survivors A X := by
  intro hs
  exact (hs.2 n hnm) hm

theorem mem_survivors_congr_below {A : Set ℕ}
    {X Y : (n : A) → Set (ZMod (n : ℕ))} {x m : ℕ}
    (hrows : ∀ n : A, (n : ℕ) < x → X n = Y n) (hmx : m < x) :
    m ∈ survivors A X ↔ m ∈ survivors A Y := by
  constructor
  · rintro ⟨hm, hX⟩
    refine ⟨hm, fun n hnm hmem => ?_⟩
    rw [← hrows n (hnm.trans hmx)] at hmem
    exact hX n hnm hmem
  · rintro ⟨hm, hY⟩
    refine ⟨hm, fun n hnm hmem => ?_⟩
    rw [hrows n (hnm.trans hmx)] at hmem
    exact hY n hnm hmem

theorem logSum_congr_below {B C : Set ℕ} {x : ℝ}
    (h : ∀ m : ℕ, (m : ℝ) < x → (m ∈ B ↔ m ∈ C)) :
    logSum B x = logSum C x := by
  classical
  unfold logSum
  apply Finset.sum_congr rfl
  intro m _
  by_cases hmx : (m : ℝ) < x
  · have hmem := h m hmx
    by_cases hmB : m ∈ B
    · have hmC : m ∈ C := hmem.mp hmB
      simp [hmx, hmB, hmC]
    · have hmC : m ∉ C := fun hm => hmB (hmem.mpr hm)
      simp [hmx, hmB, hmC]
  · simp only [hmx, and_false, ↓reduceIte]

theorem logAverage_congr_below {B C : Set ℕ} {x : ℝ}
    (h : ∀ m : ℕ, (m : ℝ) < x → (m ∈ B ↔ m ∈ C)) :
    logAverage B x = logAverage C x := by
  rw [logAverage, logAverage, logSum_congr_below h]

end Erdos486
