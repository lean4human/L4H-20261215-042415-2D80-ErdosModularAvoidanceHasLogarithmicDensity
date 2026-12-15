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
Pinned source https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/BiasedAnchorTail.lean
Adapted for the Lean4Human proof workspace.
-/

import Erdos486.BiasedCandidateGeometry
import Erdos486.ColoringEnumeration
import Erdos486.FourColorTail
import Erdos486.FiniteAveraging


/-!
The bad-anchor tail for biased colourings

The anchor coordinates at a fixed residue are distinct.  Splitting a biased
colouring into its restriction to those coordinates and the complementary
coordinates therefore identifies the bad-anchor event with `fourColorTail`.
-/

namespace Erdos486

noncomputable section

/-- The anchor coordinates at any fixed scale and residue representative are
pairwise distinct. -/
theorem biasedAnchor_injective (j x : ℕ) :
    Function.Injective (biasedAnchor j x) := by
  intro i i' hii'
  simpa [biasedAnchor, endpointCoordinate] using congrArg Sigma.fst hii'

/-- The uniform rational average of the indicator that more than twice the
biased radius many anchor coordinates are black. -/
theorem biasedBadAnchorAverage_le (j : ℕ)
    (x : ZMod (biasedPeriod j)) :
    fintypeAverage
        (fun c : BiasedColoring j ↦
          if 2 * biasedRadius j <
              anchorBlackCount (biasedAnchor j x.val) c then
            (1 : ℚ)
          else 0) ≤
      ((125 : ℚ) / 128) ^ (2 * biasedRadius j) := by
  classical
  let anchor : Fin (biasedK j) ↪ BiasedCoordinate j :=
    ⟨biasedAnchor j x.val, biasedAnchor_injective j x.val⟩
  let split := oracleColoringEquiv anchor
  have hrestrict
      (c : FourColoring (Fin (biasedK j)) ×
        FourColoring (EmbeddingComplement anchor))
      (i : Fin (biasedK j)) :
      split c (biasedAnchor j x.val i) = c.1 i := by
    change split c (anchor i) = c.1 i
    simp [split]
  have hcount
      (c : FourColoring (Fin (biasedK j)) ×
        FourColoring (EmbeddingComplement anchor)) :
      anchorBlackCount (biasedAnchor j x.val) (split c) =
        blackCount c.1 := by
    unfold anchorBlackCount blackCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hrestrict c i]
  calc
    fintypeAverage
        (fun c : BiasedColoring j ↦
          if 2 * biasedRadius j <
              anchorBlackCount (biasedAnchor j x.val) c then
            (1 : ℚ)
          else 0) =
        fintypeAverage
          (fun c : FourColoring (Fin (biasedK j)) ×
              FourColoring (EmbeddingComplement anchor) ↦
            if 2 * biasedRadius j <
                anchorBlackCount (biasedAnchor j x.val) (split c) then
              (1 : ℚ)
            else 0) := by
      exact (fintypeAverage_comp_equiv split _).symm
    _ = fintypeAverage
          (fun c : FourColoring (Fin (biasedK j)) ×
              FourColoring (EmbeddingComplement anchor) ↦
            if 2 * biasedRadius j < blackCount c.1 then
              (1 : ℚ)
            else 0) := by
      apply congrArg fintypeAverage
      funext c
      rw [hcount c]
    _ = fintypeAverage
          (fun c : FourColoring (Fin (biasedK j)) ↦
            if 2 * biasedRadius j < blackCount c then
              (1 : ℚ)
            else 0) := by
      exact fintypeAverage_prod_fst
        (α := FourColoring (Fin (biasedK j)))
        (β := FourColoring (EmbeddingComplement anchor))
        (fun c : FourColoring (Fin (biasedK j)) ↦
          if 2 * biasedRadius j < blackCount c then (1 : ℚ) else 0)
    _ = ((fourColorTail (ι := Fin (biasedK j)) (biasedRadius j)).card : ℚ) /
          Fintype.card (FourColoring (Fin (biasedK j))) := by
      have htail :
          (Finset.univ.filter fun c : FourColoring (Fin (biasedK j)) ↦
            2 * biasedRadius j < blackCount c) =
            fourColorTail (ι := Fin (biasedK j)) (biasedRadius j) := by
        ext c
        simp [fourColorTail]
      rw [fintypeAverage, Finset.sum_boole, htail]
    _ ≤ ((125 : ℚ) / 128) ^ (2 * biasedRadius j) := by
      have htail := fourColorTail_ratio_le_rat
        (ι := Fin (biasedK j)) (biasedRadius j) (by rw [Fintype.card_fin, biasedK])
      simpa only [Fintype.card_eq_nat_card] using htail

end

end Erdos486
