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
Pinned source https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos486/BiasedGeometry.lean
Adapted for the Lean4Human proof workspace.
-/

import Erdos486.BiasedSkeleton
import Erdos486.BlockInterface


/-! Dyadic geometry supplied by the biased arithmetic skeleton -/

namespace Erdos486

/-- Any subset selector produces valid global dyadic geometry above an
arbitrary cutoff at least `400`.  The cutoff can therefore be enlarged until
the summable footprint tail is below the global error budget. -/
noncomputable def biasedGeometryAbove (firstScale : ℕ) (hfirst : 400 ≤ firstScale)
    (selector : (j : ℕ) → ℕ → Finset (Fin (biasedK j))) :
    DyadicBlockGeometry where
  firstScale := firstScale
  endpoints := biasedEndpoints
  modulus j m := biasedModulus j (selector j m)
  endpoint_lower hj hm := by
    simpa [dyadicNat] using (biasedEndpoint_bounds (hfirst.trans hj) hm).1
  endpoint_upper hj hm := by
    simpa [dyadicNat] using (biasedEndpoint_bounds (hfirst.trans hj) hm).2
  modulus_pos _ _ := biasedModulus_pos _ _
  modulus_lower hj _ := by
    simpa [dyadicNat] using (biasedModulus_bounds (hfirst.trans hj) _).1
  modulus_upper hj _ := by
    simpa [dyadicNat] using (biasedModulus_bounds (hfirst.trans hj) _).2
  enough_endpoints hj := by
    simpa [dyadicNat] using biasedEndpoints_enough (hfirst.trans hj)

/-- The basic geometry with the explicit arithmetic cutoff `400`. -/
noncomputable def biasedGeometry
    (selector : (j : ℕ) → ℕ → Finset (Fin (biasedK j))) :
    DyadicBlockGeometry :=
  biasedGeometryAbove 400 le_rfl selector

end Erdos486
