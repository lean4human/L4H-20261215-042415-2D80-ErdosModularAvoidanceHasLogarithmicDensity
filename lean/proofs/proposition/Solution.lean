import Target
import Erdos486.Main

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro hall
  unfold wishpool_target_prop at hall
  refine Erdos486.erdos486_negative ?_
  intro A X hA
  let extended : (n : ℕ) → Set (ZMod n) :=
    fun n => if hn : n ∈ A then X ⟨n, hn⟩ else ∅
  obtain ⟨d, hd⟩ := hall extended
  have hmem (m : ℕ) :
      (0 < m ∧ ∀ n : ℕ, 0 < n → n < m → (m : ZMod n) ∉ extended n) ↔
        m ∈ Erdos486.survivors A X := by
    change _ ↔ (0 < m ∧ ∀ n : A, (n : ℕ) < m → (m : ZMod (n : ℕ)) ∉ X n)
    constructor
    · rintro ⟨hm, havoid⟩
      refine ⟨hm, fun n hnm => ?_⟩
      have hn0 : 0 < (n : ℕ) :=
        Nat.pos_of_ne_zero (fun heq => hA (heq ▸ n.property))
      simpa only [extended, dif_pos n.property] using havoid n hn0 hnm
    · rintro ⟨hm, havoid⟩
      refine ⟨hm, fun n _ hnm => ?_⟩
      by_cases hn : n ∈ A
      · simpa only [extended, dif_pos hn] using havoid ⟨n, hn⟩ hnm
      · simp [extended, hn]
  refine ⟨d, ?_⟩
  change Filter.Tendsto (Erdos486.logAverage (Erdos486.survivors A X))
    Filter.atTop (nhds d)
  refine Filter.Tendsto.congr (fun x => ?_) hd
  unfold Erdos486.logAverage Erdos486.logSum
  rw [Finset.sum_filter]
  apply congrArg (fun numerator : ℝ => numerator / Real.log x)
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hmx : (m : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hm)
  by_cases hsurvives : m ∈ Erdos486.survivors A X
  · rw [if_pos ((hmem m).2 hsurvives), if_pos ⟨hsurvives, hmx⟩, one_div]
  · have hmiss : ¬ (m ∈ Erdos486.survivors A X ∧ (m : ℝ) < x) :=
      fun h => hsurvives h.1
    rw [if_neg (mt (hmem m).1 hsurvives), if_neg hmiss]
