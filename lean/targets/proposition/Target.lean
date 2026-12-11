import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 8 < n →
    let p : ℝ := Real.exp (-(800 : ℝ) / (22 * (n : ℝ)))
    let ready : (Fin n → ℕ) → List ℕ :=
      fun failures => List.ofFn (fun i => (failures i).succ)
    let merge : List ℕ → ℕ → List ℕ :=
      fun xs i =>
        xs.take i ++ max (xs[i]?.getD 0) (xs[i + 1]?.getD 0) :: xs.drop (i + 2)
    let swapCost : List ℕ → ℕ → ℕ :=
      fun xs i =>
        max (xs[i]?.getD 0) (xs[i + 1]?.getD 0) -
          min (xs[i]?.getD 0) (xs[i + 1]?.getD 0)
    let greedyStep : List ℕ → ℕ → Prop :=
      fun xs i =>
        i + 1 < xs.length ∧ ∀ j, j + 1 < xs.length →
          max (xs[i]?.getD 0) (xs[i + 1]?.getD 0) ≤
            max (xs[j]?.getD 0) (xs[j + 1]?.getD 0)
    let greedyRun : List ℕ → List ℕ → Prop :=
      fun xs history =>
        history.foldr (fun i rest ys => greedyStep ys i ∧ rest (merge ys i))
          (fun ys => ys.length ≤ 1) xs
    let runCost : List ℕ → List ℕ → ℕ :=
      fun xs history =>
        history.foldr (fun i rest ys => swapCost ys i + rest (merge ys i))
          (fun _ => 0) xs
    ∀ (histories : (Fin n → ℕ) → List ℕ),
      (∀ failures, greedyRun (ready failures) (histories failures)) →
      let weightedCost : (Fin n → ℕ) → ℝ :=
        fun failures =>
          (runCost (ready failures) (histories failures) : ℝ) *
            (Finset.univ : Finset (Fin n)).prod (fun i => p * (1 - p) ^ failures i)
      Summable weightedCost ∧ tsum weightedCost < ((n - 1 : ℕ) : ℝ) / p
