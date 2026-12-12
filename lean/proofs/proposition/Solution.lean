import Target

open scoped BigOperators

private theorem ncard_eq_indicator_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {u | p u}.ncard = ∑ u, (if p u then (1 : ℕ) else 0) := by
  classical
  have hset : (↑(Finset.univ.filter p) : Set (Fin n)) = {u | p u} := by
    ext u
    simp
  calc
    _ = (↑(Finset.univ.filter p) : Set (Fin n)).ncard := congrArg Set.ncard hset.symm
    _ = (Finset.univ.filter p).card := Set.ncard_coe_finset _
    _ = _ := (Finset.sum_boole p Finset.univ).symm

private theorem paired_cycle_count {n i : ℕ} (dY dR : Bool)
    (f : Fin n → VegaVertex i) (ha : ∀ u, VegaAllowed dY dR (f u))
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    VegaDegree dY dR f (.cycleY j) + VegaDegree dY dR f (.cycleX k) +
      VegaBorderSize f t + VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY k) = n := by
  classical
  unfold VegaDegree VegaBorderSize VegaClassSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _u : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      cases t <;> cases j <;> cases k <;>
        simp_all only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false]
      all_goals
        have hu := ha u
        clear ha
        cases hf : f u <;>
          simp_all [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor]
      all_goals (rename_i c; cases c <;> simp_all)
    _ = n := by simp

private theorem paired_cycle_identity {n i : ℕ} (dY dR : Bool)
    (f : Fin n → VegaVertex i) (ha : ∀ u, VegaAllowed dY dR (f u))
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    (VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY k) : ℚ) =
      (n : ℚ) / 3 - VegaBorderSize f t -
        VegaSlack dY dR f (.cycleY j) - VegaSlack dY dR f (.cycleX k) := by
  have h := congrArg (fun a : ℕ => (a : ℚ)) (paired_cycle_count dY dR f ha t j k htj htk hjk)
  push_cast at h
  unfold VegaSlack
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i _ dY dR f h t j k htj htk hjk
  exact ⟨paired_cycle_identity dY dR f h.1 t j k htj htk hjk,
    paired_cycle_identity dY dR f h.1 t k j htk htj hjk.symm⟩
