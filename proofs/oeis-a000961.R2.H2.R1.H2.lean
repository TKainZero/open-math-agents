import OMAReductions.R_oeis_a000961_R2_H2_R1
import Mathlib

/- Induction on T: with P = ∏ r, Q = ∏ (r-1), S = ∑_r ∏_{q≠r} q, inserting a ≥ 1 gives
a*P ≤ (a-1)*Q + (P + a*S), which follows from P ≤ Q + S, a ≥ 1 and S ≥ 0. -/
theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  have key : ∀ T : Finset ℕ, (∀ r ∈ T, 1 ≤ r) →
      (∏ r ∈ T, (r : ℤ)) ≤
        (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro h1
      have hT : ∀ r ∈ T, 1 ≤ r := fun r hr => h1 r (Finset.mem_insert_of_mem hr)
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast h1 a (Finset.mem_insert_self a T)
      have IH := ih hT
      have hsum : ∑ r ∈ insert a T, ∏ q ∈ (insert a T).erase r, (q : ℤ) =
          (∏ q ∈ T, (q : ℤ)) + (a : ℤ) * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        have hne : r ≠ a := fun h => ha (h ▸ hr)
        rw [Finset.erase_insert_of_ne (Ne.symm hne), Finset.prod_insert]
        intro hm; exact ha (Finset.mem_of_mem_erase hm)
      have hS : (0 : ℤ) ≤ ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
        Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun q _ => by positivity
      rw [hsum, Finset.prod_insert ha, Finset.prod_insert ha]
      nlinarith
  intro T _ hall
  exact key T fun r hr => (hall r hr).1.one_lt.le
