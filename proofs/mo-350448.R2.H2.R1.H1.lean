import OMAReductions.R_mo_350448_R2_H2_R1
import Mathlib

-- Step mo-350448.R2.H2.R1.H1: hypothesis H1 of reduction mo-350448.R2.H2.R1
-- (the known upper constant for Sidon sets in finite groups)

/-!
Cut a Sidon set S into two disjoint parts A and B of sizes floor(s/2) and s - floor(s/2).
Multiplication is injective on A x B: if a b = a' b' with (a, b) /= (a', b') then a, b, a', b'
are four distinct elements of S (cancellation rules out a = a' or b = b', and A, B are
disjoint), contradicting the Sidon property. Hence floor(s/2) (s - floor(s/2)) <= |G|, which
gives s^2 <= 9 |G| (small s handled directly since |G| >= 1). Take b = 3.
-/

namespace OMA.P_mo_350448_R2_H2_R1_H1
open OMA.S_mo_350448

lemma sidon_sq_le {G : Type} [Group G] [Fintype G] (S : Finset G) (hS : IsSidonSubset S) :
    S.card ^ 2 ≤ 3 ^ 2 * Fintype.card G := by
  classical
  have hG : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq (s := S) (n := S.card / 2)
    (Nat.div_le_self _ _)
  set B := S \ A with hB
  have hBc : B.card = S.card - S.card / 2 := by
    rw [hB, Finset.card_sdiff_of_subset hAS, hAc]
  have hinj : Set.InjOn (fun p : G × G => p.1 * p.2) ((A ×ˢ B : Finset (G × G)) : Set (G × G)) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hq
    simp only at h
    obtain ⟨ha, hb⟩ := hp
    obtain ⟨ha', hb'⟩ := hq
    have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
    have hb'S : b' ∈ S := (Finset.mem_sdiff.mp hb').1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hb'A : b' ∉ A := (Finset.mem_sdiff.mp hb').2
    by_cases e1 : a = a'
    · subst e1
      exact Prod.ext rfl (mul_left_cancel h)
    · by_cases e2 : b = b'
      · subst e2
        exact Prod.ext (mul_right_cancel h) rfl
      · exfalso
        have n1 : a ≠ b := fun e => hbA (e ▸ ha)
        have n2 : a ≠ b' := fun e => hb'A (e ▸ ha)
        have n3 : b ≠ a' := fun e => hbA (e ▸ ha')
        have n4 : a' ≠ b' := fun e => hb'A (e ▸ ha')
        exact hS a (hAS ha) b hbS a' (hAS ha') b' hb'S n1 e1 n2 n3 e2 n4 h
  have hcard : (A ×ˢ B).card ≤ (Finset.univ : Finset G).card :=
    Finset.card_le_card_of_injOn (fun p : G × G => p.1 * p.2)
      (fun p _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_univ, hAc, hBc] at hcard
  set s := S.card
  by_cases hs : s ≤ 3
  · have : s ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hs 2
    nlinarith
  · have h1 : s ≤ 3 * (s / 2) := by omega
    have h2 : s ≤ 3 * (s - s / 2) := by omega
    have := Nat.mul_le_mul h1 h2
    calc s ^ 2 = s * s := sq s
      _ ≤ 3 * (s / 2) * (3 * (s - s / 2)) := this
      _ = 3 ^ 2 * ((s / 2) * (s - s / 2)) := by ring
      _ ≤ 3 ^ 2 * Fintype.card G := Nat.mul_le_mul_left _ hcard

end OMA.P_mo_350448_R2_H2_R1_H1

open OMA.S_mo_350448 OMA.P_mo_350448_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_350448_R2_H2_R1.H1 := by
  refine ⟨3, by norm_num, fun G _ _ => ?_⟩
  classical
  let T : Set ℕ := {k : ℕ | ∃ S : Finset G, S.card = k ∧ IsSidonSubset S}
  have hne : T.Nonempty := ⟨0, ∅, rfl, by intro a ha; simp at ha⟩
  have hbdd : BddAbove T := ⟨Fintype.card G, by
    rintro k ⟨S, rfl, -⟩
    exact Finset.card_le_univ S⟩
  obtain ⟨S, hSc, hS⟩ : ∃ S : Finset G, S.card = Sid G ∧ IsSidonSubset S := Nat.sSup_mem hne hbdd
  rw [← hSc]
  exact sidon_sq_le S hS
