import OMAReductions.R_mo_329902_R1
import Mathlib

-- Step mo-329902.R1.H2: hypothesis H2 of reduction mo-329902.R1
-- (finite intersections of principal localizations in the fraction field of a UFD)

/-!
Take f to be an iterated gcd of the cover parameters (built by induction on the finset).
Then f divides every g, and any d with d ∣ g ^ n_g for every g divides some power of f
(gcd (a^m) (b^n) ∣ gcd a (b^n) ^ m ∣ (gcd a b ^ n) ^ m).
For x = num / den reduced, x * g ^ n is integral iff den ∣ g ^ n (den is coprime to num),
so x lies in every R[1/g] iff den divides a power of every g iff den divides a power of f.
-/

namespace OMA.P_mo_329902_R1_H2

lemma gcd_cover {R : Type} [CommRing R] [IsDomain R] [GCDMonoid R]
    (t : Finset R) (ht : t.Nonempty) (h0 : ∀ g ∈ t, g ≠ 0) :
    ∃ f : R, f ≠ 0 ∧ (∀ g ∈ t, f ∣ g) ∧
      ∀ d : R, (∀ g ∈ t, ∃ n : ℕ, d ∣ g ^ n) → ∃ N : ℕ, d ∣ f ^ N := by
  classical
  induction t using Finset.cons_induction with
  | empty => exact absurd ht (Finset.not_nonempty_empty)
  | cons a s has ih =>
    have ha0 : a ≠ 0 := h0 a (Finset.mem_cons_self a s)
    have hs0 : ∀ g ∈ s, g ≠ 0 := fun g hg => h0 g (Finset.mem_cons.mpr (Or.inr hg))
    rcases s.eq_empty_or_nonempty with hse | hsn
    · subst hse
      refine ⟨a, ha0, ?_, ?_⟩
      · intro g hg
        rw [Finset.mem_cons] at hg
        rcases hg with rfl | hg
        · exact dvd_rfl
        · simp at hg
      · intro d hd
        obtain ⟨n, hn⟩ := hd a (Finset.mem_cons_self a _)
        exact ⟨n, hn⟩
    · obtain ⟨f', hf'0, hf'd, hf'p⟩ := ih hsn hs0
      refine ⟨gcd a f', ?_, ?_, ?_⟩
      · intro h
        exact ha0 ((gcd_eq_zero_iff a f').mp h).1
      · intro g hg
        rw [Finset.mem_cons] at hg
        rcases hg with rfl | hg
        · exact gcd_dvd_left _ _
        · exact (gcd_dvd_right _ _).trans (hf'd g hg)
      · intro d hd
        obtain ⟨m, hm⟩ := hd a (Finset.mem_cons_self a _)
        obtain ⟨N, hN⟩ := hf'p d (fun g hg => hd g (Finset.mem_cons.mpr (Or.inr hg)))
        refine ⟨N * m, ?_⟩
        have h1 : d ∣ gcd (a ^ m) (f' ^ N) := dvd_gcd hm hN
        have h2 : gcd (a ^ m) (f' ^ N) ∣ gcd a (f' ^ N) ^ m := gcd_pow_left_dvd_pow_gcd
        have h3 : gcd a (f' ^ N) ∣ gcd a f' ^ N := gcd_pow_right_dvd_pow_gcd
        rw [pow_mul]
        exact h1.trans (h2.trans (pow_dvd_pow_of_dvd h3 m))

end OMA.P_mo_329902_R1_H2

open OMA.P_mo_329902_R1_H2 in
theorem OMA.solution : OMA.R_mo_329902_R1.H2 := by
  intro R _ _ _ t htn ht0
  classical
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨f, hf0, hfd, hfp⟩ := gcd_cover t htn ht0
  refine ⟨f, hf0, hfd, ?_⟩
  intro x
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set u : R := IsFractionRing.num R x with hu
  set d : R := (IsFractionRing.den R x : R) with hd
  have hx : x * algebraMap R K d = algebraMap R K u := by
    have := IsFractionRing.mk'_num_den' R x
    have hd0 : algebraMap R K d ≠ 0 := by
      intro h
      have : d = 0 := hinj (by rw [h, map_zero])
      exact nonZeroDivisors.coe_ne_zero _ this
    rw [← this, div_mul_cancel₀ _ hd0]
  have hrel : IsRelPrime u d := IsFractionRing.num_den_reduced R x
  -- x * c^n integral iff d ∣ c^n
  have key : ∀ c : R, ∀ n : ℕ, (∃ a : R, x * (algebraMap R K c) ^ n = algebraMap R K a) ↔
      d ∣ c ^ n := by
    intro c n
    constructor
    · rintro ⟨a, ha⟩
      have : u * c ^ n = a * d := by
        apply hinj
        rw [map_mul, map_mul, map_pow, ← hx, ← ha]
        ring
      have hdv : d ∣ u * c ^ n := ⟨a, by rw [this, mul_comm]⟩
      exact hrel.symm.dvd_of_dvd_mul_left hdv
    · rintro ⟨k, hk⟩
      refine ⟨u * k, ?_⟩
      rw [← map_pow, hk, map_mul, map_mul, ← hx]
      ring
  constructor
  · intro h
    obtain ⟨N, hN⟩ := hfp d (fun g hg => by
      obtain ⟨a, n, ha⟩ := h g hg
      exact ⟨n, (key g n).mp ⟨a, ha⟩⟩)
    obtain ⟨a, ha⟩ := (key f N).mpr hN
    exact ⟨a, N, ha⟩
  · rintro ⟨a, n, ha⟩ g hg
    obtain ⟨c, hc⟩ := hfd g hg
    refine ⟨a * c ^ n, n, ?_⟩
    rw [hc, map_mul, mul_pow, ← mul_assoc, ha, map_mul, map_pow]
