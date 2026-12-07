import FormalConjectures.ErdosProblems.«661»

/-!
# The quantifiers for a refutation of Erdős 661

A single fixed positive constant and an unbounded sequence of sizes suffice.
The lower bound must apply to every balanced disjoint configuration at each
of the chosen sizes.
-/

namespace Erdos661Research

open Filter Erdos661
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma minimum_attained (n : ℕ) :
    ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (crossDistanceSet A B).card = minimalCrossDistances Plane n := by
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq Plane (2*n)
  obtain ⟨A,hAP,hA⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hB : (P \ A).card = n := by rw [Finset.card_sdiff_of_subset hAP]; omega
  apply Nat.sInf_mem (s := {m : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧
    Disjoint A B ∧ (crossDistanceSet A B).card = m})
  exact ⟨_, A, P \ A, hA, hB, Finset.disjoint_sdiff, rfl⟩

theorem disproof_iff_unbounded_sizes :
    (¬ (type_of% @Erdos661.erdos_661)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, ∀ A B : Finset Plane,
      A.card = n → B.card = n → Disjoint A B →
      c * ((n:ℝ) / Real.sqrt (Real.log n)) < ((crossDistanceSet A B).card : ℝ) := by
  classical
  rw [Asymptotics.isLittleO_iff]
  simp only [not_forall, Filter.not_eventually, Filter.frequently_atTop, not_le,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun N => ?_⟩
    obtain ⟨n,hn,hmin⟩ := h N
    refine ⟨n,hn,fun A B ha hb hd => hmin.trans_le ?_⟩
    exact_mod_cast (Nat.sInf_le (s := {m : ℕ | ∃ A B : Finset Plane, A.card = n ∧
      B.card = n ∧ Disjoint A B ∧ (crossDistanceSet A B).card = m}) ⟨A,B,ha,hb,hd,rfl⟩)
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun N => ?_⟩
    obtain ⟨n,hn,hall⟩ := h N
    obtain ⟨A,B,ha,hb,hd,hmin⟩ := minimum_attained n
    exact ⟨n,hn,hmin ▸ hall A B ha hb hd⟩

end Erdos661Research
