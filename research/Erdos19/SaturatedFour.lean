import ProfileExamples
import Mathlib.Tactic.Ring

/-! When four linear blocks on thirteen points have sizes 4,5,5,5,
the six possible pairs of block labels account for all repeated incidences.
This determines the profile, so the single checked coloring represents the whole case. -/

namespace EFLProfiles.SaturatedFour

private def bucket (A : Fin 4 → Finset (Fin 13)) (q : Finset (Fin 4)) :=
  Finset.univ.filter fun p => q ⊆ mask A p

private theorem sum_bucket (A : Fin 4 → Finset (Fin 13)) (q : Finset (Fin 4)) :
    (bucket A q).card = ∑ z ∈ (Finset.univ.filter (fun z : Finset (Fin 4) => q ⊆ z)), countMask A z := by
  have hmap : (bucket A q : Set (Fin 13)).MapsTo (mask A) (Finset.univ.filter (fun z => q ⊆ z) : Finset _) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  ext x
  simp only [bucket,Finset.mem_filter, Finset.mem_univ, true_and]
  have sub := (Finset.mem_filter.mp hz).2
  constructor
  · exact And.right
  · intro hx
    exact ⟨hx ▸ sub,hx⟩

private lemma bucket_empty (A : Fin 4 → Finset (Fin 13)) : bucket A ∅ = Finset.univ := by
  ext p
  simp [bucket]
private lemma bucket_single (A : Fin 4 → Finset (Fin 13)) (i : Fin 4) : bucket A {i} = A i := by
  ext p
  simp [bucket]
private lemma bucket_pair (A : Fin 4 → Finset (Fin 13)) (i j : Fin 4) : bucket A {i,j} = A i ∩ A j := by
  ext p
  simp [bucket, Finset.insert_subset_iff]
private def M0 : Finset (Fin 4) := ∅
private def M1 : Finset (Fin 4) := {0}
private def M2 : Finset (Fin 4) := {1}
private def M3 : Finset (Fin 4) := {0,1}
private def M4 : Finset (Fin 4) := {2}
private def M5 : Finset (Fin 4) := {0,2}
private def M6 : Finset (Fin 4) := {1,2}
private def M7 : Finset (Fin 4) := {0,1,2}
private def M8 : Finset (Fin 4) := {3}
private def M9 : Finset (Fin 4) := {0,3}
private def M10 : Finset (Fin 4) := {1,3}
private def M11 : Finset (Fin 4) := {0,1,3}
private def M12 : Finset (Fin 4) := {2,3}
private def M13 : Finset (Fin 4) := {0,2,3}
private def M14 : Finset (Fin 4) := {1,2,3}
private def M15 : Finset (Fin 4) := {0,1,2,3}

private def reference : Fin 4 → Finset (Fin 13) := ![{0,1,3,6},{0,2,4,7,8},{1,2,5,9,10},{3,4,5,11,12}]

private theorem row0 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M0).card = countMask A M0 + countMask A M1 + countMask A M2 + countMask A M3 + countMask A M4 + countMask A M5 + countMask A M6 + countMask A M7 + countMask A M8 + countMask A M9 + countMask A M10 + countMask A M11 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M0
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M0 ⊆ z) = {M0,M1,M2,M3,M4,M5,M6,M7,M8,M9,M10,M11,M12,M13,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row1 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M1).card = countMask A M1 + countMask A M3 + countMask A M5 + countMask A M7 + countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15 := by
  have hr := sum_bucket A M1
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M1 ⊆ z) = {M1,M3,M5,M7,M9,M11,M13,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row2 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M2).card = countMask A M2 + countMask A M3 + countMask A M6 + countMask A M7 + countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M2
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M2 ⊆ z) = {M2,M3,M6,M7,M10,M11,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row4 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M4).card = countMask A M4 + countMask A M5 + countMask A M6 + countMask A M7 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M4
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M4 ⊆ z) = {M4,M5,M6,M7,M12,M13,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row8 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M8).card = countMask A M8 + countMask A M9 + countMask A M10 + countMask A M11 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M8
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M8 ⊆ z) = {M8,M9,M10,M11,M12,M13,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row3 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M3).card = countMask A M3 + countMask A M7 + countMask A M11 + countMask A M15 := by
  have hr := sum_bucket A M3
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M3 ⊆ z) = {M3,M7,M11,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row5 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M5).card = countMask A M5 + countMask A M7 + countMask A M13 + countMask A M15 := by
  have hr := sum_bucket A M5
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M5 ⊆ z) = {M5,M7,M13,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row6 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M6).card = countMask A M6 + countMask A M7 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M6
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M6 ⊆ z) = {M6,M7,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row9 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M9).card = countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15 := by
  have hr := sum_bucket A M9
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M9 ⊆ z) = {M9,M11,M13,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row10 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M10).card = countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M10
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M10 ⊆ z) = {M10,M11,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private theorem row12 (A : Fin 4 → Finset (Fin 13)) :
    (bucket A M12).card = countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15 := by
  have hr := sum_bucket A M12
  have hs : Finset.univ.filter (fun z : Finset (Fin 4) => M12 ⊆ z) = {M12,M13,M14,M15} := by decide +kernel
  rw [hs] at hr
  simpa (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton, Nat.add_assoc] using hr

private lemma defect_zero {p d : ℕ} (h : p ≤ 6) (eq : 13 + p = 19 + d) : d = 0 ∧ p = 6 := by omega
private lemma split_defect {a b c d e f : ℕ} (h : a + b + c + d + e + 3*f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by omega
private lemma all_six {a b c d e f : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1) (h : a + b + c + d + e + f = 6) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by omega
theorem four_blocks_of_sizes {A : Fin 4 → Finset (Fin 13)}
    (sizes : ∀ i, (A i).card = (![4,5,5,5] : Fin 4 → ℕ) i)
    (linear : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) {K : Finset (Finset (Fin 13))}
    (hK : K ⊆ completed A) : Colorable K := by
  classical
  apply of_same_profile A reference _ hK Examples.certified4
  have c0 : (bucket A M0).card = 13 := by simp [M0,bucket_empty]
  have r0 := c0.symm.trans (row0 A)
  have c1 : (bucket A M1).card = 4 := by rw [M1,bucket_single,sizes]; decide
  have r1 := c1.symm.trans (row1 A)
  have c2 : (bucket A M2).card = 5 := by rw [M2,bucket_single,sizes]; decide
  have r2 := c2.symm.trans (row2 A)
  have c4 : (bucket A M4).card = 5 := by rw [M4,bucket_single,sizes]; decide
  have r4 := c4.symm.trans (row4 A)
  have c8 : (bucket A M8).card = 5 := by rw [M8,bucket_single,sizes]; decide
  have r8 := c8.symm.trans (row8 A)
  have c3 : (bucket A M3).card ≤ 1 := by simpa only [M3,bucket_pair] using linear 0 1 (by decide)
  have t3 := (row3 A).symm.le.trans c3
  have c5 : (bucket A M5).card ≤ 1 := by simpa only [M5,bucket_pair] using linear 0 2 (by decide)
  have t5 := (row5 A).symm.le.trans c5
  have c9 : (bucket A M9).card ≤ 1 := by simpa only [M9,bucket_pair] using linear 0 3 (by decide)
  have t9 := (row9 A).symm.le.trans c9
  have c6 : (bucket A M6).card ≤ 1 := by simpa only [M6,bucket_pair] using linear 1 2 (by decide)
  have t6 := (row6 A).symm.le.trans c6
  have c10 : (bucket A M10).card ≤ 1 := by simpa only [M10,bucket_pair] using linear 1 3 (by decide)
  have t10 := (row10 A).symm.le.trans c10
  have c12 : (bucket A M12).card ≤ 1 := by simpa only [M12,bucket_pair] using linear 2 3 (by decide)
  have t12 := (row12 A).symm.le.trans c12
  have hp : (countMask A M3 + countMask A M7 + countMask A M11 + countMask A M15) + (countMask A M5 + countMask A M7 + countMask A M13 + countMask A M15) + (countMask A M6 + countMask A M7 + countMask A M14 + countMask A M15) + (countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15) + (countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15) + (countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15) ≤ 6 := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t3 t5) t6) t9) t10) t12)
  have identity : 13 + ((countMask A M3 + countMask A M7 + countMask A M11 + countMask A M15) + (countMask A M5 + countMask A M7 + countMask A M13 + countMask A M15) + (countMask A M6 + countMask A M7 + countMask A M14 + countMask A M15) + (countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15) + (countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15) + (countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15)) = 19 + (countMask A M0 + countMask A M7 + countMask A M11 + countMask A M13 + countMask A M14 + 3 * countMask A M15) := by
    calc
      _ = (countMask A M0 + countMask A M1 + countMask A M2 + countMask A M3 + countMask A M4 + countMask A M5 + countMask A M6 + countMask A M7 + countMask A M8 + countMask A M9 + countMask A M10 + countMask A M11 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15) + ((countMask A M3 + countMask A M7 + countMask A M11 + countMask A M15) + (countMask A M5 + countMask A M7 + countMask A M13 + countMask A M15) + (countMask A M6 + countMask A M7 + countMask A M14 + countMask A M15) + (countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15) + (countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15) + (countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15)) := by rw [← r0]
      _ = (countMask A M1 + countMask A M3 + countMask A M5 + countMask A M7 + countMask A M9 + countMask A M11 + countMask A M13 + countMask A M15) + (countMask A M2 + countMask A M3 + countMask A M6 + countMask A M7 + countMask A M10 + countMask A M11 + countMask A M14 + countMask A M15) + (countMask A M4 + countMask A M5 + countMask A M6 + countMask A M7 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15) + (countMask A M8 + countMask A M9 + countMask A M10 + countMask A M11 + countMask A M12 + countMask A M13 + countMask A M14 + countMask A M15) + (countMask A M0 + countMask A M7 + countMask A M11 + countMask A M13 + countMask A M14 + 3 * countMask A M15) := by ring
      _ = _ := by rw [← r1, ← r2, ← r4, ← r8]
  obtain ⟨hz, hsix⟩ := defect_zero hp identity
  obtain ⟨z0, z7, z11, z13, z14, z15⟩ := split_defect hz
  simp only [z7,z11,z13,z14,z15,Nat.add_zero] at hsix t3 t5 t6 t9 t10 t12
  obtain ⟨z3,z5,z6,z9,z10,z12⟩ := all_six t3 t5 t6 t9 t10 t12 hsix
  simp only [z3,z5,z6,z9,z10,z12,z7,z11,z13,z14,z15,Nat.add_zero] at r1 r2 r4 r8
  have z1 : countMask A M1 = 1 := (show ∀ c : ℕ, 4 = c + 1 + 1 + 1 → c = 1 by omega) _ r1
  have z2 : countMask A M2 = 2 := (show ∀ c : ℕ, 5 = c + 1 + 1 + 1 → c = 2 by omega) _ r2
  have z4 : countMask A M4 = 2 := (show ∀ c : ℕ, 5 = c + 1 + 1 + 1 → c = 2 by omega) _ r4
  have z8 : countMask A M8 = 2 := (show ∀ c : ℕ, 5 = c + 1 + 1 + 1 → c = 2 by omega) _ r8
  intro z
  have casesMask : ∀ t : Finset (Fin 4), t = M0 ∨ t = M1 ∨ t = M2 ∨ t = M3 ∨ t = M4 ∨ t = M5 ∨ t = M6 ∨ t = M7 ∨ t = M8 ∨ t = M9 ∨ t = M10 ∨ t = M11 ∨ t = M12 ∨ t = M13 ∨ t = M14 ∨ t = M15 := by decide +kernel
  rcases casesMask z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z0.trans (by decide +kernel)
  · exact z1.trans (by decide +kernel)
  · exact z2.trans (by decide +kernel)
  · exact z3.trans (by decide +kernel)
  · exact z4.trans (by decide +kernel)
  · exact z5.trans (by decide +kernel)
  · exact z6.trans (by decide +kernel)
  · exact z7.trans (by decide +kernel)
  · exact z8.trans (by decide +kernel)
  · exact z9.trans (by decide +kernel)
  · exact z10.trans (by decide +kernel)
  · exact z11.trans (by decide +kernel)
  · exact z12.trans (by decide +kernel)
  · exact z13.trans (by decide +kernel)
  · exact z14.trans (by decide +kernel)
  · exact z15.trans (by decide +kernel)

/-- Every linear family on thirteen points in which four distinct blocks have
sizes 4, 5, 5, 5 and every other block is a pair is 13-edge-colorable. -/
theorem four_large_blocks {K : Finset (Finset (Fin 13))} (A : Fin 4 → Finset (Fin 13))
    (distinct : Function.Injective A)
    (sizes : ∀ i, (A i).card = (![4,5,5,5] : Fin 4 → ℕ) i)
    (listed : ∀ i, A i ∈ K) (covers : ∀ s ∈ K, 3 ≤ s.card → ∃ i, A i = s)
    (at_least_two : ∀ s ∈ K, 2 ≤ s.card)
    (linear : ∀ s ∈ K, ∀ t ∈ K, s ≠ t → (s ∩ t).card ≤ 1) : Colorable K :=
  four_blocks_of_sizes sizes (fun i j hij => linear _ (listed i) _ (listed j) (distinct.ne hij))
    (subset_completed listed covers at_least_two linear)

end EFLProfiles.SaturatedFour
