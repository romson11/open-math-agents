import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Powerset

/-!
# Certifying finite linear systems by incidence profiles

A labeled large block is an index. Each point is assigned the set of block
indices containing it. The multiplicities of these masks determine a linear
system up to a permutation of the points, including all the admissible
two-point blocks. Thus a single coloring certificate transfers to a whole
profile and to every subsystem obtained by deleting two-point blocks.
-/

namespace EFLProfiles

def mask {n k : ℕ} (A : Fin k → Finset (Fin n)) (p : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun i => p ∈ A i

@[simp] theorem mem_mask {n k : ℕ} {A : Fin k → Finset (Fin n)} {p : Fin n} {i : Fin k} :
    i ∈ mask A p ↔ p ∈ A i := by simp [mask]

def countMask {n k : ℕ} (A : Fin k → Finset (Fin n)) (s : Finset (Fin k)) : ℕ :=
  (Finset.univ.filter fun p => mask A p = s).card

/-- Any pair of labels occurs together at at most one point. -/
theorem dual_linear {n k : ℕ} {A : Fin k → Finset (Fin n)}
    (linear : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) {p q : Fin n} (hpq : p ≠ q) :
    (mask A p ∩ mask A q).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hij
  obtain ⟨hp₁, hq₁⟩ := Finset.mem_inter.mp hi
  obtain ⟨hp₂, hq₂⟩ := Finset.mem_inter.mp hj
  exact hpq (Finset.card_le_one.mp (linear i j hij) p
    (Finset.mem_inter.mpr ⟨mem_mask.mp hp₁, mem_mask.mp hp₂⟩) q
    (Finset.mem_inter.mpr ⟨mem_mask.mp hq₁, mem_mask.mp hq₂⟩))

@[simp] theorem transpose_twice {n k : ℕ} (A : Fin k → Finset (Fin n)) (i : Fin k) :
    mask (mask A) i = A i := by ext x; simp

/-- The pair-disjoint condition tested on lists of joint masks is also
sufficient for the reconstructed large blocks to be linear. -/
theorem linear_iff_mask_linear {n k : ℕ} (A : Fin k → Finset (Fin n)) :
    (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ↔
    (∀ p q, p ≠ q → (mask A p ∩ mask A q).card ≤ 1) := by
  constructor
  · exact fun h p q hpq => dual_linear h hpq
  · intro h i j hij
    simpa only [transpose_twice] using dual_linear h hij

theorem joint_multiplicity_le_one {n k : ℕ} {A : Fin k → Finset (Fin n)}
    (linear : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) (s : Finset (Fin k)) (hs : 2 ≤ s.card) :
    countMask A s ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  have h := dual_linear linear hpq
  rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, Finset.inter_self] at h
  omega

private theorem fiber_card {n k : ℕ} (A : Fin k → Finset (Fin n)) (s : Finset (Fin k)) :
    Fintype.card {p : Fin n // mask A p = s} = countMask A s := by
  simp [countMask, Fintype.card_subtype]

/-- Equality of the incidence profiles produces the required relabeling. -/
theorem exists_pin_permutation {n k : ℕ} (A B : Fin k → Finset (Fin n))
    (h : ∀ s, countMask A s = countMask B s) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (A i).map e.toEmbedding = B i := by
  classical
  have he (s : Finset (Fin k)) : Nonempty ({p // mask A p = s} ≃ {p // mask B p = s}) :=
    Fintype.card_eq.mp (by rw [fiber_card, fiber_card, h])
  let fibers := fun s => Classical.choice (he s)
  let e := Equiv.ofFiberEquiv fibers
  refine ⟨e, fun i => ?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hm : mask B (e x) = mask A x := Equiv.ofFiberEquiv_map fibers x
  have hi : x ∈ A i ↔ e x ∈ B i := by
    exact (mem_mask (A := A)).symm.trans ((hm ▸ Iff.rfl : i ∈ mask A x ↔ i ∈ mask B (e x)).trans mem_mask)
  simpa using hi

/-- All large blocks and every pair that can coexist with them in a linear system. -/
def completed {n k : ℕ} (A : Fin k → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image A ∪ ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun s => ∀ i, ¬ s ⊆ A i)

theorem mem_completed {n k : ℕ} {A : Fin k → Finset (Fin n)} {s : Finset (Fin n)} :
    s ∈ completed A ↔ (∃ i, A i = s) ∨ (s.card = 2 ∧ ∀ i, ¬ s ⊆ A i) := by
  simp [completed, Finset.mem_powersetCard]

/-- Filling in the remaining admissible pairs covers every original linear
family with the listed large blocks. -/
theorem subset_completed {n k : ℕ} {K : Finset (Finset (Fin n))} {A : Fin k → Finset (Fin n)}
    (large_mem : ∀ i, A i ∈ K)
    (covers : ∀ s ∈ K, 3 ≤ s.card → ∃ i, A i = s)
    (sizes : ∀ s ∈ K, 2 ≤ s.card)
    (linear : ∀ s ∈ K, ∀ t ∈ K, s ≠ t → (s ∩ t).card ≤ 1) : K ⊆ completed A := by
  intro s hs
  rw [mem_completed]
  by_cases h : ∃ i, A i = s
  · exact Or.inl h
  · have hsmall : ¬ 3 ≤ s.card := fun hbig => h (covers s hs hbig)
    have htwo : s.card = 2 := le_antisymm (by omega) (sizes _ hs)
    refine Or.inr ⟨htwo, fun i hsub => ?_⟩
    have hneq : s ≠ A i := fun he => h ⟨i,he.symm⟩
    have hbound := linear s hs (A i) (large_mem i) hneq
    rw [Finset.inter_eq_left.mpr hsub, htwo] at hbound
    omega

def Colorable {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∃ c : K → Fin n, ∀ s t : K, s ≠ t → (s.val ∩ t.val).Nonempty → c s ≠ c t

theorem of_same_profile {n k : ℕ} (A B : Fin k → Finset (Fin n))
    (h : ∀ s, countMask A s = countMask B s) {K : Finset (Finset (Fin n))}
    (hK : K ⊆ completed A) (hcolor : Colorable (completed B)) : Colorable K := by
  classical
  obtain ⟨e, he⟩ := exists_pin_permutation A B h
  have maps {s : Finset (Fin n)} (hs : s ∈ K) : s.map e.toEmbedding ∈ completed B := by
    rcases mem_completed.mp (hK hs) with ⟨i, rfl⟩ | ⟨hsize,hfree⟩
    · exact mem_completed.mpr (Or.inl ⟨i,(he i).symm⟩)
    · apply mem_completed.mpr
      refine Or.inr ⟨by simpa using hsize, fun i hi => ?_⟩
      rw [← he] at hi
      exact hfree i (Finset.map_subset_map.mp hi)
  let f (s : K) : completed B := ⟨s.val.map e.toEmbedding, maps s.property⟩
  have hinj : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val heq))
  obtain ⟨c, hc⟩ := hcolor
  refine ⟨c ∘ f, fun s t hst hi => hc _ _ (hinj.ne hst) ?_⟩
  change (s.val.map e.toEmbedding ∩ t.val.map e.toEmbedding).Nonempty
  rw [← Finset.map_inter]
  exact hi.map

/-- A finite list of color assignments to blocks. The first check ensures
coverage. The second enforces that assignments of the same color to different
blocks are disjoint. Extra assignments and repeats do not affect soundness. -/
def checks {n k : ℕ} (A : Fin k → Finset (Fin n))
    (cert : List (Finset (Fin n) × Fin n)) : Bool :=
  @decide (∀ s ∈ completed A, cert.any (fun p => p.1 == s) = true)
    (Finset.decidableDforallFinset (s := completed A)) &&
  cert.all (fun p => cert.all (fun q => decide (p.2 = q.2 → p.1 ≠ q.1 → Disjoint p.1 q.1)))

theorem checks_sound {n k : ℕ} {A : Fin k → Finset (Fin n)}
    {cert : List (Finset (Fin n) × Fin n)} (h : checks A cert = true) :
    Colorable (completed A) := by
  classical
  simp only [checks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  let pick (s : completed A) := Classical.choose (h.1 s.val s.property)
  have hspec (s : completed A) := Classical.choose_spec (h.1 s.val s.property)
  refine ⟨fun s => (pick s).2, fun s t hst hi heq => ?_⟩
  have hs : (pick s).1 = s.val := (hspec s).2
  have ht : (pick t).1 = t.val := (hspec t).2
  have dis := h.2 _ (hspec s).1 _ (hspec t).1 heq
    (fun h => hst (Subtype.ext (hs.symm.trans (h.trans ht))))
  rw [hs, ht] at dis
  exact hi.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp dis)

end EFLProfiles
