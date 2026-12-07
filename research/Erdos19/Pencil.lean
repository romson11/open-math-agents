import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Coloring a complete graph with a prescribed unavailable color at each ordered block

Number the leaves of a pencil consecutively, one petal at a time. Each petal
uses its first position as its color. The remaining pairs use the construction
below. It also colors pairs of leaves from the same petal if desired.
The matching construction follows Uwe Schauz, *The tournament scheduling
problem with absences*, Theorem 2.7 (arXiv:1509.00488).
-/

namespace PencilColor

/-- One plus the residue of the sum, written without division. -/
private def diagonal (m x y : ℕ) : ℕ :=
  if x + y < m then x + y + 1 else x + y + 1 - m

private theorem diagonal_bounds {m x y : ℕ} (hx : x < m) (hy : y < m) :
    0 < diagonal m x y ∧ diagonal m x y ≤ m := by
  unfold diagonal
  split <;> omega

private theorem diagonal_sides {m x y : ℕ} (hx : x < m) (hy : y < m) :
    diagonal m x y ≤ x ↔ diagonal m x y ≤ y := by
  unfold diagonal
  split <;> omega

private theorem diagonal_injective {m x y z : ℕ} (_hx : x < m) (hy : y < m) (hz : z < m)
    (h : diagonal m x y = diagonal m x z) : y = z := by
  unfold diagonal at h
  split at h <;> split at h <;> omega

/-- A boundary preceding or equal to a vertex sends its matching to the previous petal. -/
private def localColor (first : ℕ → ℕ) (x k : ℕ) : ℕ :=
  if first k = k ∧ k ≤ x then first (k - 1) else k

private theorem localColor_le {first : ℕ → ℕ} (hle : ∀ z, first z ≤ z) (x k : ℕ) :
    localColor first x k ≤ k := by
  unfold localColor
  split
  · exact (hle _).trans (Nat.sub_le ..)
  · exact le_rfl

private theorem localColor_avoids {first : ℕ → ℕ} (hmono : Monotone first)
    (hle : ∀ z, first z ≤ z) (hfix : ∀ z, first (first z) = first z)
    {x k : ℕ} (hk : 0 < k) : localColor first x k ≠ first x := by
  unfold localColor
  split
  · rintro heq
    rename_i h
    have hprev := hle (k - 1)
    have hnext := hmono h.2
    omega
  · rintro rfl
    rename_i h
    exact h ⟨hfix _, hle _⟩

private theorem localColor_injective {first : ℕ → ℕ} (hmono : Monotone first)
    (hle : ∀ z, first z ≤ z) (hfix : ∀ z, first (first z) = first z)
    {x k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (heq : localColor first x k = localColor first x l) : k = l := by
  unfold localColor at heq
  split at heq <;> split at heq
  · rename_i h g
    rcases lt_trichotomy k l with hlt | he | hgt
    · have hstep := hmono (show k ≤ l - 1 by omega)
      have hprev := hle (k - 1)
      omega
    · exact he
    · have hstep := hmono (show l ≤ k - 1 by omega)
      have hprev := hle (l - 1)
      omega
  · rename_i h g
    exfalso
    apply g
    rw [← heq]
    exact ⟨hfix _, (hle _).trans ((Nat.sub_le ..).trans h.2)⟩
  · rename_i h g
    exfalso
    apply h
    rw [heq]
    exact ⟨hfix _, (hle _).trans ((Nat.sub_le ..).trans g.2)⟩
  · exact heq

/-- When `first x` is the first position in the block containing `x`, the
unordered pairs have a proper coloring with `m+1` colors. In every row it
avoids that block's reserved color. The statement even allows diagonal pairs. -/
theorem ordered_block_coloring (m : ℕ) (first : ℕ → ℕ) (hmono : Monotone first)
    (hle : ∀ x, first x ≤ x) (hfix : ∀ x, first (first x) = first x) :
    ∃ c : Fin m → Fin m → Fin (m + 1),
      (∀ x y, c x y = c y x) ∧ (∀ x, Function.Injective (c x)) ∧
      ∀ x y, (c x y).val ≠ first x := by
  let c (x y : Fin m) : Fin (m + 1) :=
    ⟨localColor first x.val (diagonal m x.val y.val),
      Nat.lt_succ_of_le ((localColor_le hle ..).trans (diagonal_bounds x.isLt y.isLt).2)⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y
    apply Fin.ext
    change localColor first x.val (diagonal m x.val y.val) =
      localColor first y.val (diagonal m y.val x.val)
    have hcomm : diagonal m y.val x.val = diagonal m x.val y.val := by
      simp only [diagonal, Nat.add_comm y.val x.val]
    rw [hcomm]
    simp only [localColor, diagonal_sides x.isLt y.isLt]
  · intro x y z h
    exact Fin.ext (diagonal_injective x.isLt y.isLt z.isLt
      (localColor_injective hmono hle hfix (diagonal_bounds x.isLt y.isLt).1
        (diagonal_bounds x.isLt z.isLt).1 (congrArg Fin.val h)))
  · intro x y
    exact localColor_avoids hmono hle hfix (diagonal_bounds x.isLt y.isLt).1

private theorem palette_permutation {α β : Type*} [Finite β] (a b : α → β)
    (h : ∀ x y, a x = a y ↔ b x = b y) :
    ∃ perm : Equiv.Perm β, ∀ x, perm (a x) = b x := by
  classical
  let rep (q : Set.range a) : α := Classical.choose q.property
  have hrep (q : Set.range a) : a (rep q) = q.val := Classical.choose_spec q.property
  let toLabel (q : Set.range a) := b (rep q)
  have hinj : Function.Injective toLabel := by
    intro q r hqr
    exact Subtype.ext ((hrep q).symm.trans (((h _ _).mpr hqr).trans (hrep r)))
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_extending_pair
    (fun q : Set.range a => q.val) toLabel Subtype.val_injective hinj
  refine ⟨perm, fun x => ?_⟩
  let q : Set.range a := ⟨a x, ⟨x, rfl⟩⟩
  exact (hperm q).trans ((h _ _).mp (hrep q))

private theorem first_in_fiber {β : Type*} [LinearOrder β] (g : ℕ → β) (hmono : Monotone g) :
    ∃ first : ℕ → ℕ, Monotone first ∧ (∀ x, first x ≤ x) ∧
      (∀ x, first (first x) = first x) ∧ ∀ x y, first x = first y ↔ g x = g y := by
  classical
  have exists_same (x : ℕ) : ∃ y, g y = g x := ⟨x, rfl⟩
  let first (x : ℕ) := Nat.find (exists_same x)
  have hvalue (x : ℕ) : g (first x) = g x := Nat.find_spec (exists_same x)
  have hmin {x y : ℕ} (hy : g y = g x) : first x ≤ y := Nat.find_min' (exists_same x) hy
  have heq (x y : ℕ) : first x = first y ↔ g x = g y := by
    refine ⟨fun h => (hvalue x).symm.trans ((congrArg g h).trans (hvalue y)), fun h => ?_⟩
    exact le_antisymm (hmin ((hvalue y).trans h.symm)) (hmin ((hvalue x).trans h))
  refine ⟨first, ?_, fun x => hmin (x := x) rfl, fun x => (heq _ _).mpr (hvalue x), heq⟩
  intro x y hxy
  by_contra! hyx
  have h : g y ≤ g x := (hvalue y) ▸ (hvalue x) ▸ hmono hyx.le
  exact hyx.ne ((heq _ _).mpr (le_antisymm h (hmono hxy)))

/-- Each vertex of a complete graph on `m` vertices may forbid an arbitrary
prescribed color among `m+1`. There is a symmetric proper coloring avoiding
the forbidden color at both endpoints. -/
theorem one_forbidden_color {m : ℕ} (ban : Fin m → Fin (m + 1)) :
    ∃ c : Fin m → Fin m → Fin (m + 1),
      (∀ x y, c x y = c y x) ∧ (∀ x, Function.Injective (c x)) ∧
      ∀ x y, c x y ≠ ban x := by
  classical
  cases m with
  | zero => exact ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x,
      fun x => Fin.elim0 x⟩
  | succ n =>
    let order := Tuple.sort ban
    let clamp (i : ℕ) : Fin (n + 1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩
    have hclamp (x : Fin (n + 1)) : clamp x.val = x := by
      exact Fin.ext (min_eq_left (Nat.le_of_lt_succ x.isLt))
    let g : ℕ → Fin (n + 2) := fun i => ban (order (clamp i))
    have hmono : Monotone g := by
      intro i j hij
      exact Tuple.monotone_sort ban (show clamp i ≤ clamp j from min_le_min_right _ hij)
    obtain ⟨first, hfirst, hle, hfix, heq⟩ := first_in_fiber g hmono
    obtain ⟨c, hsym, hinj, havoid⟩ := ordered_block_coloring (n+1) first hfirst hle hfix
    let start (x : Fin (n + 1)) : Fin (n + 2) :=
      ⟨first x.val, (hle _).trans_lt ((Nat.lt_succ_of_lt x.isLt))⟩
    have hg (x : Fin (n + 1)) : g x.val = ban (order x) := by simp only [g, hclamp]
    obtain ⟨perm, hperm⟩ := palette_permutation start (fun x => ban (order x)) (by
      intro x y
      rw [← hg, ← hg, ← heq]
      exact Fin.ext_iff)
    refine ⟨fun x y => perm (c (order.symm x) (order.symm y)), fun x y => congrArg perm (hsym ..),
      fun x => perm.injective.comp ((hinj _).comp order.symm.injective), ?_⟩
    intro x y hxy
    have hreserved := hperm (order.symm x)
    rw [order.apply_symm_apply] at hreserved
    exact havoid _ _ (congrArg Fin.val (perm.injective (hxy.trans hreserved.symm)))

end PencilColor
