import FormalConjectures.ErdosProblems.«19»

/-!
# Cyclic-interval supports in the Erdős–Faber–Lovász problem

The earlier `EFLInterval.color_family` in the Left to Solve reduction
`Erdos19.erdos_19.R1` (credited to @zarnab222-dev) colors pairs and ordinary intervals by their endpoint
sums. Here each individual support may cross the cut in the cyclic order.
A local translation restores the interval, and translating its reflection back
gives one common predecessor at every fixed point. The theorem applies directly
to the upstream `EFLConfig` definition.

Three arcs with supports `{0,1,2}`, `{2,3,4}`, and `{4,5,0}` on six pins
illustrate the extension. They meet pairwise and have empty triple intersection,
so no ordering represents them all as ordinary intervals.
-/

namespace EFLOrder

open Erdos19

/-- A shared vertex is incident to exactly the indices in an interval, or just to its endpoints. -/
structure Footprint {V : Type*} {n : ℕ} (C : EFLConfig V n) (v : V) where
  lo : Fin n
  hi : Fin n
  strict : lo < hi
  support :
    (∀ i, v ∈ C.A i ↔ i = lo ∨ i = hi) ∨
    (∀ i, v ∈ C.A i ↔ lo ≤ i ∧ i ≤ hi)

private theorem eq_of_two {V : Type*} {n : ℕ} (C : EFLConfig V n)
    {u v : V} {i j : Fin n} (hij : i ≠ j) (hui : u ∈ C.A i) (huj : u ∈ C.A j)
    (hvi : v ∈ C.A i) (hvj : v ∈ C.A j) : u = v := by
  classical
  have bound := C.inter_le i j hij
  apply (Finset.card_le_one.mp bound)
  · exact Finset.mem_inter.mpr ⟨hui, huj⟩
  · exact Finset.mem_inter.mpr ⟨hvi, hvj⟩

private theorem bounds {V : Type*} {n : ℕ} {C : EFLConfig V n} {v : V}
    (f : Footprint C v) {i : Fin n} (hi : v ∈ C.A i) : f.lo ≤ i ∧ i ≤ f.hi := by
  rcases f.support with hp | hr
  · rcases (hp i).mp hi with h | h <;> subst i <;> simp [f.strict.le]
  · exact (hr i).mp hi

private def reflect {V : Type*} {n : ℕ} {C : EFLConfig V n} {v : V}
    (f : Footprint C v) (i : Fin n) (h : v ∈ C.A i) : Fin n :=
  ⟨f.lo.val + (f.hi.val - i.val), by
    have hb := bounds f h
    have h₁ : f.lo.val ≤ i.val := hb.1
    have h₂ : i.val ≤ f.hi.val := hb.2
    have := f.hi.isLt
    omega⟩

private theorem reflect_sum {V : Type*} {n : ℕ} {C : EFLConfig V n} {v : V}
    (f : Footprint C v) (i : Fin n) (h : v ∈ C.A i) :
    i + reflect f i h = f.lo + f.hi := by
  apply Fin.ext
  simp only [Fin.val_add, reflect]
  congr 1
  have h₂ : i.val ≤ f.hi.val := (bounds f h).2
  omega

private theorem reflect_mem {V : Type*} {n : ℕ} {C : EFLConfig V n} {v : V}
    (f : Footprint C v) (i : Fin n) (h : v ∈ C.A i) : v ∈ C.A (reflect f i h) := by
  have hb := bounds f h
  have h₁ : f.lo.val ≤ i.val := hb.1
  have h₂ : i.val ≤ f.hi.val := hb.2
  rcases f.support with hp | hr
  · apply (hp _).mpr
    rcases (hp i).mp h with he | he
    · right
      apply Fin.ext
      change f.lo.val + (f.hi.val - i.val) = f.hi.val
      have := congrArg Fin.val he
      omega
    · left
      apply Fin.ext
      change f.lo.val + (f.hi.val - i.val) = f.lo.val
      have := congrArg Fin.val he
      omega
  · apply (hr _).mpr
    change f.lo.val ≤ f.lo.val + (f.hi.val - i.val) ∧ f.lo.val + (f.hi.val - i.val) ≤ f.hi.val
    omega

/-- At a fixed point of its reflection the support also contains the preceding index. -/
private theorem prev_mem {V : Type*} {n : ℕ} {C : EFLConfig V n} {v : V}
    (f : Footprint C v) (i : Fin n) (h : v ∈ C.A i) (he : reflect f i h = i) :
    0 < i.val ∧ v ∈ C.A ⟨i.val - 1, by omega⟩ := by
  have hb := bounds f h
  have h₁ : f.lo.val ≤ i.val := hb.1
  have h₂ : i.val ≤ f.hi.val := hb.2
  have hs : f.lo.val < f.hi.val := f.strict
  have he' : f.lo.val + (f.hi.val - i.val) = i.val := congrArg Fin.val he
  have hlo : f.lo.val < i.val := by omega
  have hhi : i.val < f.hi.val := by omega
  refine ⟨by omega, ?_⟩
  rcases f.support with hp | hr
  · rcases (hp i).mp h with eq | eq
    · have := congrArg Fin.val eq
      omega
    · have := congrArg Fin.val eq
      omega
  · apply (hr _).mpr
    change f.lo.val ≤ i.val - 1 ∧ i.val - 1 ≤ f.hi.val
    omega

/-- A cyclic shift of the indices, used to cut a circular interval at a convenient point. -/
def rotate {V : Type*} {k : ℕ} (C : EFLConfig V (k+1)) (s : Fin (k+1)) :
    EFLConfig V (k+1) where
  A j := C.A (j+s)
  card_eq j := C.card_eq _
  inter_le i j h := C.inter_le _ _ (fun eq => h (add_right_cancel eq))
  cover v := by
    obtain ⟨i, hi⟩ := C.cover v
    exact ⟨i-s, by simpa using hi⟩

/-- Each support may use its own cut in one cyclic ordering of the cliques. -/
structure ArcFootprint {V : Type*} {k : ℕ} (C : EFLConfig V (k+1)) (v : V) where
  shift : Fin (k+1)
  block : Footprint (rotate C shift) v

namespace ArcFootprint

variable {V : Type*} {k : ℕ} {C : EFLConfig V (k+1)} {v : V}

private def color (a : ArcFootprint C v) : Fin (k+1) :=
  a.block.lo + a.block.hi + a.shift + a.shift

private theorem translated (a : ArcFootprint C v) (i : Fin (k+1)) (h : v ∈ C.A i) :
    v ∈ (rotate C a.shift).A (i - a.shift) := by
  simpa [rotate] using h

private def partner (a : ArcFootprint C v) (i : Fin (k+1)) (h : v ∈ C.A i) : Fin (k+1) :=
  reflect a.block (i - a.shift) (translated a i h) + a.shift

private theorem partner_mem (a : ArcFootprint C v) (i : Fin (k+1)) (h : v ∈ C.A i) :
    v ∈ C.A (partner a i h) :=
  reflect_mem a.block _ (translated a i h)

private theorem partner_sum (a : ArcFootprint C v) (i : Fin (k+1)) (h : v ∈ C.A i) :
    i + partner a i h = color a := by
  unfold partner color
  rw [← reflect_sum a.block (i-a.shift) (translated a i h)]
  abel

private theorem partner_fixed (a : ArcFootprint C v) (i : Fin (k+1)) (h : v ∈ C.A i)
    (hf : partner a i h = i) : i - 1 ≠ i ∧ v ∈ C.A (i-1) := by
  let t := i - a.shift
  have ht := translated a i h
  have hfix : reflect a.block t ht = t := (eq_sub_iff_add_eq).mpr hf
  have hp := prev_mem a.block t ht hfix
  have ht0 : t ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero] at this
    omega
  have he : (⟨t.val-1, by omega⟩ : Fin (k+1)) = t-1 := by
    apply Fin.ext
    exact (Fin.val_sub_one_of_ne_zero ht0).symm
  have ha : v ∈ C.A ((t-1)+a.shift) := by
    have hp' := hp.2
    rw [he] at hp'
    exact hp'
  have hprev : (t-1)+a.shift = i-1 := by dsimp [t]; abel
  refine ⟨?_, hprev ▸ ha⟩
  intro eq
  have hlt : t-1 < t := Fin.sub_one_lt_iff.mpr (by exact hp.1)
  have he': t-1 = t := by
    calc
      t-1 = (i-1) - a.shift := by dsimp [t]; abel
      _ = t := by rw [eq]
  exact hlt.ne he'

end ArcFootprint

/-- A linear hypergraph with cyclic-interval supports of size at least three, and arbitrary
two-point supports, has the EFL coloring. -/
theorem chromaticNumber_eq_of_cyclic {V : Type*} {k : ℕ} (C : EFLConfig V (k+1))
    (cyclic : ∀ v, C.IsShared v → Nonempty (ArcFootprint C v)) :
    C.graph.chromaticNumber = k+1 := by
  classical
  let f (v : V) (h : C.IsShared v) : ArcFootprint C v := (cyclic v h).some
  let col (v : V) : Fin (k+1) := if h : C.IsShared v then (f v h).color else 0
  change C.graph.chromaticNumber = ((k+1 : ℕ) : ℕ∞)
  refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ?_) C.le_chromaticNumber
  apply C.colorable_of_sharedColoring col
  intro i u v hu hv su sv hcol
  have hs : (f u su).color = (f v sv).color := by simpa [col, su, sv] using hcol
  have he : (f u su).partner i hu = (f v sv).partner i hv := by
    apply add_left_cancel (a := i)
    rw [ArcFootprint.partner_sum, ArcFootprint.partner_sum, hs]
  by_cases hf : (f u su).partner i hu = i
  · have au := (f u su).partner_fixed i hu hf
    have av := (f v sv).partner_fixed i hv (he.symm.trans hf)
    exact eq_of_two C (Ne.symm au.1) hu au.2 hv av.2
  · apply eq_of_two C (Ne.symm hf) hu ((f u su).partner_mem i hu) hv
    rw [he]
    exact (f v sv).partner_mem i hv

#print axioms chromaticNumber_eq_of_cyclic
end EFLOrder
