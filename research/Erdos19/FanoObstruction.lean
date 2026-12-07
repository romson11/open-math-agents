import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Fano lines cannot all be arithmetic progressions modulo 13

An injective labeling of the seven points by residues modulo 13 cannot make all
seven Fano lines invariant under reflections. The finite check allows repetitions.
-/

namespace EFLFano13

abbrev F := ZMod 13

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- One of the three entries is the midpoint of the other two. -/
def Progression (x y z : F) : Prop := x+x = y+z ∨ y+y = x+z ∨ z+z = x+y

instance (x y z : F) : Decidable (Progression x y z) := by unfold Progression; infer_instance

/-- A standard enumeration of the seven lines in the Fano plane. -/
def OnLines (P : F → F → F → Prop) (f : Fin 7 → F) : Prop :=
  P (f 0) (f 1) (f 2) ∧ P (f 0) (f 3) (f 4) ∧
  P (f 1) (f 3) (f 5) ∧ P (f 2) (f 3) (f 6) ∧
  P (f 0) (f 5) (f 6) ∧ P (f 1) (f 4) (f 6) ∧
  P (f 2) (f 4) (f 5)

/-- Every line has an entry at the midpoint of its other two points. -/
abbrev FanoLines := OnLines Progression

private def complete (x y : F) (i : Fin 3) : F :=
  if i = 0 then x+x-y else if i = 1 then y+y-x else (x+y)*7

private theorem obtain_completion {x y z : F} (h : Progression x y z) :
    ∃ i, z = complete x y i := by
  rcases h with h | h | h
  · refine ⟨0, ?_⟩
    simp [complete]
    linear_combination -h
  · refine ⟨1, ?_⟩
    simp [complete]
    linear_combination -h
  · refine ⟨2, ?_⟩
    simp [complete]
    rw [← h]
    calc z = z * 1 := (mul_one _).symm
         _ = z * (2 * 7) := by rw [show (2 : F) * 7 = 1 by decide]
         _ = (z+z)*7 := by ring

private theorem normalized_table :
    ∀ (t : Fin 13) (i j k l : Fin 3),
      let a := complete 0 1 i
      let b := complete 0 t j
      let c := complete 1 t k
      let d := complete a t l
      ¬ (Progression 0 c d ∧ Progression 1 b d ∧ Progression a b c) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 3000000 in
  decide

private theorem normalized (f : Fin 7 → F) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ¬ FanoLines f := by
  rintro ⟨ha, hb, hc, hd, he, hf, hg⟩
  rw [h0, h1] at ha
  rw [h0] at hb he
  rw [h1] at hc hf
  obtain ⟨i, hi⟩ := obtain_completion ha
  obtain ⟨j, hj⟩ := obtain_completion hb
  obtain ⟨k, hk⟩ := obtain_completion hc
  obtain ⟨l, hl⟩ := obtain_completion hd
  apply normalized_table (f 3) i j k l
  simpa only [hi, hj, hk, hl] using (show _ ∧ _ ∧ _ from ⟨he, hf, hg⟩)

private theorem Progression.affine {x y z : F} (h : Progression x y z) (s t : F) :
    Progression (x*s+t) (y*s+t) (z*s+t) := by
  rcases h with h | h | h
  · left; linear_combination s*h
  · right; left; linear_combination s*h
  · right; right; linear_combination s*h

/-- If all the Fano lines are progressions modulo 13, the first two labels coincide. -/
theorem equal_of_fanoLines (f : Fin 7 → F) (h : FanoLines f) : f 0 = f 1 := by
  by_contra hne
  have hd : f 1 - f 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let s := (f 1 - f 0)⁻¹
  let t := -(f 0 * s)
  let g (i : Fin 7) : F := f i*s+t
  have h0 : g 0 = 0 := by simp [g, t]
  have h1 : g 1 = 1 := by
    dsimp only [g, t]
    rw [← sub_eq_add_neg, ← sub_mul]
    exact mul_inv_cancel₀ hd
  rcases h with ⟨a,b,c,d,e,q,r⟩
  exact normalized g h0 h1 ⟨a.affine s t, b.affine s t, c.affine s t,
    d.affine s t, e.affine s t, q.affine s t, r.affine s t⟩

/-- No injective Fano labeling makes every line an arithmetic progression modulo 13. -/
theorem no_embedding : ¬ ∃ f : Fin 7 → F, Function.Injective f ∧ FanoLines f := by
  rintro ⟨f, hinj, h⟩
  exact (by decide : (0 : Fin 7) ≠ 1) (hinj (equal_of_fanoLines f h))

/-- The triple, viewed as a set, is invariant under a reflection. -/
def Symmetric (a b c : F) : Prop :=
  ∃ s, ∀ x ∈ ({a,b,c} : Finset F), s-x ∈ ({a,b,c} : Finset F)

private theorem progression_of_symmetric {a b c : F} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : Symmetric a b c) : Progression a b c := by
  obtain ⟨s,hs⟩ := h
  have ha := hs a (by simp)
  have hb := hs b (by simp)
  have hc := hs c (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, sub_eq_iff_eq_add] at ha hb hc
  unfold Progression
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> grind

/-- No embedding of the Fano plane into the 13 cyclic labels makes all its lines
invariant under reflections, even allowing a different reflection on every line. -/
theorem no_reflection_embedding :
    ¬ ∃ f : Fin 7 → F, Function.Injective f ∧ OnLines Symmetric f := by
  rintro ⟨f, hinj, h⟩
  rcases h with ⟨a,b,c,d,e,q,r⟩
  apply no_embedding
  refine ⟨f, hinj, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply progression_of_symmetric <;>
    first | assumption | exact hinj.ne (by decide)

#print axioms no_embedding
#print axioms no_reflection_embedding
end EFLFano13
