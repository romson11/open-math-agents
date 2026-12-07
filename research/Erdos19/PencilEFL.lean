import FormalConjectures.ErdosProblems.«19»
import Pencil

/-!
# The pencil case of the Erdős–Faber–Lovász conjecture

If all vertices shared by three or more cliques lie in one distinguished
clique, the configuration has chromatic number exactly the number of cliques.
-/

namespace PencilColor

private theorem color_two_sets {m : ℕ} (ban : Fin m → Fin (m + 1)) :
    ∃ color : Finset (Fin m) → Fin (m + 1),
      (∀ s i, s.card = 2 → i ∈ s → color s ≠ ban i) ∧
      ∀ s t i, s.card = 2 → t.card = 2 → i ∈ s → i ∈ t → color s = color t → s = t := by
  classical
  obtain ⟨c, hsym, hinj, havoid⟩ := one_forbidden_color ban
  have hex (s : Finset (Fin m)) (hs : s.card = 2) :
      ∃ k, ∀ i ∈ s, ∃ j, s = {i,j} ∧ k = c i j := by
    obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hs
    refine ⟨c a b, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨b, rfl, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨a, Finset.pair_comm .., hsym ..⟩
  let color (s : Finset (Fin m)) : Fin (m+1) :=
    if h : s.card = 2 then Classical.choose (hex s h) else 0
  have hs (s : Finset (Fin m)) (h : s.card = 2) (i : Fin m) (hi : i ∈ s) :
      ∃ j, s = {i,j} ∧ color s = c i j := by
    simpa only [color, dif_pos h] using Classical.choose_spec (hex s h) i hi
  refine ⟨color, ?_, ?_⟩
  · intro s i h hi
    obtain ⟨j, _, heq⟩ := hs s h i hi
    exact heq ▸ havoid i j
  · intro s t i hS hT hiS hiT eqc
    obtain ⟨j,hj,hcj⟩ := hs s hS i hiS
    obtain ⟨k,hk,hck⟩ := hs t hT i hiT
    have : j = k := hinj i (hcj.symm.trans (eqc.trans hck))
    simp [hj,hk,this]

open Erdos19

open scoped Classical in
/-- If all vertices in at least three cliques lie in one clique, then the
Erdős–Faber–Lovász equality holds, for every number of cliques. -/
theorem efl_of_common_hub {V : Type*} {n : ℕ} (C : EFLConfig V n) (hub : Fin n)
    (pencil : ∀ v : V, 3 ≤ (Finset.univ.filter (fun i => v ∈ C.A i)).card → v ∈ C.A hub) :
    C.graph.chromaticNumber = n := by
  classical
  cases n with
  | zero => exact Fin.elim0 hub
  | succ m =>
    let hubColor : ↑(C.A hub) ≃ Fin (m+1) := (C.A hub).equivFin.trans (finCongr (C.card_eq hub))
    let hit (i : Fin m) (v : ↑(C.A hub)) := v.val ∈ C.A (hub.succAbove i)
    let ban (i : Fin m) : Fin (m+1) :=
      if h : ∃ v, hit i v then hubColor (Classical.choose h) else 0
    have common {i j : Fin (m+1)} (hij : i ≠ j) {u v : V}
        (hui : u ∈ C.A i) (huj : u ∈ C.A j) (hvi : v ∈ C.A i) (hvj : v ∈ C.A j) : u = v :=
      Finset.card_le_one.mp (C.inter_le i j hij) _ (Finset.mem_inter.mpr ⟨hui,huj⟩)
        _ (Finset.mem_inter.mpr ⟨hvi,hvj⟩)
    have ban_at (i : Fin m) (v : V) (hv : v ∈ C.A hub) (hi : v ∈ C.A (hub.succAbove i)) :
        ban i = hubColor ⟨v,hv⟩ := by
      have h : ∃ v, hit i v := ⟨⟨v,hv⟩,hi⟩
      simp only [ban,dif_pos h]
      apply congrArg hubColor
      exact Subtype.ext (common (hub.ne_succAbove i) (Classical.choose h).property
        (Classical.choose_spec h) hv hi)
    let outside (v : V) : Finset (Fin m) := Finset.univ.filter fun i => v ∈ C.A (hub.succAbove i)
    have outside_mem (v : V) (i : Fin m) : i ∈ outside v ↔ v ∈ C.A (hub.succAbove i) := by
      simp [outside]
    have two (v : V) (hv : v ∉ C.A hub) (hs : C.IsShared v) : (outside v).card = 2 := by
      let full : Finset (Fin (m+1)) := Finset.univ.filter (fun i => v ∈ C.A i)
      have himage : (outside v).image hub.succAbove = full := by
        ext j
        simp only [full, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i,hi,rfl⟩
          exact (outside_mem v i).mp hi
        · intro hi
          obtain h | ⟨i,rfl⟩ := hub.eq_self_or_eq_succAbove j
          · exact False.elim (hv (h ▸ hi))
          · exact ⟨i,(outside_mem v i).mpr hi,rfl⟩
      have hcard : (outside v).card = full.card :=
        (Finset.card_image_of_injective _ Fin.succAbove_right_injective).symm.trans
          (congrArg Finset.card himage)
      have hsmall : ¬ 3 ≤ full.card := fun h => hv (pencil v h)
      have hlarge : ¬ full.card ≤ 1 := by
        intro h
        obtain ⟨a,b,hab,ha,hb⟩ := hs
        exact hab (Finset.card_le_one.mp h a (by simpa [full] using ha)
          b (by simpa [full] using hb))
      omega
    have support_inj {u v : V} (h : (outside u).card = 2) (heq : outside u = outside v) : u = v := by
      obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp h
      apply common (fun h => hab (Fin.succAbove_right_injective h))
        ((outside_mem u a).mp (by simp [hpair])) ((outside_mem u b).mp (by simp [hpair]))
        ((outside_mem v a).mp (by simp [← heq,hpair])) ((outside_mem v b).mp (by simp [← heq,hpair]))
    obtain ⟨pairColor, havoid, hcollision⟩ := color_two_sets ban
    let color (v : V) : Fin (m+1) :=
      if h : v ∈ C.A hub then hubColor ⟨v,h⟩ else pairColor (outside v)
    have separation {i : Fin (m+1)} {u v : V} (hu : u ∈ C.A hub) (hv : v ∉ C.A hub)
        (hui : u ∈ C.A i) (hvi : v ∈ C.A i) (hs : C.IsShared v) : color u ≠ color v := by
      intro heq
      obtain rfl | ⟨j,rfl⟩ := hub.eq_self_or_eq_succAbove i
      · exact hv hvi
      · apply havoid _ j (two v hv hs) ((outside_mem v j).mpr hvi)
        have hpair : pairColor (outside v) = hubColor ⟨u,hu⟩ := by
          simpa only [color,dif_pos hu,dif_neg hv] using heq.symm
        exact hpair.trans (ban_at j u hu hui).symm
    apply le_antisymm _ C.le_chromaticNumber
    apply SimpleGraph.Colorable.chromaticNumber_le
    apply C.colorable_of_sharedColoring color
    intro i u v hui hvi hu hv heq
    by_cases hubu : u ∈ C.A hub
    · by_cases hubv : v ∈ C.A hub
      · simp only [color,dif_pos hubu,dif_pos hubv] at heq
        exact congrArg Subtype.val (hubColor.injective heq)
      · exact (separation hubu hubv hui hvi hv heq).elim
    · by_cases hubv : v ∈ C.A hub
      · exact (separation hubv hubu hvi hui hu heq.symm).elim
      · obtain rfl | ⟨j,rfl⟩ := hub.eq_self_or_eq_succAbove i
        · exact (hubu hui).elim
        · simp only [color,dif_neg hubu,dif_neg hubv] at heq
          exact support_inj (two u hubu hu) (hcollision _ _ j (two u hubu hu) (two v hubv hv)
            ((outside_mem u j).mpr hui) ((outside_mem v j).mpr hvi) heq)

end PencilColor
