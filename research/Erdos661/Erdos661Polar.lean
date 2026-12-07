import FormalConjectures.ErdosProblems.«661»
import Mathlib

/-!
# A restricted construction for Erdős 661

Partial result on polar grids. Angles may have unbounded denominators, and
positive squared radii may be any rational numbers after a common rescaling.
-/

noncomputable section

namespace Erdos661Polar

open Polynomial IntermediateField
open scoped Polynomial ArithmeticFunction.Moebius IntermediateField

/-- The coefficient just below the leading one in a cyclotomic polynomial. -/
lemma cyclotomic_nextCoeff {n : ℕ} (hn : 0 < n) :
    -(cyclotomic n ℚ).nextCoeff = (ArithmeticFunction.moebius n : ℚ) := by
  let f : ℕ → ℚ := fun i => -(cyclotomic i ℚ).nextCoeff
  let g : ℕ → ℚ := fun i => if i = 1 then 1 else 0
  have sums : ∀ m > 0, ∑ i ∈ m.divisors, f i = g m := by
    intro m hm
    simp only [f, Finset.sum_neg_distrib]
    rw [← Monic.nextCoeff_prod _ _ (fun i _ => cyclotomic.monic i ℚ),
      prod_cyclotomic_eq_X_pow_sub_one hm ℚ]
    by_cases h : m = 1
    · subst m
      simpa [g] using congrArg Neg.neg (nextCoeff_X_sub_C (1 : ℚ))
    · have hd : (X ^ m - 1 : ℚ[X]).natDegree = m := by
        simpa using (natDegree_X_pow_sub_C (R := ℚ) (n := m) (r := 1))
      rw [nextCoeff_of_natDegree_pos (show 0 < (X ^ m - 1 : ℚ[X]).natDegree by omega), hd, coeff_sub, coeff_X_pow, coeff_one]
      simp [g, h, show m - 1 ≠ m by omega, show m - 1 ≠ 0 by omega]
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp sums n hn
  change f n = _
  rw [← inv, Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℚ) * g b)]
  simp [g, hn.ne']

/-- The normalized trace of a primitive root, and hence of its inverse, is a
Möbius value divided by the degree of the cyclotomic field. -/
lemma trace_primitive {E : Type*} [Field E] [CharZero E]
    [Algebra.IsIntegral ℚ E] {z : E} {m : ℕ} (hz : IsPrimitiveRoot z m) (hm : 0 < m) :
    Algebra.normalizedTrace ℚ E z = (ArithmeticFunction.moebius m : ℚ) / m.totient := by
  rw [Algebra.normalizedTrace_minpoly, ← cyclotomic_eq_minpoly_rat hz hm,
    natDegree_cyclotomic, cyclotomic_nextCoeff hm, smul_eq_mul]
  ring

/-- A quadratic relation restricts the relative field degree to one or two. -/
lemma quadratic_index {F E : Type*} [Field F] [Field E] [Algebra F E]
    (y : E) (b c : F) (h : y^2 + algebraMap F E b * y + algebraMap F E c = 0) :
    Module.finrank F F⟮y⟯ = 1 ∨ Module.finrank F F⟮y⟯ = 2 := by
  let p : F[X] := C 1 * X^2 + C b * X + C c
  have hd : p.natDegree = 2 := natDegree_quadratic (one_ne_zero : (1:F) ≠ 0)
  have hp : p ≠ 0 := by intro e; simp [e] at hd
  have he : aeval y p = 0 := by simpa [p] using h
  have hi : IsIntegral F y := isAlgebraic_iff_isIntegral.mp ⟨p, hp, he⟩
  let := adjoin.finiteDimensional hi
  have hpos := Module.finrank_pos (R := F) (M := F⟮y⟯)
  have hle := natDegree_le_of_dvd (minpoly.dvd F y he) hp
  rw [← adjoin.finrank hi] at hle
  omega

/-- Interchanging the two generators counts the same total degree. -/
lemma degree_balance {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E]
    (D z : E) :
    Module.finrank ℚ ℚ⟮D⟯ * Module.finrank ℚ⟮D⟯ ℚ⟮D⟯⟮z⟯ =
    Module.finrank ℚ ℚ⟮z⟯ * Module.finrank ℚ⟮z⟯ ℚ⟮z⟯⟮D⟯ := by
  rw [Module.finrank_mul_finrank, Module.finrank_mul_finrank]
  exact congrArg (fun K : IntermediateField ℚ E => Module.finrank ℚ K)
    (adjoin_simple_comm ℚ D z)

private def traceValues : Finset ℚ := {-4, -2, -1, 0, 1, 2, 4}

/-- The trace of the angular term, multiplied by the degree of the squared
distance, has only seven possible values. -/
lemma angle_trace_values {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E]
    {D z : E} {m : ℕ} (hz : IsPrimitiveRoot z m) (hm : 0 < m)
    (u : ℚ) (hu : u ≠ 0)
    (h : (u:E)^2 - 2*D*u + (1-D)^2 = u * (z + z⁻¹)) :
    (Module.finrank ℚ ℚ⟮D⟯ : ℚ) * Algebra.normalizedTrace ℚ E (z + z⁻¹) ∈ traceValues := by
  let d := AdjoinSimple.gen ℚ D
  let w : ℚ⟮D⟯ := ((u : ℚ⟮D⟯)^2 - 2*d*u + (1-d)^2) / u
  have huw : (u:E) ≠ 0 := by exact_mod_cast hu
  have zne : z ≠ 0 := hz.ne_zero hm.ne'
  have hw : (w : E) = z + z⁻¹ := by
    change ((u:E)^2 - 2*D*u + (1-D)^2) / u = _
    exact (div_eq_iff huw).mpr (by rw [h, mul_comm])
  have ha := quadratic_index (F := ℚ⟮D⟯) z (-w) 1 (by
    change z^2 + -(w:E)*z + 1 = 0
    rw [hw]
    field_simp
    ring)
  let v := AdjoinSimple.gen ℚ z
  let b : ℚ⟮z⟯ := -2*(1+u)
  let c : ℚ⟮z⟯ := 1 + (u:ℚ⟮z⟯)^2 - u*(v+v⁻¹)
  have hb := quadratic_index (F := ℚ⟮z⟯) D b c (by
    change D^2 + (-2*(1+(u:E)))*D + (1+(u:E)^2-u*(z+z⁻¹)) = 0
    linear_combination h)
  have eqn := degree_balance D z
  have hzint := Algebra.IsIntegral.isIntegral (R := ℚ) z
  rw [adjoin.finrank hzint, ← cyclotomic_eq_minpoly_rat hz hm, natDegree_cyclotomic] at eqn
  rw [map_add, trace_primitive hz hm, trace_primitive hz.inv hm]
  have hφ : (m.totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rw [ha, hb] at eqn <;>
    have eqn' := congrArg (Nat.cast : ℕ → ℚ) eqn <;>
    push_cast at eqn' <;>
    rcases ArithmeticFunction.moebius_eq_or m with hμ | hμ | hμ <;>
    simp only [hμ, Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    simp only [traceValues, Finset.mem_insert, Finset.mem_singleton] <;>
    field_simp <;> grind

private def quadraticRoots {F : Type*} [Field F] [DecidableEq F] (a b c : F) : Finset F :=
  (C a * X^2 + C b * X + C c).roots.toFinset

private lemma quadraticRoots_card {F : Type*} [Field F] [DecidableEq F] (a b c : F) :
    (quadraticRoots a b c).card ≤ 2 :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans natDegree_quadratic_le)

private lemma mem_quadraticRoots {F : Type*} [Field F] [DecidableEq F] {a b c y : F}
    (ha : a ≠ 0) (hy : a*y^2 + b*y + c = 0) : y ∈ quadraticRoots a b c := by
  have hn : C a * X^2 + C b * X + C c ≠ 0 := by
    intro e
    have := natDegree_quadratic (b := b) (c := c) ha
    simp [e] at this
  simpa [quadraticRoots, Polynomial.mem_roots hn, IsRoot.def] using hy

private abbrev AlgC := algebraicClosure ℚ ℂ
local instance : Algebra.IsIntegral ℚ AlgC :=
  ⟨fun x => (isIntegral_algHom_iff AlgC.val AlgC.val.injective).mp
    (mem_algebraicClosure_iff'.mp x.property)⟩

private abbrev tr := Algebra.normalizedTrace ℚ AlgC
private abbrev deg (D : AlgC) : ℚ := Module.finrank ℚ ℚ⟮D⟯

private lemma deg_ne_zero (D : AlgC) : deg D ≠ 0 := by
  let := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) D)
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮D⟯)).ne'

private def radiiFor (D : AlgC) : Finset ℚ :=
  traceValues.biUnion fun t => quadraticRoots (deg D) (-(2*deg D*tr D+t)) (deg D*tr ((1-D)^2))

private lemma radiiFor_card (D : AlgC) : (radiiFor D).card ≤ 14 := by
  have h := Finset.card_biUnion_le_card_mul traceValues
    (fun t => quadraticRoots (deg D) (-(2*deg D*tr D+t)) (deg D*tr ((1-D)^2)))
    2 (fun _ _ => quadraticRoots_card ..)
  exact h.trans (by decide)

private lemma rational_trace (q : ℚ) : tr (q : AlgC) = q :=
  Algebra.normalizedTrace_algebraMap_apply_eq_self ℚ AlgC q

private lemma radius_mem {D z : AlgC} {m : ℕ} (hz : IsPrimitiveRoot z m) (hm : 0 < m)
    {u : ℚ} (hu : u ≠ 0)
    (h : (u:AlgC)^2 - 2*D*u + (1-D)^2 = u * (z + z⁻¹)) :
    u ∈ radiiFor D := by
  let t := deg D * tr (z + z⁻¹)
  refine Finset.mem_biUnion.mpr ⟨t, angle_trace_values hz hm u hu h, ?_⟩
  apply mem_quadraticRoots (deg_ne_zero D)
  have hlin : (↑(u^2) : AlgC) - (2*u : ℚ) • D + (1-D)^2 = u • (z+z⁻¹) := by
    simpa only [Algebra.smul_def, eq_ratCast, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat]
      using (by linear_combination h :
        (u:AlgC)^2 - (2*(u:AlgC))*D + (1-D)^2 = u*(z+z⁻¹))
  have hh := congrArg tr hlin
  simp only [map_add, map_sub, map_smul, rational_trace, smul_eq_mul] at hh
  dsimp only [t]
  rw [map_add]
  linear_combination (deg D)*hh

open ComplexConjugate

/-- In coordinates with the common center at zero, the squared radius is
rational and the angle is a rational multiple of π. Zero is allowed. -/
def RationalPolar (z : ℂ) : Prop :=
  (∃ u : ℚ, (u:ℝ) = Complex.normSq z) ∧ (z = 0 ∨ IsOfFinOrder (z / conj z))

private lemma mul_conj_radius {z : ℂ} {u : ℚ} (hu : (u:ℝ) = Complex.normSq z) :
    (u:ℂ) = conj z * z := by
  simpa only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_ratCast]
    using congrArg Complex.ofReal hu

private lemma pin_value (z : ℂ) :
    (Complex.normSq (z-1) : ℂ) = (conj z-1)*(z-1) := by
  simp [Complex.normSq_eq_conj_mul_self]

private lemma polar_algebraic_distance {z : ℂ} (h : RationalPolar z) :
    (Complex.normSq (z-1) : ℂ) ∈ AlgC := by
  obtain ⟨⟨u, hu⟩, hz | hζ⟩ := h
  · simp [hz]
  by_cases hzero : z = 0
  · simp [hzero]
  have hc : conj z ≠ 0 := by simpa
  obtain ⟨m,hm,hpow⟩ := hζ.exists_pow_eq_one
  have hξ : IsIntegral ℚ (z/conj z) := IsIntegral.of_pow hm (hpow ▸ isIntegral_one)
  have hprod := mul_conj_radius hu
  have hsq : z^2 = (u:ℂ)*(z/conj z) := by rw [hprod]; field_simp
  have hzm : z ∈ AlgC := mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (by decide : 0 < 2) (hsq ▸ (isIntegral_algebraMap.mul hξ)))
  have hcm : conj z ∈ AlgC := by
    rw [show conj z = (u:ℂ)/z from (eq_div_iff hzero).mpr hprod.symm]
    exact AlgC.div_mem (AlgC.algebraMap_mem u) hzm
  rw [pin_value]
  exact AlgC.mul_mem (AlgC.sub_mem hcm AlgC.one_mem) (AlgC.sub_mem hzm AlgC.one_mem)

private def pointsFor (D : AlgC) : Finset ℂ :=
  (radiiFor D).biUnion fun u => quadraticRoots (1:ℂ) ((D:ℂ)-1-u) (u:ℂ)

private lemma pointsFor_card (D : AlgC) : (pointsFor D).card ≤ 28 :=
  (Finset.card_biUnion_le_card_mul _ _ 2 (fun _ _ => quadraticRoots_card ..)).trans
    (Nat.mul_le_mul_right 2 (radiiFor_card D))

private lemma polar_mem_pointsFor {z : ℂ} (h : RationalPolar z) (D : AlgC)
    (hD : (D:ℂ) = Complex.normSq (z-1)) : z ∈ pointsFor D := by
  obtain ⟨⟨u,hu⟩,hdir⟩ := h
  have hprod := mul_conj_radius hu
  have he := hD.trans (pin_value z)
  refine Finset.mem_biUnion.mpr ⟨u, ?_, mem_quadraticRoots one_ne_zero ?_⟩
  · by_cases hz : z = 0
    · subst z
      have hu0 : u = 0 := by exact_mod_cast (hu.trans Complex.normSq_zero)
      have hD1 : D = 1 := by apply Subtype.ext; simpa using he
      subst u
      subst D
      exact Finset.mem_biUnion.mpr ⟨0, by decide, mem_quadraticRoots (deg_ne_zero 1) (by simp)⟩
    have hc : conj z ≠ 0 := by simpa
    have hu0 : u ≠ 0 := by
      intro e
      exact hz (Complex.normSq_eq_zero.mp (by simp [e] at hu; exact hu.symm))
    have hζ := hdir.resolve_left hz
    obtain ⟨m,hm,hpow⟩ := hζ.exists_pow_eq_one
    let w : AlgC := ⟨z/conj z, mem_algebraicClosure_iff'.mpr
      (IsIntegral.of_pow hm (hpow ▸ isIntegral_one))⟩
    have hp : IsPrimitiveRoot w (orderOf (z/conj z)) :=
      (IsPrimitiveRoot.orderOf (z/conj z)).of_map_of_injective (f := AlgC.val) AlgC.val.injective
    apply radius_mem hp hζ.orderOf_pos hu0
    apply AlgC.val.injective
    change (u:ℂ)^2 - 2*(D:ℂ)*u + (1-(D:ℂ))^2 =
      u*(z/conj z + (z/conj z)⁻¹)
    rw [he, hprod]
    field_simp
    ring
  · rw [he, hprod]
    ring

/-- A circle centered at 1 contains at most 28 points of this entire polar
grid, uniformly in all radii and angle denominators. -/
theorem polar_circle_card (S : Finset ℂ) (r : ℝ)
    (hS : ∀ z ∈ S, RationalPolar z) (hr : ∀ z ∈ S, Complex.normSq (z-1) = r) :
    S.card ≤ 28 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hm := (hr p hp) ▸ polar_algebraic_distance (hS p hp)
  let D : AlgC := ⟨(r:ℂ), hm⟩
  exact (Finset.card_le_card (t := pointsFor D) (fun z hz =>
    polar_mem_pointsFor (hS z hz) D (congrArg Complex.ofReal (hr z hz).symm))).trans
    (pointsFor_card D)

/-- Normalizing any noncentral pin preserves the polar condition. -/
lemma RationalPolar.div {z a : ℂ} (hz : RationalPolar z) (ha : RationalPolar a) (ha0 : a ≠ 0) :
    RationalPolar (z/a) := by
  obtain ⟨⟨u,hu⟩,hzu⟩ := hz
  obtain ⟨⟨v,hv⟩,hav⟩ := ha
  refine ⟨⟨u/v, by rw [Rat.cast_div, Complex.normSq_div, hu, hv]⟩, ?_⟩
  rcases hzu with rfl | hu'
  · exact Or.inl (zero_div a)
  right
  obtain ⟨m,hm,hm1⟩ := hu'.exists_pow_eq_one
  obtain ⟨n,hn,hn1⟩ := (hav.resolve_left ha0).exists_pow_eq_one
  have hr : (z/a)/conj (z/a) = (z/conj z)/(a/conj a) := by
    rw [map_div₀]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hr]
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [div_pow, pow_mul, hm1, one_pow, Nat.mul_comm m n, pow_mul, hn1, one_pow, one_div_one]

/-- Every noncentral pin in the grid sees at least one distinct distance per
28 points of an arbitrary finite subset of the grid. -/
theorem pinned_distance_bound (a : ℂ) (ha : RationalPolar a) (ha0 : a ≠ 0)
    (B : Finset ℂ) (hB : ∀ z ∈ B, RationalPolar z) :
    B.card ≤ 28 * (B.image (fun z => dist a z)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro r _
  let s := B.filter fun z => dist a z = r
  let S := s.image fun z => z/a
  have hinj : Function.Injective (fun z : ℂ => z/a) := fun _ _ => (div_left_inj' ha0).mp
  change s.card ≤ 28
  rw [← Finset.card_image_of_injective s hinj]
  apply polar_circle_card S (r^2 / Complex.normSq a)
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact (hB z (Finset.mem_filter.mp hz).1).div ha ha0
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have hd := (Finset.mem_filter.mp hz).2
    rw [show z/a-1 = (z-a)/a by field_simp, Complex.normSq_div, Complex.normSq_eq_norm_sq]
    rw [← dist_eq_norm, dist_comm]
    rw [hd]

/-- One noncentral polar point of the first color suffices. The second color
may use any subset of arbitrarily many rational-angle rings. -/
theorem cross_distance_bound (A B : Finset ℂ)
    (hA : ∃ a ∈ A, a ≠ 0 ∧ RationalPolar a)
    (hB : ∀ z ∈ B, RationalPolar z) :
    B.card ≤ 28 * ((A ×ˢ B).image (fun p : ℂ × ℂ => dist p.1 p.2)).card := by
  classical
  obtain ⟨a,ha,ha0,hpa⟩ := hA
  refine (pinned_distance_bound a hpa ha0 B hB).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro d hd
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hd
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩

/-- The same bound for the platform's exact planar distance-set definition.
The map e gives the usual complex coordinate of a Euclidean point. -/
theorem plane_crossDistanceSet_bound (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∃ a ∈ A, a ≠ 0 ∧ RationalPolar (Complex.orthonormalBasisOneI.repr.symm a))
    (hB : ∀ b ∈ B, RationalPolar (Complex.orthonormalBasisOneI.repr.symm b)) :
    B.card ≤ 28 * (Erdos661.crossDistanceSet A B).card := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨a,ha,ha0,hpa⟩ := hA
  have hz : e a ≠ 0 := fun h => ha0 (e.injective (h.trans e.map_zero.symm))
  have hb := pinned_distance_bound (e a) hpa hz (B.image e) (by
    intro z hz'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz'
    exact hB b hb)
  rw [Finset.card_image_of_injective B e.injective] at hb
  refine hb.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro r hr
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, (e.dist_map a b).symm⟩

end Erdos661Polar
