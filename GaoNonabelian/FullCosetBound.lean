import GaoNonabelian.OddCommSubsetBound
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Full Coset Obstruction Theorem (`full_coset_impossible`)

This file proves the abelianization surjectivity lemmas and `full_coset_impossible` for
distinct-element full coset subsets.
-/

namespace GaoNonabelian

open scoped Pointwise commutatorElement

section FullCoset

/-- Multiplication in `G ⧸ commutator G` is commutative. -/
private lemma commutatorQuotient_mul_comm {G : Type*} [Group G] (x y : G ⧸ commutator G) :
    x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      change (QuotientGroup.mk (a * b) : G ⧸ commutator G) = QuotientGroup.mk (b * a)
      rw [QuotientGroup.eq]
      have heq : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [heq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)

/-- Conjugation by `a₀⁻¹` restricts to an automorphism of `M := commutator K`. -/
private def conjAutComm {K : Type*} [Group K] (a₀ : K) :
    ↥(commutator K) ≃* ↥(commutator K) where
  toFun m := ⟨a₀⁻¹ * m.1 * a₀, Subgroup.Normal.conj_mem' inferInstance m.1 m.2 a₀⟩
  invFun m := ⟨a₀ * m.1 * a₀⁻¹, (inferInstance : (commutator K).Normal).conj_mem m.1 m.2 a₀⟩
  left_inv m := Subtype.ext (by group)
  right_inv m := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

private lemma comm_le_comap_aut {M : Type*} [Group M] (e : M ≃* M) :
    commutator M ≤ (commutator M).comap e.toMonoidHom := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  change e ⁅a, b⁆ ∈ Subgroup.closure (commutatorSet M)
  rw [map_commutatorElement, ← commutator_eq_closure]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (e a)) (Subgroup.mem_top (e b))

/-- Conjugation by `a₀⁻¹` on `M` descends to an automorphism `αQ` of `↥M ⧸ commutator ↥M`. -/
private def conjAutAb {K : Type*} [Group K] (a₀ : K) :
    ↥(commutator K) ⧸ commutator ↥(commutator K) ≃*
      ↥(commutator K) ⧸ commutator ↥(commutator K) where
  toFun := QuotientGroup.lift (commutator _)
    ((QuotientGroup.mk' (commutator _)).comp (conjAutComm a₀).toMonoidHom)
    (fun x hx => by
      change (QuotientGroup.mk (conjAutComm a₀ x) : _ ⧸ commutator _) = 1
      rw [QuotientGroup.eq_one_iff]
      exact comm_le_comap_aut (conjAutComm a₀) hx)
  invFun := QuotientGroup.lift (commutator _)
    ((QuotientGroup.mk' (commutator _)).comp (conjAutComm a₀).symm.toMonoidHom)
    (fun x hx => by
      change (QuotientGroup.mk ((conjAutComm a₀).symm x) : _ ⧸ commutator _) = 1
      rw [QuotientGroup.eq_one_iff]
      exact comm_le_comap_aut (conjAutComm a₀).symm hx)
  left_inv q := QuotientGroup.induction_on q (fun m => by simp)
  right_inv q := QuotientGroup.induction_on q (fun m => by simp)
  map_mul' := map_mul _

/-- Helper: `q ↦ α_Q q * q⁻¹` is a group homomorphism on `↥M ⧸ commutator ↥M`. -/
private def conjDivHom {K : Type*} [Group K] (a₀ : K) :
    ↥(commutator K) ⧸ commutator ↥(commutator K) →*
      ↥(commutator K) ⧸ commutator ↥(commutator K) where
  toFun q := conjAutAb a₀ q * q⁻¹
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, mul_inv_rev]
    calc conjAutAb a₀ x * conjAutAb a₀ y * (y⁻¹ * x⁻¹)
        = conjAutAb a₀ x * ((conjAutAb a₀ y * y⁻¹) * x⁻¹) := by simp only [mul_assoc]
      _ = conjAutAb a₀ x * (x⁻¹ * (conjAutAb a₀ y * y⁻¹)) := by
          rw [commutatorQuotient_mul_comm (conjAutAb a₀ y * y⁻¹) x⁻¹]
      _ = (conjAutAb a₀ x * x⁻¹) * (conjAutAb a₀ y * y⁻¹) := by simp only [mul_assoc]

/-- When `K = ⟨a₀⟩ [K, K]`, the map `q ↦ conjAutAb a₀ q * q⁻¹` on `↥M ⧸ commutator ↥M`
is surjective (hence bijective when `commutator K` is finite). -/
lemma abelianization_conj_div_surjective {K : Type*} [Group K]
    (a₀ : K) (hgen : ∀ u : K, ∃ r : ℤ, ∃ m ∈ commutator K, u = a₀ ^ r * m) :
    Function.Surjective (conjDivHom a₀) := by
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α := conjAutComm a₀
  let αQ := conjAutAb a₀
  let φ := conjDivHom a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hpow_conj : ∀ (k : ℤ) (m : ↥M),
      a₀⁻¹ ^ k * m.1 * a₀ ^ k ∈ M := fun k m => by
    have : a₀⁻¹ ^ k * m.1 * a₀ ^ k = (a₀ ^ k)⁻¹ * m.1 * (a₀ ^ k) := by rw [inv_zpow]
    rw [this]
    exact Subgroup.Normal.conj_mem' inferInstance m.1 m.2 (a₀ ^ k)
  let conjPow : ℤ → ↥M →* ↥M := fun k =>
    { toFun := fun m => ⟨a₀⁻¹ ^ k * m.1 * a₀ ^ k, hpow_conj k m⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hαQ_nat : ∀ (n : ℕ) (m : ↥M),
      π (conjPow n m) = (αQ^[n]) (π m) := by
    intro n
    induction n with
    | zero =>
      intro m
      have : conjPow 0 m = m := Subtype.ext (by simp [conjPow])
      simp [this]
    | succ n ihn =>
      intro m
      have hstep : conjPow (n + 1 : ℕ) m = α (conjPow n m) := by
        apply Subtype.ext
        dsimp [conjPow, α, conjAutComm]
        simp only [zpow_add, zpow_one]
        group
      rw [hstep]
      have h1 : π (α (conjPow n m)) = αQ (π (conjPow n m)) := rfl
      rw [h1, ihn m, Function.iterate_succ_apply']
  have hαQ_neg : ∀ (n : ℕ) (m : ↥M),
      π (conjPow (-(n : ℤ)) m) = (αQ.symm^[n]) (π m) := by
    intro n
    induction n with
    | zero =>
      intro m
      have : conjPow 0 m = m := Subtype.ext (by simp [conjPow])
      simpa using congrArg π this
    | succ n ihn =>
      intro m
      have hstep : conjPow (-((n + 1 : ℕ) : ℤ)) m = α.symm (conjPow (-(n : ℤ)) m) := by
        apply Subtype.ext
        dsimp [conjPow, α, conjAutComm, MulEquiv.symm]
        simp only [neg_add, zpow_add, zpow_neg, zpow_one]
        group
      rw [hstep]
      have h1 : π (α.symm (conjPow (-(n : ℤ)) m)) = αQ.symm (π (conjPow (-(n : ℤ)) m)) := rfl
      rw [h1, ihn m, Function.iterate_succ_apply']
  have hrange_αQ : ∀ {q : Q}, q ∈ φ.range → αQ q ∈ φ.range := by
    rintro q ⟨x, rfl⟩
    refine ⟨αQ x, ?_⟩
    change conjAutAb a₀ (αQ x) * (αQ x)⁻¹ = αQ (conjAutAb a₀ x * x⁻¹)
    rw [map_mul, map_inv]
  have hrange_αQ_inv : ∀ {q : Q}, q ∈ φ.range → αQ.symm q ∈ φ.range := by
    rintro q ⟨x, rfl⟩
    refine ⟨αQ.symm x, ?_⟩
    change conjAutAb a₀ (αQ.symm x) * (αQ.symm x)⁻¹ = αQ.symm (conjAutAb a₀ x * x⁻¹)
    rw [map_mul, map_inv]
    change αQ (αQ.symm x) * (αQ.symm x)⁻¹ = αQ.symm (αQ x) * (αQ.symm x)⁻¹
    rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  have hrange_αQ_nat : ∀ (n : ℕ) {q : Q}, q ∈ φ.range → (αQ^[n]) q ∈ φ.range := by
    intro n q hq
    induction n with
    | zero => simpa using hq
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact hrange_αQ ihn
  have hrange_αQ_neg : ∀ (n : ℕ) {q : Q}, q ∈ φ.range → (αQ.symm^[n]) q ∈ φ.range := by
    intro n q hq
    induction n with
    | zero => simpa using hq
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact hrange_αQ_inv ihn
  have hrange_conjPow : ∀ (k : ℤ) {m : ↥M}, π m ∈ φ.range → π (conjPow k m) ∈ φ.range := by
    intro k m hm
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [hαQ_nat]; exact hrange_αQ_nat n hm
    · rw [hαQ_neg]; exact hrange_αQ_neg n hm
  have hpow_diff_range : ∀ (k : ℤ) (m : ↥M), π (conjPow k m) * (π m)⁻¹ ∈ φ.range := by
    have hnat_diff : ∀ (n : ℕ) (q : Q), (αQ^[n]) q * q⁻¹ ∈ φ.range := by
      intro n
      induction n with
      | zero => intro q; simp only [Function.iterate_zero_apply, mul_inv_cancel]; exact φ.range.one_mem
      | succ n ihn =>
        intro q
        have h1 : (αQ^[n + 1]) q * q⁻¹ = φ ((αQ^[n]) q) * ((αQ^[n]) q * q⁻¹) := by
          rw [Function.iterate_succ_apply']
          change αQ ((αQ^[n]) q) * q⁻¹ =
            (αQ ((αQ^[n]) q) * ((αQ^[n]) q)⁻¹) * ((αQ^[n]) q * q⁻¹)
          group
        rw [h1]
        exact φ.range.mul_mem ⟨(αQ^[n]) q, rfl⟩ (ihn q)
    have hneg_diff : ∀ (n : ℕ) (q : Q), (αQ.symm^[n]) q * q⁻¹ ∈ φ.range := by
      intro n q
      have hid : (αQ^[n]) ((αQ.symm^[n]) q) = q := by
        induction n generalizing q with
        | zero => rfl
        | succ n ihn' =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
          exact ihn' (αQ.symm q) |> fun h => by
            simpa [Function.iterate_succ_apply', MulEquiv.apply_symm_apply] using
              congrArg αQ h
      have h1 : (αQ.symm^[n]) q * q⁻¹ =
          ((αQ^[n]) ((αQ.symm^[n]) q) * ((αQ.symm^[n]) q)⁻¹)⁻¹ := by
        rw [hid, mul_inv_rev, inv_inv, hQ_comm]
      rw [h1]
      exact φ.range.inv_mem (hnat_diff n ((αQ.symm^[n]) q))
    intro k m
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [hαQ_nat]; exact hnat_diff n (π m)
    · rw [hαQ_neg]; exact hneg_diff n (π m)
  have hrange_top : φ.range = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using QuotientGroup.induction_on with
    | _ m =>
      rcases m with ⟨m_val, hmM⟩
      change π ⟨m_val, hmM⟩ ∈ φ.range
      have hcomm_mem : m_val ∈ Subgroup.closure (commutatorSet K) := by
        simpa [M, commutator_eq_closure] using hmM
      induction hcomm_mem using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨u, v, rfl⟩
        rcases hgen u with ⟨r, m₁, hm₁, rfl⟩
        rcases hgen v with ⟨s, m₂, hm₂, rfl⟩
        let A_el : ↥M := conjPow s ⟨m₁, hm₁⟩ * ⟨m₂, hm₂⟩
        let B_el : ↥M := conjPow r ⟨m₂, hm₂⟩ * ⟨m₁, hm₁⟩
        have huv_eq : (⟨⁅a₀ ^ r * m₁, a₀ ^ s * m₂⁆,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : ↥M) =
            conjPow (-(r + s)) (A_el * B_el⁻¹) := by
          apply Subtype.ext
          simp only [commutatorElement_def, conjPow, A_el, B_el, MonoidHom.coe_mk, OneHom.coe_mk,
            Subgroup.coe_mul, InvMemClass.coe_inv]
          simp only [zpow_neg, zpow_add, inv_zpow]
          group
        rw [huv_eq]
        apply hrange_conjPow
        simp only [A_el, B_el, map_mul, map_inv]
        have hrearr : π (conjPow s ⟨m₁, hm₁⟩) * π ⟨m₂, hm₂⟩ *
            (π (conjPow r ⟨m₂, hm₂⟩) * π ⟨m₁, hm₁⟩)⁻¹ =
            (π (conjPow s ⟨m₁, hm₁⟩) * (π ⟨m₁, hm₁⟩)⁻¹) *
            (π (conjPow r ⟨m₂, hm₂⟩) * (π ⟨m₂, hm₂⟩)⁻¹)⁻¹ := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv]
          calc π (conjPow s ⟨m₁, hm₁⟩) * π ⟨m₂, hm₂⟩ * ((π ⟨m₁, hm₁⟩)⁻¹ * (π (conjPow r ⟨m₂, hm₂⟩))⁻¹)
              = π (conjPow s ⟨m₁, hm₁⟩) * (π ⟨m₂, hm₂⟩ * (π ⟨m₁, hm₁⟩)⁻¹) * (π (conjPow r ⟨m₂, hm₂⟩))⁻¹ := by
                  simp only [mul_assoc]
            _ = π (conjPow s ⟨m₁, hm₁⟩) * ((π ⟨m₁, hm₁⟩)⁻¹ * π ⟨m₂, hm₂⟩) * (π (conjPow r ⟨m₂, hm₂⟩))⁻¹ := by
                  rw [hQ_comm (π ⟨m₂, hm₂⟩) (π ⟨m₁, hm₁⟩)⁻¹]
            _ = (π (conjPow s ⟨m₁, hm₁⟩) * (π ⟨m₁, hm₁⟩)⁻¹) *
                  (π ⟨m₂, hm₂⟩ * (π (conjPow r ⟨m₂, hm₂⟩))⁻¹) := by
                  simp only [mul_assoc]
        rw [hrearr]
        exact φ.range.mul_mem (hpow_diff_range s _) (φ.range.inv_mem (hpow_diff_range r _))
      | one =>
        have : (⟨1, Subgroup.one_mem M⟩ : ↥M) = 1 := rfl
        rw [this, map_one]
        exact φ.range.one_mem
      | mul x y hx hy ihx ihy =>
        have hx' : x ∈ M := by simpa [M, commutator_eq_closure] using hx
        have hy' : y ∈ M := by simpa [M, commutator_eq_closure] using hy
        have hmul_sub : (⟨x * y, Subgroup.mul_mem M hx' hy'⟩ : ↥M) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
        rw [hmul_sub, map_mul]
        exact φ.range.mul_mem (ihx hx' (Subgroup.mem_top _)) (ihy hy' (Subgroup.mem_top _))
      | inv x hx ihx =>
        have hx' : x ∈ M := by simpa [M, commutator_eq_closure] using hx
        have hinv_sub : (⟨x⁻¹, Subgroup.inv_mem M hx'⟩ : ↥M) = (⟨x, hx'⟩)⁻¹ := rfl
        rw [hinv_sub, map_inv]
        exact φ.range.inv_mem (ihx hx' (Subgroup.mem_top _))
  intro q
  exact (hrange_top ▸ Subgroup.mem_top q : q ∈ φ.range)

/-- No finite abelian group `Q` with a unique element of order `2` admits a bijection
`q ↦ αQ q * q⁻¹` for an automorphism `αQ`. -/
lemma no_bijective_conj_div_of_unique_involution {Q : Type*} [Group Q] [Finite Q]
    (hcomm : ∀ x y : Q, x * y = y * x)
    (huniq : ∃ j : Q, j ≠ 1 ∧ j ^ 2 = 1 ∧ ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = j)
    (αQ : Q ≃* Q)
    (hsurj : Function.Surjective (fun q => αQ q * q⁻¹)) : False := by
  let φ : Q →* Q :=
    { toFun := fun q => αQ q * q⁻¹
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, mul_inv_rev]
        calc αQ x * αQ y * (y⁻¹ * x⁻¹)
            = αQ x * ((αQ y * y⁻¹) * x⁻¹) := by simp only [mul_assoc]
          _ = αQ x * (x⁻¹ * (αQ y * y⁻¹)) := by rw [hcomm (αQ y * y⁻¹) x⁻¹]
          _ = (αQ x * x⁻¹) * (αQ y * y⁻¹) := by simp only [mul_assoc] }
  have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hsurj
  rcases huniq with ⟨j, hj1, hj2, hj_all⟩
  have hαj_sq : (αQ j) ^ 2 = 1 := by rw [← map_pow, hj2, map_one]
  rcases hj_all (αQ j) hαj_sq with h1 | heq
  · exact hj1 (αQ.injective (h1.trans (map_one αQ).symm))
  · have hφj : φ j = φ 1 := by simp [φ, heq]
    exact hj1 (hinj hφj)

/-- Any finite abelian group `Q` with `2 ∣ Nat.card Q` and `¬ 4 ∣ Nat.card Q` has a unique
element of order `2`. -/
lemma unique_involution_of_two_dvd_not_four_dvd {Q : Type*} [Group Q] [Fintype Q]
    (hcomm : ∀ x y : Q, x * y = y * x)
    (h2 : 2 ∣ Fintype.card Q) (hnot4 : ¬ 4 ∣ Fintype.card Q) :
    ∃ j : Q, j ≠ 1 ∧ j ^ 2 = 1 ∧ ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = j := by
  obtain ⟨j, hj_ord⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hj1 : j ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hj_ord; norm_num at hj_ord
  have hj2 : j ^ 2 = 1 := by rw [← hj_ord, pow_orderOf_eq_one]
  refine ⟨j, hj1, hj2, fun x hx2 => ?_⟩
  by_contra hneither
  push Not at hneither
  let H : Subgroup Q :=
    { carrier := {1, j, x, j * x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        have hjj : j * j = 1 := by simpa [sq] using hj2
        have hxx : x * x = 1 := by simpa [sq] using hx2
        rcases ha with rfl | haj | hax | hajx
        · rcases hb with rfl | hbj | hbx | hbjx
          · simp
          · simp [hbj]
          · simp [hbx]
          · simp [hbjx]
        · rw [haj]; rcases hb with rfl | hbj | hbx | hbjx
          · simp
          · left; rw [hbj]; exact hjj
          · right; right; right; rw [hbx]
          · right; right; left; rw [hbjx, ← mul_assoc, hjj, one_mul]
        · rw [hax]; rcases hb with rfl | hbj | hbx | hbjx
          · simp
          · right; right; right; rw [hbj]; exact hcomm x j
          · left; rw [hbx]; exact hxx
          · right; left; rw [hbjx, hcomm j x, ← mul_assoc, hxx, one_mul]
        · rw [hajx]; rcases hb with rfl | hbj | hbx | hbjx
          · simp
          · right; right; left; rw [hbj, mul_assoc, hcomm x j, ← mul_assoc, hjj, one_mul]
          · right; left; rw [hbx, mul_assoc, hxx, mul_one]
          · left; rw [hbjx]; calc (j * x) * (j * x) = (j * x) * (x * j) := by rw [hcomm j x]
              _ = j * (x * x) * j := by simp only [mul_assoc]
              _ = 1 := by rw [hxx, mul_one, hjj]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        have hj_inv : j⁻¹ = j := inv_eq_of_mul_eq_one_right (by simpa [sq] using hj2)
        have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
        rcases ha with rfl | haj | hax | hajx
        · simp
        · right; left; rw [haj]; exact hj_inv
        · right; right; left; rw [hax]; exact hx_inv
        · right; right; right; rw [hajx, mul_inv_rev, hj_inv, hx_inv, hcomm] }
  have hjx_ne1 : j * x ≠ 1 := fun h1 => by
    have hinv : x = j⁻¹ := eq_inv_of_mul_eq_one_right h1
    have hj_inv : j⁻¹ = j := inv_eq_of_mul_eq_one_right (by simpa [sq] using hj2)
    exact hneither.2 (hinv.trans hj_inv)
  have hjx_nej : j * x ≠ j := fun h1 => hneither.1 (mul_left_cancel (a := j) (by simpa using h1))
  have hjx_nex : j * x ≠ x := fun h1 => hj1 (mul_right_cancel (b := x) (by simpa using h1))
  have hHcard : Nat.card ↥H = 4 := by
    classical
    have hfin : ({1, j, x, j * x} : Finset Q).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hj1.symm, hneither.1.symm, hjx_ne1.symm]),
        Finset.card_insert_of_notMem (by simp [hneither.2.symm, hjx_nej.symm]),
        Finset.card_pair hjx_nex.symm]
    rw [← hfin, Nat.card_eq_fintype_card, ← Fintype.card_coe ({1, j, x, j * x} : Finset Q)]
    exact Fintype.card_congr ⟨fun ⟨a, ha⟩ => ⟨a, by simpa [H] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a, by simpa [H] using ha⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have hdvd : Nat.card ↥H ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card H
  rw [hHcard, Nat.card_eq_fintype_card] at hdvd
  exact hnot4 hdvd

/-- A group `M` of order `6` has `2 ∣ Nat.card (M ⧸ commutator M)`. -/
lemma order_six_two_dvd_abelianization {M : Type*} [Group M] [Fintype M]
    (hcard : Fintype.card M = 6) :
    2 ∣ Nat.card (M ⧸ commutator M) := by
  classical
  have h3 : 3 ∣ Fintype.card M := by rw [hcard]; norm_num
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card 3 h3
  let N : Subgroup M := Subgroup.zpowers g
  have hNcard : Fintype.card ↥N = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg_ord]
  have hNidx : N.index = 2 := by
    have hmul := Subgroup.card_mul_index N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hNcard, hcard] at hmul
    omega
  have : N.Normal := Subgroup.normal_of_index_eq_two hNidx
  let πN : M →* M ⧸ N := QuotientGroup.mk' N
  have hQNcard : Nat.card (M ⧸ N) = 2 := hNidx
  have hQN_comm : ∀ x y : M ⧸ N, x * y = y * x := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (M ⧸ N) := isCyclic_of_prime_card hQNcard
    exact @mul_comm _ (@IsCyclic.commGroup _ _ this).toCommMagma
  have hcom_le : commutator M ≤ N := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨u, v, rfl⟩
    rw [← QuotientGroup.ker_mk' N]
    change πN ⁅u, v⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hQN_comm (πN u) (πN v)
  let f : (M ⧸ commutator M) →* M ⧸ N := QuotientGroup.lift (commutator M) πN (fun x hx => by
    dsimp [πN]
    rw [QuotientGroup.ker_mk']
    exact hcom_le hx)
  have hf_surj : Function.Surjective f := fun q => by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨QuotientGroup.mk' (commutator M) m, rfl⟩
  have hidx_eq : Nat.card ((M ⧸ commutator M) ⧸ f.ker) = Nat.card (M ⧸ N) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
  have hdvd : Nat.card (M ⧸ N) ∣ Nat.card (M ⧸ commutator M) := by
    have hmul : Nat.card ↥f.ker * f.ker.index = Nat.card (M ⧸ commutator M) :=
      Subgroup.card_mul_index f.ker
    rw [Subgroup.index] at hmul
    rw [hidx_eq] at hmul
    exact ⟨Nat.card ↥f.ker, by rw [← hmul, mul_comm]⟩
  rwa [hQNcard] at hdvd

private lemma perm5_order3_support_card
    (g : Equiv.Perm (Fin 5)) (h3 : g ^ 3 = 1) (hne : g ≠ 1) : g.support.card = 3 := by
  have hall : ∀ c ∈ g.cycleType, c = 3 := by
    intro c hc
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hcdvd : c ∣ orderOf g := Equiv.Perm.dvd_of_mem_cycleType hc
    have hord_dvd : orderOf g ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr h3
    have hc3 : c ∣ 3 := hcdvd.trans hord_dvd
    have hle3 : c ≤ 3 := Nat.le_of_dvd (by norm_num) hc3
    have h13 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hc3
    omega
  have hsum_eq : g.cycleType.sum = 3 * g.cycleType.card := by
    calc g.cycleType.sum = (Multiset.replicate g.cycleType.card 3).sum := by
          congr 1
          exact Multiset.eq_replicate_card.mpr hall
      _ = 3 * g.cycleType.card := by simp [mul_comm]
  have hsum_le : g.cycleType.sum ≤ 5 := by
    have := Equiv.Perm.sum_cycleType_le g
    simpa [Fintype.card_fin] using this
  have hpos : 0 < g.cycleType.card := Equiv.Perm.card_cycleType_pos.mpr hne
  have hcard1 : g.cycleType.card = 1 := by omega
  rw [← Equiv.Perm.sum_cycleType, hsum_eq, hcard1, mul_one]

/-- Every nontrivial subgroup `P ≤ Equiv.Perm (Fin 5)` inside `A_5` (`sign = 1`) with `5 ∣ |P|`
and `commutator ↥P = ⊤` has cardinality `60`. -/
lemma a5_perfect_five_dvd_card_sixty
    (P : Subgroup (Equiv.Perm (Fin 5))) [Fintype ↥P]
    (hsign : ∀ σ ∈ P, Equiv.Perm.sign σ = 1)
    (h5 : 5 ∣ Fintype.card ↥P)
    (hperf : commutator ↥P = ⊤) :
    Fintype.card ↥P = 60 := by
  classical
  have hPA5 : P ≤ alternatingGroup (Fin 5) := fun σ hσ =>
    Equiv.Perm.mem_alternatingGroup.mpr (hsign σ hσ)
  have hA5card : Nat.card ↥(alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hdvd60 : Fintype.card ↥P ∣ 60 := by
    rw [← Nat.card_eq_fintype_card, ← hA5card]
    exact Subgroup.card_dvd_of_le hPA5
  have cyclic_not_perf : ∀ {R : Type} [Group R] [Fintype R],
      IsCyclic R → 2 ≤ Fintype.card R → commutator R ≠ ⊤ := by
    intro R _ _ hcyc hR2 hRperf
    let hcg : CommGroup R := IsCyclic.commGroup
    have htriv : commutator R = ⊥ := by
      rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
      rintro x ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hcg.mul_comm a b
    rw [htriv] at hRperf
    have hsub : Subsingleton R := ⟨fun a b => by
      have ha : a = 1 := Subgroup.mem_bot.mp (hRperf ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hRperf ▸ Subgroup.mem_top b)
      rw [ha, hb]⟩
    have hle1 : Fintype.card R ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have idx2_not_perf : ∀ {R : Type} [Group R] [Fintype R] (N : Subgroup R),
      N.index = 2 → commutator R ≠ ⊤ := by
    intro R _ _ N h2 hRperf
    have : N.Normal := Subgroup.normal_of_index_eq_two h2
    have hcomm : ∀ x y : R ⧸ N, x * y = y * x := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcard_eq : Nat.card (R ⧸ N) = 2 := by rw [← Subgroup.index]; exact h2
      have hcyc : IsCyclic (R ⧸ N) := isCyclic_of_prime_card (α := R ⧸ N) (p := 2) hcard_eq
      exact @mul_comm _ (@IsCyclic.commGroup _ _ hcyc).toCommMagma
    have hle : commutator R ≤ N := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro x ⟨a, b, rfl⟩
      rw [← QuotientGroup.ker_mk' N]
      change QuotientGroup.mk' N ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm _ _
    rw [hRperf, top_le_iff] at hle
    have : N.index = 1 := by rw [hle, Subgroup.index_top]
    omega
  have idx3_not_perf : ∀ {R : Type} [Group R] [Fintype R] (N : Subgroup R) [N.Normal],
      N.index = 3 → commutator R ≠ ⊤ := by
    intro R _ _ N _ h3 hRperf
    have hcomm : ∀ x y : R ⧸ N, x * y = y * x := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hcard_eq : Nat.card (R ⧸ N) = 3 := by rw [← Subgroup.index]; exact h3
      have hcyc : IsCyclic (R ⧸ N) := isCyclic_of_prime_card (α := R ⧸ N) (p := 3) hcard_eq
      exact @mul_comm _ (@IsCyclic.commGroup _ _ hcyc).toCommMagma
    have hle : commutator R ≤ N := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro x ⟨a, b, rfl⟩
      rw [← QuotientGroup.ker_mk' N]
      change QuotientGroup.mk' N ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm _ _
    rw [hRperf, top_le_iff] at hle
    have : N.index = 1 := by rw [hle, Subgroup.index_top]
    omega
  have card10_not_perf : Fintype.card ↥P = 10 → False := by
    intro h10
    have h5' : 5 ∣ Fintype.card ↥P := by rw [h10]; norm_num
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 5 h5'
    let H := Subgroup.zpowers x
    have hHcard : Nat.card ↥H = 5 := by rw [Nat.card_zpowers, hx_ord]
    have hidx : H.index = 2 := by
      have hmul := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card (α := ↥P), h10, hHcard] at hmul; omega
    exact idx2_not_perf H hidx hperf
  have card15_not_perf : Fintype.card ↥P = 15 → False := by
    intro h15
    have h5' : 5 ∣ Fintype.card ↥P := by rw [h15]; norm_num
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 5 h5'
    let H := Subgroup.zpowers x
    have hHcard : Nat.card ↥H = 5 := by rw [Nat.card_zpowers, hx_ord]
    have hidx : H.index = 3 := by
      have hmul := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card (α := ↥P), h15, hHcard] at hmul; omega
    have hnorm : H.Normal := by
      refine ⟨fun n hn g => ?_⟩
      by_contra hnot
      let H' : Subgroup ↥P := H.map (MulAut.conj g).toMonoidHom
      have hH'bij : ↥H ≃ ↥H' := Equiv.ofBijective
        (fun y : ↥H => (⟨MulAut.conj g y.1, Subgroup.mem_map_of_mem _ y.2⟩ : ↥H'))
        ⟨fun a b hab => Subtype.ext ((MulAut.conj g).injective (by simpa using congrArg Subtype.val hab)),
         fun ⟨y, hy⟩ => by
           rcases Subgroup.mem_map.mp hy with ⟨z, hz, rfl⟩
           exact ⟨⟨z, hz⟩, rfl⟩⟩
      have hH'card : Nat.card ↥H' = 5 := by rw [← Nat.card_congr hH'bij, hHcard]
      have hinf_bot : H ⊓ H' = ⊥ := by
        have hdvd1 : Nat.card ↥(H ⊓ H') ∣ Nat.card ↥H := Subgroup.card_dvd_of_le inf_le_left
        rw [hHcard] at hdvd1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd1 with h1 | h5''
        · exact Subgroup.eq_bot_of_card_le _ (by rw [h1])
        · have heq : H ⊓ H' = H' := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          have heq2 : H ⊓ H' = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
          have hHH' : H' = H := heq.symm.trans heq2
          have : g * n * g⁻¹ ∈ H' := Subgroup.mem_map_of_mem _ hn
          rw [hHH'] at this
          exact absurd this hnot
      have hinj : Function.Injective (fun p : ↥H × ↥H' => p.1.1 * p.2.1) := by
        rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
        dsimp only at heq
        have hcommon : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
          calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
            _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
            _ = b₂ * b₁⁻¹ := by group
        have hin1 : a₂⁻¹ * a₁ ∈ H := H.mul_mem (H.inv_mem ha₂) ha₁
        have hin2 : a₂⁻¹ * a₁ ∈ H' := hcommon ▸ H'.mul_mem hb₂ (H'.inv_mem hb₁)
        have h1 : a₂⁻¹ * a₁ = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hin1, hin2⟩)
        have haeq : a₁ = a₂ := (eq_of_inv_mul_eq_one h1).symm
        have hbeq : b₁ = b₂ := by subst haeq; exact mul_left_cancel heq
        ext <;> simp [haeq, hbeq]
      have hle15 : Fintype.card (↥H × ↥H') ≤ Fintype.card ↥P := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hHcard, hH'card, h15] at hle15
      omega
    exact idx3_not_perf H hidx hperf
  have card20_not_perf : Fintype.card ↥P = 20 → False := by
    intro h20
    have h5' : 5 ∣ Fintype.card ↥P := by rw [h20]; norm_num
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 5 h5'
    let H := Subgroup.zpowers x
    have hHcard : Nat.card ↥H = 5 := by rw [Nat.card_zpowers, hx_ord]
    have hidx : H.index = 4 := by
      have hmul := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card (α := ↥P), h20, hHcard] at hmul; omega
    have hnorm : H.Normal := by
      refine ⟨fun n hn g => ?_⟩
      by_contra hnot
      let H' : Subgroup ↥P := H.map (MulAut.conj g).toMonoidHom
      have hH'bij : ↥H ≃ ↥H' := Equiv.ofBijective
        (fun y : ↥H => (⟨MulAut.conj g y.1, Subgroup.mem_map_of_mem _ y.2⟩ : ↥H'))
        ⟨fun a b hab => Subtype.ext ((MulAut.conj g).injective (by simpa using congrArg Subtype.val hab)),
         fun ⟨y, hy⟩ => by
           rcases Subgroup.mem_map.mp hy with ⟨z, hz, rfl⟩
           exact ⟨⟨z, hz⟩, rfl⟩⟩
      have hH'card : Nat.card ↥H' = 5 := by rw [← Nat.card_congr hH'bij, hHcard]
      have hinf_bot : H ⊓ H' = ⊥ := by
        have hdvd1 : Nat.card ↥(H ⊓ H') ∣ Nat.card ↥H := Subgroup.card_dvd_of_le inf_le_left
        rw [hHcard] at hdvd1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd1 with h1 | h5''
        · exact Subgroup.eq_bot_of_card_le _ (by rw [h1])
        · have heq : H ⊓ H' = H' := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          have heq2 : H ⊓ H' = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
          have hHH' : H' = H := heq.symm.trans heq2
          have : g * n * g⁻¹ ∈ H' := Subgroup.mem_map_of_mem _ hn
          rw [hHH'] at this
          exact absurd this hnot
      have hinj : Function.Injective (fun p : ↥H × ↥H' => p.1.1 * p.2.1) := by
        rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
        dsimp only at heq
        have hcommon : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
          calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
            _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
            _ = b₂ * b₁⁻¹ := by group
        have hin1 : a₂⁻¹ * a₁ ∈ H := H.mul_mem (H.inv_mem ha₂) ha₁
        have hin2 : a₂⁻¹ * a₁ ∈ H' := hcommon ▸ H'.mul_mem hb₂ (H'.inv_mem hb₁)
        have h1 : a₂⁻¹ * a₁ = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hin1, hin2⟩)
        have haeq : a₁ = a₂ := (eq_of_inv_mul_eq_one h1).symm
        have hbeq : b₁ = b₂ := by subst haeq; exact mul_left_cancel heq
        ext <;> simp [haeq, hbeq]
      have hle20 : Fintype.card (↥H × ↥H') ≤ Fintype.card ↥P := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hHcard, hH'card, h20] at hle20
      omega
    -- P ⧸ H has order 4, hence is abelian (`∀ x y : Q, x * y = y * x`)
    have hcomm4 : ∀ x y : ↥P ⧸ H, x * y = y * x := by
      have hQ4 : Fintype.card (↥P ⧸ H) = 4 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index]; exact hidx
      intro x y
      by_cases hcyc : IsCyclic (↥P ⧸ H)
      · exact (@IsCyclic.commGroup _ _ hcyc).mul_comm x y
      · have hord_le2 : ∀ z : ↥P ⧸ H, z ^ 2 = 1 := by
          intro z
          have hdvd4 : orderOf z ∣ 4 := by
            rw [← hQ4]; exact orderOf_dvd_card
          have hne4 : orderOf z ≠ 4 := fun h4 => hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
            ⟨z, by rw [Nat.card_eq_fintype_card, hQ4, h4]⟩)
          have hle4 := Nat.le_of_dvd (by norm_num) hdvd4
          have hpos : 0 < orderOf z := orderOf_pos z
          have hne3 : orderOf z ≠ 3 := fun h3 => by
            rw [h3] at hdvd4
            revert hdvd4
            decide
          have h12 : orderOf z = 1 ∨ orderOf z = 2 := by omega
          rcases h12 with h1 | h2
          · simp [orderOf_eq_one_iff.mp h1]
          · rw [← h2, pow_orderOf_eq_one]
        have hinv : ∀ z : ↥P ⧸ H, z⁻¹ = z := fun z =>
          inv_eq_of_mul_eq_one_right (by simpa [sq] using hord_le2 z)
        calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hinv y, hinv x]
    have hle : commutator ↥P ≤ H := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro z ⟨a, b, rfl⟩
      rw [← QuotientGroup.ker_mk' H]
      change QuotientGroup.mk' H ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm4 _ _
    rw [hperf, top_le_iff] at hle
    have : H.index = 1 := by rw [hle, Subgroup.index_top]
    omega
  have card30_not_perf : Fintype.card ↥P = 30 → False := by
    intro h30
    let Q := P.subgroupOf (alternatingGroup (Fin 5))
    have hQcard : Nat.card ↥Q = 30 := by
      rw [Nat.card_congr (Equiv.ofBijective (fun q : ↥Q => (⟨q.1.1, q.2⟩ : ↥P))
        ⟨fun a b hab => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
         fun ⟨x, hx⟩ => ⟨⟨⟨x, hPA5 hx⟩, hx⟩, rfl⟩⟩), Nat.card_eq_fintype_card, h30]
    have hQidx : Q.index = 2 := by
      have hmul := Subgroup.card_mul_index Q
      rw [hA5card, hQcard] at hmul; omega
    have hQnorm : Q.Normal := Subgroup.normal_of_index_eq_two hQidx
    have h3 : 3 ∣ Fintype.card ↥P := by rw [h30]; norm_num
    obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card 3 h3
    have hσ1 : σ ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hσ_ord; norm_num at hσ_ord
    have hσ_cube : σ.1 ^ 3 = 1 := by
      have : σ ^ 3 = 1 := by rw [← hσ_ord, pow_orderOf_eq_one]
      simpa using congrArg Subtype.val this
    have hσ_supp : σ.1.support.card = 3 := perm5_order3_support_card σ.1 hσ_cube (fun h1 => hσ1 (Subtype.ext h1))
    have hσ_3cyc : σ.1.IsThreeCycle := card_support_eq_three_iff.mp hσ_supp
    let σA : alternatingGroup (Fin 5) := ⟨σ.1, hPA5 σ.2⟩
    have hσA_3cyc : (σA : Equiv.Perm (Fin 5)).IsThreeCycle := hσ_3cyc
    have hσA_Q : σA ∈ Q := σ.2
    have hall_3cyc : ∀ τ : alternatingGroup (Fin 5), τ.1.IsThreeCycle → τ ∈ Q := by
      intro τ hτ
      obtain ⟨g, hg⟩ := alternatingGroup.isThreeCycle_isConj
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin] : 5 ≤ Nat.card (Fin 5)) hσA_3cyc hτ
      have hτ_eq : τ = g.1 * σA * (g.1)⁻¹ := eq_mul_inv_of_mul_eq hg.eq.symm
      rw [hτ_eq]
      exact hQnorm.conj_mem σA hσA_Q g.1
    have hQtop : Q = ⊤ := by
      rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
      rintro τ hτ
      exact hall_3cyc τ hτ
    have hQidx1 : Q.index = 1 := by rw [hQtop, Subgroup.index_top]
    omega
  rcases h5 with ⟨t, ht⟩
  have ht_pos : 0 < t := by
    have : 0 < Fintype.card ↥P := Fintype.card_pos
    omega
  have ht12 : t ∣ 12 := by
    have : 5 * t ∣ 5 * 12 := by simpa [ht] using hdvd60
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp this
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 12 := by
    have hle12 : t ≤ 12 := Nat.le_of_dvd (by norm_num) ht12
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
        t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd ht12 (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd ht12 (by decide)
    · exact absurd ht12 (by decide)
    · exact absurd ht12 (by decide)
    · exact absurd ht12 (by decide)
    · exact absurd ht12 (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hcard5 : Nat.card ↥P = 5 := by rw [Nat.card_eq_fintype_card]; exact ht
    have hcyc := isCyclic_of_prime_card (α := ↥P) (p := 5) hcard5
    exact absurd hperf (cyclic_not_perf hcyc (by rw [ht]; norm_num))
  · exfalso; exact card10_not_perf (by simpa using ht)
  · exfalso; exact card15_not_perf (by simpa using ht)
  · exfalso; exact card20_not_perf (by simpa using ht)
  · exfalso; exact card30_not_perf (by simpa using ht)
  · omega

private lemma coset_three_prod_eq {K : Type*} [Group K] (a₀ : K) (u v w : ↥(commutator K)) :
    (a₀ * u.1) * (a₀ * v.1) * (a₀ * w.1) =
      a₀ ^ 3 * (conjAutComm a₀ (conjAutComm a₀ u) * conjAutComm a₀ v * w).1 := by
  simp only [conjAutComm, MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mul, pow_succ]
  group

private def cosetThreeSet {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) (x y z : ↥(commutator K)) : Finset ↥(commutator K) :=
  let α := conjAutComm a₀
  {α (α x) * α y * z, α (α x) * α z * y,
   α (α y) * α x * z, α (α y) * α z * x,
   α (α z) * α x * y, α (α z) * α y * x}

private lemma cosetThreeSet_card_le_distinctProdSet {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) (x y z : ↥(commutator K)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (cosetThreeSet a₀ x y z).card ≤
      (distinctProdSet 3 (({x, y, z} : Finset ↥(commutator K)).image (fun u => a₀ * u.1))).card := by
  classical
  let C : Finset ↥(commutator K) := {x, y, z}
  let C_A : Finset K := C.image (fun u => a₀ * u.1)
  have mem3 : ∀ u v w : ↥(commutator K), u ∈ C → v ∈ C → w ∈ C →
      u ≠ v → u ≠ w → v ≠ w →
      a₀ ^ 3 * (conjAutComm a₀ (conjAutComm a₀ u) * conjAutComm a₀ v * w).1 ∈
        distinctProdSet 3 C_A := by
    intro u v w hu hv hw huv huw hvw
    rw [← coset_three_prod_eq a₀ u v w]
    refine mem_distinctProdSet.mpr ⟨[a₀ * u.1, a₀ * v.1, a₀ * w.1], ?_, ?_, by simp, by simp [mul_assoc]⟩
    · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => huv (Subtype.ext (mul_left_cancel h)),
          fun h => huw (Subtype.ext (mul_left_cancel h))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => hvw (Subtype.ext (mul_left_cancel h))
      · simp
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ hu
      · exact Finset.mem_image_of_mem _ hv
      · exact Finset.mem_image_of_mem _ hw
  have hsub : (cosetThreeSet a₀ x y z).image (fun m : ↥(commutator K) => a₀ ^ 3 * m.1) ⊆
      distinctProdSet 3 C_A := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
    simp only [cosetThreeSet, Finset.mem_insert, Finset.mem_singleton] at hm
    have hx : x ∈ C := by simp [C]
    have hy : y ∈ C := by simp [C]
    have hz : z ∈ C := by simp [C]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem3 x y z hx hy hz hxy hxz hyz
    · exact mem3 x z y hx hz hy hxz hxy hyz.symm
    · exact mem3 y x z hy hx hz hxy.symm hyz hxz
    · exact mem3 y z x hy hz hx hyz hxy.symm hxz.symm
    · exact mem3 z x y hz hx hy hxz.symm hyz.symm hxy
    · exact mem3 z y x hz hy hx hyz.symm hxz.symm hxy.symm
  calc (cosetThreeSet a₀ x y z).card
      = ((cosetThreeSet a₀ x y z).image (fun m : ↥(commutator K) => a₀ ^ 3 * m.1)).card :=
        (Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (mul_left_cancel hab))).symm
    _ ≤ (distinctProdSet 3 C_A).card := Finset.card_le_card hsub

/-- Pigeonhole contradiction from `|Π₃(a₀{x, y, z})| ≥ 4` (`m ≥ 7`): partitioning
`a₀M = {a₀x, a₀y, a₀z} ⊔ B` (`|B| = m - 3 ≥ 4`) gives `|Π_{m-4}(B)| ≥ m - 3`, so
`Π_{m-4}(B)` and `z_tgt * Π₃(a₀{x,y,z})⁻¹` must intersect inside `a₀^{m-4}M` for any
missed target `z_tgt ∈ a₀^{m-1}M`. -/
private lemma coset_pigeonhole_of_three {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥(commutator K) → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1)
    (x y z : ↥(commutator K)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h4 : 4 ≤ (cosetThreeSet a₀ x y z).card) : False := by
  classical
  let M : Subgroup K := commutator K
  let m : ℕ := Fintype.card ↥M
  let C : Finset ↥M := {x, y, z}
  have hC_card : C.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  let C_A : Finset K := C.image (fun u => a₀ * u.1)
  have hY_ge : 4 ≤ (distinctProdSet 3 C_A).card :=
    h4.trans (cosetThreeSet_card_le_distinctProdSet a₀ x y z hxy hxz hyz)
  let B_sub : Finset ↥M := Finset.univ \ C
  have hB_sub_card : B_sub.card = m - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC_card]
  let B : Finset K := B_sub.image (fun u => a₀ * u.1)
  have hinj : Function.Injective (fun u : ↥M => a₀ * u.1) := fun a b hab => Subtype.ext (mul_left_cancel hab)
  have hB_card : B.card = m - 3 := by rw [Finset.card_image_of_injective _ hinj, hB_sub_card]
  have hB_not_d3 : ¬ IsD3Triple B := fun ⟨a, h, hne, hh3, _, hBeq⟩ => by
    have hh2_ne1 : h ^ 2 ≠ 1 := fun hh2 => hne (by
      have h1 : h = h * h ^ 2 := by rw [hh2, mul_one]
      have h2 : h * h ^ 2 = h ^ 3 := by rw [← pow_succ']
      rw [h2, hh3] at h1; exact h1)
    have hh_ne_h2 : h ≠ h ^ 2 := fun h12 => hne (by
      have h1 : h ^ 2 = h * h := sq h
      rw [← h12] at h1
      exact (mul_left_cancel (a := h) (by simpa using h1.symm)))
    have ha1 : a ≠ a * h := fun heq => hne (mul_left_cancel (a := a) (by simpa using heq.symm))
    have ha2 : a ≠ a * h ^ 2 := fun heq => hh2_ne1 (mul_left_cancel (a := a) (by simpa using heq.symm))
    have h12 : a * h ≠ a * h ^ 2 := fun heq => hh_ne_h2 (mul_left_cancel heq)
    have hcard3 : ({a, a * h, a * h ^ 2} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1, ha2]), Finset.card_pair h12]
    rw [hBeq, hcard3] at hB_card
    change 3 = Fintype.card ↥(commutator K) - 3 at hB_card
    omega
  have hX_B_ge : m - 3 ≤ (distinctProdSet (m - 4) B).card := by
    have hB_lt : B.card < Fintype.card ↥(commutator K) := by
      have : B.card = Fintype.card ↥(commutator K) - 3 := hB_card
      omega
    have hB_pos : 1 ≤ B.card := by
      have : B.card = Fintype.card ↥(commutator K) - 3 := hB_card
      omega
    have h1 := hIH B hB_pos hB_lt hB_not_d3
    have hm4_eq : B.card - 1 = m - 4 := by
      have : B.card = Fintype.card ↥(commutator K) - 3 := hB_card
      dsimp only [m]; omega
    have h1' : B.card ≤ (distinctProdSet (m - 4) B).card := by rwa [hm4_eq] at h1
    exact hB_card ▸ h1'
  let A_coset : Finset K := (Finset.univ : Finset ↥M).image (fun u => a₀ * u.1)
  have hcoset_sub : ∀ r : ℕ, ∀ S_sub : Finset K, S_sub ⊆ A_coset →
      distinctProdSet r S_sub ⊆ (Finset.univ : Finset ↥M).image (fun u => a₀ ^ r * u.1) := by
    intro r S_sub hSA z hz
    have hzM := distinctProdSet_coset_mem M a₀ S_sub (fun w hw => by
      rcases Finset.mem_image.mp (hSA hw) with ⟨u, _, rfl⟩
      simp) r hz
    exact Finset.mem_image.mpr ⟨⟨(a₀ ^ r)⁻¹ * z, hzM⟩, Finset.mem_univ _, by group⟩
  let T_coset : Finset K := (Finset.univ : Finset ↥M).image (fun u => a₀ ^ (m - 1) * u.1)
  have hT_card : T_coset.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (mul_left_cancel hab)), Finset.card_univ]
  have hA_coset_sub : distinctProdSet (m - 1) A_coset ⊆ T_coset := hcoset_sub (m - 1) A_coset Finset.Subset.rfl
  have hex_miss : ∃ z₀ ∈ T_coset, z₀ ∉ distinctProdSet (m - 1) A_coset := by
    by_contra hno
    push Not at hno
    have hle := Finset.card_le_card (show T_coset ⊆ distinctProdSet (m - 1) A_coset from hno)
    rw [hT_card] at hle
    have hle' : Fintype.card ↥(commutator K) ≤
        (distinctProdSet (Fintype.card ↥(commutator K) - 1) A_coset).card := hle
    have hX_le' : (distinctProdSet (Fintype.card ↥(commutator K) - 1) A_coset).card ≤
        Fintype.card ↥(commutator K) - 1 := hX_le
    omega
  rcases hex_miss with ⟨z_tgt, hz_tgt_in, hz_tgt_not⟩
  rcases Finset.mem_image.mp hz_tgt_in with ⟨m_tgt, _, rfl⟩
  let X_B := distinctProdSet (m - 4) B
  let Y_C := distinctProdSet 3 C_A
  let Y_shift := Y_C.image (fun w => (a₀ ^ (m - 1) * m_tgt.1) * w⁻¹)
  have hY_shift_card : Y_shift.card = Y_C.card :=
    Finset.card_image_of_injective _ (fun a b hab => inv_injective (mul_left_cancel hab))
  let S_coset : Finset K := (Finset.univ : Finset ↥M).image (fun u => a₀ ^ (m - 4) * u.1)
  have hS_card : S_coset.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (mul_left_cancel hab)), Finset.card_univ]
  have hX_sub_S : X_B ⊆ S_coset := hcoset_sub (m - 4) B (fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hY_sub_S : Y_shift ⊆ S_coset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    have hwM : (a₀ ^ 3)⁻¹ * w ∈ M := distinctProdSet_coset_mem M a₀ C_A (fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      simp) 3 hw
    have hpow_eq : a₀ ^ (m - 1) = a₀ ^ (m - 4) * a₀ ^ 3 := by
      dsimp only [m]
      rw [← pow_add, show Fintype.card ↥(commutator K) - 4 + 3 = Fintype.card ↥(commutator K) - 1 by omega]
    have hvM : (a₀ ^ (m - 4))⁻¹ * (a₀ ^ (m - 1) * m_tgt.1 * w⁻¹) ∈ M := by
      have hid : (a₀ ^ (m - 4))⁻¹ * (a₀ ^ (m - 1) * m_tgt.1 * w⁻¹) =
          a₀ ^ 3 * (m_tgt.1 * ((a₀ ^ 3)⁻¹ * w)⁻¹) * (a₀ ^ 3)⁻¹ := by
        rw [hpow_eq]; group
      rw [hid]
      exact (@Subgroup.Normal.conj_mem K _ M inferInstance) _ (M.mul_mem m_tgt.2 (M.inv_mem hwM)) (a₀ ^ 3)
    exact Finset.mem_image.mpr ⟨⟨_, hvM⟩, Finset.mem_univ _, by group⟩
  have hinter : (X_B ∩ Y_shift).Nonempty := by
    have hsum := Finset.card_inter_add_card_union X_B Y_shift
    have hunion : (X_B ∪ Y_shift).card ≤ Fintype.card ↥(commutator K) :=
      (Finset.card_le_card (Finset.union_subset hX_sub_S hY_sub_S)).trans hS_card.le
    have hc1 : Fintype.card ↥(commutator K) - 3 ≤ X_B.card := hX_B_ge
    have hc2 : 4 ≤ Y_shift.card := hY_shift_card ▸ hY_ge
    exact Finset.card_pos.mp (by omega)
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  rcases Finset.mem_image.mp hp.2 with ⟨w, hw, hw_eq⟩
  have hmul_tgt : p * w = a₀ ^ (m - 1) * m_tgt.1 := by
    calc p * w = (a₀ ^ (m - 1) * m_tgt.1 * w⁻¹) * w := by rw [← hw_eq]
      _ = a₀ ^ (m - 1) * m_tgt.1 := by group
  have hdisj : Disjoint B C_A := by
    rw [Finset.disjoint_left]
    intro g hgB hgC
    rcases Finset.mem_image.mp hgB with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hgC with ⟨v, hv, heq⟩
    have huv : u = v := Subtype.ext (mul_left_cancel heq).symm
    exact (Finset.mem_sdiff.mp hu).2 (huv ▸ hv)
  have hprod_mem : p * w ∈ distinctProdSet (m - 1) A_coset := by
    have h1 := distinctProdSet_add_mul hdisj hp.1 hw
    dsimp only [m] at h1 ⊢
    rw [show Fintype.card ↥(commutator K) - 4 + 3 = Fintype.card ↥(commutator K) - 1 by omega] at h1
    refine distinctProdSet_mono (Finset.union_subset ?_ ?_) h1
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact hz_tgt_not (hmul_tgt ▸ hprod_mem)

/-- Residual `q ≥ 5` case where `M` is abelian of odd order `m ≥ 7` and `a₀` acts by
inversion: `(a₀x₁)⋯(a₀x_{m-1}) = a₀^{m-1} * x₁⁻¹ x₂ ⋯ x_{m-1}` reduces distinct `(m-1)`-products
in `a₀M` to `(m-1)/2`-subset sums/products, hitting size `≥ m` via `card_subsetProd_ge_of_odd_comm`. -/
private lemma odd_comm_full_coset_inv_impossible_of_commGroup {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) {M' : Type*} [CommGroup M'] [Fintype M'] [DecidableEq M']
    (ι : M' → K) (hι_inj : Function.Injective ι)
    (hι_mul : ∀ x y : M', ι (x * y) = ι x * ι y)
    (hι_inv : ∀ x : M', ι x⁻¹ = (ι x)⁻¹)
    (hι_one : ι 1 = 1)
    (hodd : Odd (Fintype.card M'))
    (hm7 : 7 ≤ Fintype.card M')
    (hα_inv : ∀ x : M', a₀⁻¹ * ι x * a₀ = (ι x)⁻¹) :
    Fintype.card M' ≤ (distinctProdSet (Fintype.card M' - 1)
      ((Finset.univ : Finset M').image (fun m => a₀ * ι m))).card := by
  classical
  let m := Fintype.card M'
  let p := (m - 1) / 2
  have hm_eq : m = 2 * p + 1 := by
    rcases hodd with ⟨k, hk⟩
    dsimp [m, p] at hk ⊢
    omega
  have hp3 : 3 ≤ p := by omega
  let A_coset : Finset K := (Finset.univ : Finset M').image (fun u => a₀ * ι u)
  have hsq_eq_one : ∀ x : M', x ^ 2 = 1 → x = 1 := fun x hx => by
    have hd1 : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx
    have hd2 : Odd (orderOf x) := hodd.of_dvd_nat orderOf_dvd_card
    have hle2 := Nat.le_of_dvd (by norm_num) hd1
    have h0 : orderOf x ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd1; omega
    have h2 : orderOf x ≠ 2 := fun h => by rw [h] at hd2; exact absurd hd2 (by decide)
    have ho1 : orderOf x = 1 := by omega
    exact orderOf_eq_one_iff.mp ho1
  have hsq_inj : Function.Injective (fun x : M' => x ^ 2) := fun a b hab => by
    dsimp only at hab
    have h1 : (a * b⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, hab, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hsq_eq_one _ h1)
  have h_a_swap : ∀ x : M', a₀ * ι x = (ι x)⁻¹ * a₀ := fun x => by
    have h1 : a₀⁻¹ * ι x⁻¹ * a₀ = ι x := by rw [hα_inv x⁻¹, hι_inv, inv_inv]
    calc a₀ * ι x = a₀ * (a₀⁻¹ * ι x⁻¹ * a₀) := by rw [h1]
      _ = ι x⁻¹ * a₀ := by group
      _ = (ι x)⁻¹ * a₀ := by rw [hι_inv]
  have h_a2_comm : ∀ x : M', a₀ ^ 2 * ι x = ι x * a₀ ^ 2 := fun x => by
    have h1 : a₀ * (ι x)⁻¹ = ι x * a₀ := by
      have h := h_a_swap x⁻¹
      rwa [hι_inv, inv_inv] at h
    calc a₀ ^ 2 * ι x = a₀ * (a₀ * ι x) := by rw [sq, mul_assoc]
      _ = a₀ * ((ι x)⁻¹ * a₀) := by rw [h_a_swap x]
      _ = (a₀ * (ι x)⁻¹) * a₀ := by group
      _ = (ι x * a₀) * a₀ := by rw [h1]
      _ = ι x * a₀ ^ 2 := by rw [sq, mul_assoc]
  have h_pair_prod : ∀ u v : M', (a₀ * ι u) * (a₀ * ι v) = a₀ ^ 2 * ι (u⁻¹ * v) := fun u v => by
    have h1 : ι u * a₀ = a₀ * (ι u)⁻¹ := (by
      have h := h_a_swap u⁻¹
      rwa [hι_inv, inv_inv] at h : a₀ * (ι u)⁻¹ = ι u * a₀).symm
    calc (a₀ * ι u) * (a₀ * ι v) = a₀ * (ι u * a₀) * ι v := by group
      _ = a₀ * (a₀ * (ι u)⁻¹) * ι v := by rw [h1]
      _ = a₀ ^ 2 * ι (u⁻¹ * v) := by rw [sq, hι_mul, hι_inv]; group
  let interleave : List M' → List M' → List K :=
    List.rec (fun _ => []) (fun u _ ih l₂ => match l₂ with
      | [] => []
      | v :: vs => (a₀ * ι u) :: (a₀ * ι v) :: ih vs)
  have hinter_len : ∀ l₁ l₂ : List M', l₁.length = l₂.length →
      (interleave l₁ l₂).length = 2 * l₁.length := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _; simp [interleave]
    | cons u us ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp at h
      | cons v vs =>
        simp only [interleave, List.length_cons] at h ⊢
        rw [ih vs (by omega)]; omega
  have hinter_prod : ∀ l₁ l₂ : List M', l₁.length = l₂.length →
      (interleave l₁ l₂).prod = a₀ ^ (2 * l₁.length) * ι (l₁.prod⁻¹ * l₂.prod) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h
      cases l₂ with
      | nil => simp [interleave, hι_one]
      | cons _ _ => simp at h
    | cons u us ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp at h
      | cons v vs =>
        simp only [interleave, List.length_cons, List.prod_cons] at h ⊢
        rw [ih vs (by omega), ← mul_assoc (a₀ * ι u) (a₀ * ι v), h_pair_prod u v]
        have hcomm_pow : ∀ n : ℕ, ∀ z : M', ι z * a₀ ^ (2 * n) = a₀ ^ (2 * n) * ι z := by
          intro n z
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Nat.mul_succ, pow_add, ← mul_assoc, ihn, mul_assoc, ← h_a2_comm z, mul_assoc]
        calc a₀ ^ 2 * ι (u⁻¹ * v) * (a₀ ^ (2 * us.length) * ι (us.prod⁻¹ * vs.prod))
            = a₀ ^ 2 * (ι (u⁻¹ * v) * a₀ ^ (2 * us.length)) * ι (us.prod⁻¹ * vs.prod) := by group
          _ = a₀ ^ 2 * (a₀ ^ (2 * us.length) * ι (u⁻¹ * v)) * ι (us.prod⁻¹ * vs.prod) := by
              rw [hcomm_pow us.length (u⁻¹ * v)]
          _ = (a₀ ^ 2 * a₀ ^ (2 * us.length)) * (ι (u⁻¹ * v) * ι (us.prod⁻¹ * vs.prod)) := by group
          _ = a₀ ^ (2 * (us.length + 1)) * ι ((u * us.prod)⁻¹ * (v * vs.prod)) := by
              rw [← pow_add, show 2 + 2 * us.length = 2 * (us.length + 1) by omega, ← hι_mul]
              congr 2
              rw [mul_inv_rev]
              ac_rfl
  have hinter_mem : ∀ l₁ l₂ : List M', ∀ g : K, g ∈ interleave l₁ l₂ →
      (∃ u ∈ l₁, g = a₀ * ι u) ∨ (∃ v ∈ l₂, g = a₀ * ι v) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ g hg; simp [interleave] at hg
    | cons u us ih =>
      intro l₂ g hg
      cases l₂ with
      | nil => simp [interleave] at hg
      | cons v vs =>
        simp only [interleave, List.mem_cons] at hg
        rcases hg with rfl | rfl | hg'
        · left; exact ⟨u, List.mem_cons_self, rfl⟩
        · right; exact ⟨v, List.mem_cons_self, rfl⟩
        · rcases ih vs g hg' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
          · left; exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩
          · right; exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
  have hinter_nodup : ∀ l₁ l₂ : List M', l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, x ∉ l₂) → (interleave l₁ l₂).Nodup := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _ _ _; simp [interleave]
    | cons u us ih =>
      intro l₂ hnd1 hnd2 hdisj
      cases l₂ with
      | nil => simp [interleave]
      | cons v vs =>
        rw [List.nodup_cons] at hnd1 hnd2
        have huv : u ≠ v := fun heq => hdisj u List.mem_cons_self (heq ▸ List.mem_cons_self)
        simp only [interleave, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨fun h => huv (hι_inj (mul_left_cancel h)), fun hin => ?_⟩,
          fun hin => ?_, ih vs hnd1.2 hnd2.2 (fun x hx hxv => hdisj x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hxv))⟩
        · rcases hinter_mem us vs _ hin with ⟨a, ha, heq⟩ | ⟨b, hb, heq⟩
          · exact hnd1.1 (hι_inj (mul_left_cancel heq) ▸ ha)
          · exact hdisj u List.mem_cons_self (List.mem_cons_of_mem _ (hι_inj (mul_left_cancel heq) ▸ hb))
        · rcases hinter_mem us vs _ hin with ⟨a, ha, heq⟩ | ⟨b, hb, heq⟩
          · exact hdisj a (List.mem_cons_of_mem _ ha) (hι_inj (mul_left_cancel heq).symm ▸ List.mem_cons_self)
          · exact hnd2.1 (hι_inj (mul_left_cancel heq) ▸ hb)
  have pair_in_dps : ∀ P Q : Finset M', Disjoint P Q → P.card = p → Q.card = p →
      a₀ ^ (m - 1) * ι ((P.prod id)⁻¹ * Q.prod id) ∈ distinctProdSet (m - 1) A_coset := by
    intro P Q hdisj hPc hQc
    have hlen : P.toList.length = Q.toList.length := by rw [Finset.length_toList, Finset.length_toList, hPc, hQc]
    refine mem_distinctProdSet.mpr ⟨interleave P.toList Q.toList, ?_, ?_, ?_, ?_⟩
    · exact hinter_nodup _ _ (Finset.nodup_toList P) (Finset.nodup_toList Q) (fun x hxP hxQ =>
        Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hxP) (Finset.mem_toList.mp hxQ))
    · intro g hg
      rcases hinter_mem _ _ g hg with ⟨u, _, rfl⟩ | ⟨v, _, rfl⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    · rw [hinter_len _ _ hlen, Finset.length_toList, hPc]; omega
    · rw [hinter_prod _ _ hlen, Finset.length_toList, hPc, show 2 * p = m - 1 by omega]
      have hp1 : P.toList.prod = P.prod id := Finset.prod_toList P
      have hq1 : Q.toList.prod = Q.prod id := Finset.prod_toList Q
      rw [hp1, hq1]
  have hinv_pairs : ∀ (S : Finset M'), (∀ x ∈ S, x ≠ 1 ∧ x⁻¹ ∈ S) →
      ∀ k : ℕ, 2 * k ≤ S.card →
      ∃ Q ⊆ S, Q.card = 2 * k ∧ (∀ y ∈ Q, y⁻¹ ∈ Q) ∧ Q.prod id = 1 := by
    intro S hS k
    induction k with
    | zero => intro _; exact ⟨∅, Finset.empty_subset _, by simp, fun _ h => by simp at h, by simp⟩
    | succ k ihk =>
      intro hk
      rcases ihk (by omega) with ⟨Q, hQS, hQc, hQinv, hQprod⟩
      have hcard_diff : 2 ≤ (S \ Q).card := by rw [Finset.card_sdiff_of_subset hQS, hQc]; omega
      rcases Finset.card_pos.mp (by omega : 0 < (S \ Q).card) with ⟨x, hx⟩
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxS, hxQ⟩
      have hx1 : x ≠ 1 := (hS x hxS).1
      have hx_ne_inv : x⁻¹ ≠ x := fun h => hx1 (hsq_eq_one x (by rw [sq]; nth_rw 2 [← h]; exact mul_inv_cancel x))
      have hxinv_S : x⁻¹ ∈ S := (hS x hxS).2
      have hxinv_Q : x⁻¹ ∉ Q := fun h => hxQ (by simpa using hQinv x⁻¹ h)
      have hx_not_ins : x ∉ insert x⁻¹ Q := by
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact hx_ne_inv h.symm
        · exact hxQ h
      refine ⟨insert x (insert x⁻¹ Q), Finset.insert_subset hxS (Finset.insert_subset hxinv_S hQS), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx_not_ins,
          Finset.card_insert_of_notMem hxinv_Q, hQc]; omega
      · intro y hy
        simp only [Finset.mem_insert] at hy ⊢
        rcases hy with rfl | rfl | hyQ
        · right; left; rfl
        · left; exact inv_inv x
        · right; right; exact hQinv y hyQ
      · rw [Finset.prod_insert hx_not_ins, Finset.prod_insert hxinv_Q]
        change x * (x⁻¹ * Q.prod id) = 1
        rw [hQprod, mul_one, mul_inv_cancel]
  have hone_in : a₀ ^ (m - 1) * ι 1 ∈ distinctProdSet (m - 1) A_coset := by
    let S₁ : Finset M' := Finset.univ.erase 1
    have hS₁ : ∀ x ∈ S₁, x ≠ 1 ∧ x⁻¹ ∈ S₁ := fun x hx => by
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      exact ⟨hx1, Finset.mem_erase.mpr ⟨fun h => hx1 (inv_eq_one.mp h), Finset.mem_univ _⟩⟩
    have hS₁_card : S₁.card = 2 * p := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases hinv_pairs S₁ hS₁ k (by omega) with ⟨P, hPS, hPc, hPinv, hPprod⟩
      have hS₂ : ∀ x ∈ S₁ \ P, x ≠ 1 ∧ x⁻¹ ∈ S₁ \ P := fun x hx => by
        rw [Finset.mem_sdiff] at hx
        exact ⟨(hS₁ x hx.1).1, Finset.mem_sdiff.mpr ⟨(hS₁ x hx.1).2, fun h => hx.2 (by simpa using hPinv x⁻¹ h)⟩⟩
      have hS₂_card : (S₁ \ P).card = 2 * k := by rw [Finset.card_sdiff_of_subset hPS, hS₁_card, hPc]; omega
      rcases hinv_pairs (S₁ \ P) hS₂ k (by omega) with ⟨Q, hQS, hQc, _, hQprod⟩
      have hdisj : Disjoint P Q := Finset.disjoint_left.mpr (fun x hxP hxQ => (Finset.mem_sdiff.mp (hQS hxQ)).2 hxP)
      have hm := pair_in_dps P Q hdisj (by omega) (by omega)
      rw [hPprod, hQprod] at hm
      simpa using hm
    · rcases Finset.card_pos.mp (by omega : 0 < S₁.card) with ⟨x₁, hx₁S⟩
      have hx₁1 : x₁ ≠ 1 := (hS₁ x₁ hx₁S).1
      have hbad_sq : (Finset.univ.filter (fun y : M' => y ^ 2 = x₁⁻¹)).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        rw [Finset.mem_filter] at ha hb
        exact hsq_inj (ha.2.trans hb.2.symm)
      let F : Finset M' := ({1, x₁, x₁⁻¹, (x₁ * x₁)⁻¹} : Finset M') ∪
        Finset.univ.filter (fun y : M' => y ^ 2 = x₁⁻¹)
      have hF_le : F.card ≤ 5 := by
        calc F.card ≤ ({1, x₁, x₁⁻¹, (x₁ * x₁)⁻¹} : Finset M').card +
              (Finset.univ.filter (fun y : M' => y ^ 2 = x₁⁻¹)).card := Finset.card_union_le _ _
          _ ≤ 4 + 1 := Nat.add_le_add (Finset.card_insert_le _ _ |>.trans
              (Nat.add_le_add_right (Finset.card_insert_le _ _ |>.trans
                (Nat.add_le_add_right Finset.card_le_two 1)) 1)) hbad_sq
          _ = 5 := rfl
      have hgood : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
      rcases hgood with ⟨x₂, hx₂⟩
      rw [Finset.mem_sdiff] at hx₂
      have hx₂F : x₂ ∉ F := hx₂.2
      have hx₂1 : x₂ ≠ 1 := fun h => hx₂F (Finset.mem_union_left _ (by simp [h]))
      have hx₂_x₁ : x₂ ≠ x₁ := fun h => hx₂F (Finset.mem_union_left _ (by simp [h]))
      have hx₂_x₁i : x₂ ≠ x₁⁻¹ := fun h => hx₂F (Finset.mem_union_left _ (by simp [h]))
      have hx₂_x₁sq : x₂ ≠ (x₁ * x₁)⁻¹ := fun h => hx₂F (Finset.mem_union_left _ (by simp [h]))
      have hx₂_sq : x₂ ^ 2 ≠ x₁⁻¹ := fun h => hx₂F (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      let x₃ : M' := (x₁ * x₂)⁻¹
      have hne_self_inv : ∀ u : M', u ≠ 1 → u⁻¹ ≠ u := fun u hu h =>
        hu (hsq_eq_one u (by rw [sq]; nth_rw 2 [← h]; exact mul_inv_cancel u))
      have hx₃1 : x₃ ≠ 1 := fun h => hx₂_x₁i (eq_inv_of_mul_eq_one_right (inv_eq_one.mp h))
      have hx₃_x₁ : x₃ ≠ x₁ := fun h => hx₂_x₁sq (by
        have h2 : x₁ * x₂ = x₁⁻¹ := by simpa [x₃] using congrArg Inv.inv h
        calc x₂ = x₁⁻¹ * (x₁ * x₂) := by group
          _ = x₁⁻¹ * x₁⁻¹ := by rw [h2]
          _ = (x₁ * x₁)⁻¹ := by rw [mul_inv_rev])
      have hx₃_x₁i : x₃ ≠ x₁⁻¹ := fun h => hx₂1 (mul_left_cancel (a := x₁) (by
        have h1 : x₁ * x₂ = x₁ := by simpa [x₃] using congrArg Inv.inv h
        simpa using h1))
      have hx₃_x₂ : x₃ ≠ x₂ := fun h => hx₂_sq (by
        have h1 : x₁ * x₂ = x₂⁻¹ := by simpa [x₃] using congrArg Inv.inv h
        calc x₂ ^ 2 = x₂ * x₂ := sq _
          _ = x₁⁻¹ * (x₁ * x₂) * x₂ := by group
          _ = x₁⁻¹ * x₂⁻¹ * x₂ := by rw [h1]
          _ = x₁⁻¹ := by group)
      have hx₃_x₂i : x₃ ≠ x₂⁻¹ := fun h => hx₁1 (mul_right_cancel (b := x₂) (by
        have h1 : x₁ * x₂ = x₂ := by simpa [x₃] using congrArg Inv.inv h
        simpa using h1))
      let P₃ : Finset M' := {x₁, x₂, x₃}
      let Q₃ : Finset M' := {x₁⁻¹, x₂⁻¹, x₃⁻¹}
      have hP₃_card : P₃.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx₂_x₁.symm, hx₃_x₁.symm]),
          Finset.card_pair hx₃_x₂.symm]
      have hQ₃_card : Q₃.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [inv_injective.ne hx₂_x₁.symm, inv_injective.ne hx₃_x₁.symm]),
          Finset.card_pair (inv_injective.ne hx₃_x₂.symm)]
      have hdisj3 : Disjoint P₃ Q₃ := by
        rw [Finset.disjoint_left]
        intro u huP huQ
        simp only [P₃, Q₃, Finset.mem_insert, Finset.mem_singleton] at huP huQ
        rcases huP with hu | hu | hu <;> rcases huQ with hv | hv | hv
        · exact hne_self_inv x₁ hx₁1 (hu.symm.trans hv).symm
        · exact hx₂_x₁i (by simpa using (congrArg Inv.inv (hu.symm.trans hv)).symm)
        · exact hx₃_x₁i (by simpa using (congrArg Inv.inv (hu.symm.trans hv)).symm)
        · exact hx₂_x₁i (hu.symm.trans hv)
        · exact hne_self_inv x₂ hx₂1 (hu.symm.trans hv).symm
        · exact hx₃_x₂i (by simpa using (congrArg Inv.inv (hu.symm.trans hv)).symm)
        · exact hx₃_x₁i (hu.symm.trans hv)
        · exact hx₃_x₂i (hu.symm.trans hv)
        · exact hne_self_inv x₃ hx₃1 (hu.symm.trans hv).symm
      have hP₃_prod : P₃.prod id = 1 := by
        rw [Finset.prod_insert (by simp [hx₂_x₁.symm, hx₃_x₁.symm]), Finset.prod_pair hx₃_x₂.symm]
        change x₁ * (x₂ * x₃) = 1
        dsimp [x₃]; rw [mul_inv_rev]; group
      have hQ₃_prod : Q₃.prod id = 1 := by
        rw [Finset.prod_insert (by simp [inv_injective.ne hx₂_x₁.symm, inv_injective.ne hx₃_x₁.symm]),
          Finset.prod_pair (inv_injective.ne hx₃_x₂.symm)]
        change x₁⁻¹ * (x₂⁻¹ * x₃⁻¹) = 1
        dsimp [x₃]; rw [inv_inv, mul_comm x₁ x₂]; group
      let U6 : Finset M' := P₃ ∪ Q₃
      have hU6_sub : U6 ⊆ S₁ := fun u hu => by
        simp only [U6, P₃, Q₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Finset.mem_erase.mpr ⟨hx₁1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hx₂1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hx₃1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hx₁1 (inv_eq_one.mp h), Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hx₂1 (inv_eq_one.mp h), Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hx₃1 (inv_eq_one.mp h), Finset.mem_univ _⟩
      have hU6_inv : ∀ u ∈ U6, u⁻¹ ∈ U6 := fun u hu => by
        simp only [U6, P₃, Q₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp
      have hU6_card : U6.card = 6 := by rw [Finset.card_union_of_disjoint hdisj3, hP₃_card, hQ₃_card]
      let S_rem := S₁ \ U6
      have hS_rem : ∀ x ∈ S_rem, x ≠ 1 ∧ x⁻¹ ∈ S_rem := fun x hx => by
        rw [Finset.mem_sdiff] at hx
        exact ⟨(hS₁ x hx.1).1, Finset.mem_sdiff.mpr ⟨(hS₁ x hx.1).2, fun h => hx.2 (by simpa using hU6_inv x⁻¹ h)⟩⟩
      have hS_rem_card : S_rem.card = 4 * (k - 1) := by
        rw [Finset.card_sdiff_of_subset hU6_sub, hS₁_card, hU6_card]; omega
      rcases hinv_pairs S_rem hS_rem (k - 1) (by omega) with ⟨P_ev, hPevS, hPevc, hPevinv, hPevprod⟩
      have hS_rem2 : ∀ x ∈ S_rem \ P_ev, x ≠ 1 ∧ x⁻¹ ∈ S_rem \ P_ev := fun x hx => by
        rw [Finset.mem_sdiff] at hx
        exact ⟨(hS_rem x hx.1).1, Finset.mem_sdiff.mpr ⟨(hS_rem x hx.1).2, fun h => hx.2 (by simpa using hPevinv x⁻¹ h)⟩⟩
      have hS_rem2_card : (S_rem \ P_ev).card = 2 * (k - 1) := by
        rw [Finset.card_sdiff_of_subset hPevS, hS_rem_card, hPevc]; omega
      rcases hinv_pairs (S_rem \ P_ev) hS_rem2 (k - 1) (by omega) with ⟨Q_ev, hQevS, hQevc, _, hQevprod⟩
      have hdisj_P3_Pev : Disjoint P₃ P_ev := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (hPevS hx2)).2 (Finset.mem_union_left _ hx1))
      have hdisj_Q3_Qev : Disjoint Q₃ Q_ev := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hQevS hx2)).1).2 (Finset.mem_union_right _ hx1))
      have hdisj_PQ : Disjoint (P₃ ∪ P_ev) (Q₃ ∪ Q_ev) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_union.mp hu1 with huP3 | huPev <;> rcases Finset.mem_union.mp hu2 with huQ3 | huQev
        · exact Finset.disjoint_left.mp hdisj3 huP3 huQ3
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hQevS huQev)).1).2 (Finset.mem_union_left _ huP3)
        · exact (Finset.mem_sdiff.mp (hPevS huPev)).2 (Finset.mem_union_right _ huQ3)
        · exact (Finset.mem_sdiff.mp (hQevS huQev)).2 huPev
      have hm := pair_in_dps (P₃ ∪ P_ev) (Q₃ ∪ Q_ev) hdisj_PQ
        (by rw [Finset.card_union_of_disjoint hdisj_P3_Pev, hP₃_card, hPevc]; omega)
        (by rw [Finset.card_union_of_disjoint hdisj_Q3_Qev, hQ₃_card, hQevc]; omega)
      rw [Finset.prod_union hdisj_P3_Pev, Finset.prod_union hdisj_Q3_Qev,
        hP₃_prod, hPevprod, hQ₃_prod, hQevprod] at hm
      simpa using hm
  let B₁ : Finset M' := Finset.univ.erase 1
  have hB₁_card : B₁.card = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hB₁_inv : B₁.image (·⁻¹) = B₁ := by
    ext x; simp only [B₁, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨y, hy, h⟩ => by rw [← h]; exact fun h1 => hy (inv_eq_one.mp h1),
      fun hx => ⟨x⁻¹, fun h1 => hx (inv_eq_one.mp h1), inv_inv x⟩⟩
  have hB₁_prod : B₁.prod id = 1 := by
    have h1 : (B₁.prod id)⁻¹ = B₁.prod id := by
      calc (B₁.prod id)⁻¹ = ∏ x ∈ B₁, (id x)⁻¹ := (Finset.prod_inv_distrib (s := B₁) (f := id)).symm
        _ = (B₁.image (·⁻¹)).prod id :=
            (Finset.prod_image (s := B₁) (f := id) (g := fun x : M' => x⁻¹)
              (fun a _ b _ h => inv_injective h)).symm
        _ = B₁.prod id := by rw [hB₁_inv]
    exact hsq_eq_one _ (calc (B₁.prod id) ^ 2 = B₁.prod id * B₁.prod id := sq _
      _ = (B₁.prod id)⁻¹ * B₁.prod id := by nth_rw 1 [← h1]
      _ = 1 := inv_mul_cancel _)
  let W : Finset M' := ((B₁.powersetCard p).image (fun Q => Q.prod id)).image (fun u => u ^ 2)
  have hW_card : m - 1 ≤ W.card := by
    rw [Finset.card_image_of_injective _ hsq_inj]
    exact card_subsetProd_ge_of_odd_comm hodd (m - 1) B₁ p hB₁_card (by omega) (by omega)
  have hW_inv : W.image (·⁻¹) = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨Q, hQ, rfl⟩
      rcases Finset.mem_powersetCard.mp hQ with ⟨hQB, hQc⟩
      refine Finset.mem_image.mpr ⟨(Q.image (·⁻¹)).prod id, Finset.mem_image.mpr ⟨Q.image (·⁻¹),
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        rw [← hB₁_inv]; exact Finset.mem_image_of_mem _ (hQB ha)
      · rw [Finset.card_image_of_injective _ inv_injective, hQc]
      · rw [Finset.prod_image (fun a _ b _ h => inv_injective h)]
        change (∏ a ∈ Q, (id a)⁻¹) ^ 2 = ((Q.prod id) ^ 2)⁻¹
        rw [Finset.prod_inv_distrib (s := Q) (f := id), inv_pow]
    · exact (Finset.card_image_of_injective _ inv_injective).symm.le
  have hW_in_dps : ∀ u ∈ W, a₀ ^ (m - 1) * ι u ∈ distinctProdSet (m - 1) A_coset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨Q, hQ, rfl⟩
    rcases Finset.mem_powersetCard.mp hQ with ⟨hQB, hQc⟩
    let P := B₁ \ Q
    have hdisj : Disjoint P Q := Finset.sdiff_disjoint
    have hPc : P.card = p := by rw [Finset.card_sdiff_of_subset hQB, hB₁_card, hQc]; omega
    have hPQ_prod : P.prod id * Q.prod id = 1 := by
      rw [← Finset.prod_union hdisj, Finset.sdiff_union_of_subset hQB, hB₁_prod]
    have hPinv : (P.prod id)⁻¹ = Q.prod id := inv_eq_of_mul_eq_one_right hPQ_prod
    have hm := pair_in_dps P Q hdisj hPc hQc
    rwa [hPinv, ← sq] at hm
  have hall_in : (Finset.univ : Finset M').image (fun u => a₀ ^ (m - 1) * ι u) ⊆
      distinctProdSet (m - 1) A_coset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
    by_cases hg1 : g = 1
    · subst hg1; exact hone_in
    · by_cases hgW : g ∈ W
      · exact hW_in_dps g hgW
      · exfalso
        have hW_eq : W = Finset.univ.erase g := Finset.eq_of_subset_of_card_le
          (fun u hu => Finset.mem_erase.mpr ⟨fun h => hgW (h ▸ hu), Finset.mem_univ _⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
        have hginv_not : g⁻¹ ∉ W := fun hin => by
          have : g ∈ W.image (·⁻¹) := Finset.mem_image.mpr ⟨g⁻¹, hin, inv_inv g⟩
          rw [hW_inv] at this; exact hgW this
        have hginv_eq : g⁻¹ = g := by
          by_contra hne
          exact hginv_not (hW_eq ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact hg1 (hsq_eq_one g (by rw [sq]; nth_rw 2 [← hginv_eq]; exact mul_inv_cancel g))
  calc Fintype.card M'
      = ((Finset.univ : Finset M').image (fun u => a₀ ^ (m - 1) * ι u)).card := by
        rw [Finset.card_image_of_injective _ (fun a b hab => hι_inj (mul_left_cancel hab)), Finset.card_univ]
    _ ≤ (distinctProdSet (m - 1) A_coset).card := Finset.card_le_card hall_in

private lemma odd_comm_full_coset_inv_impossible {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) (M : Subgroup K) [Fintype ↥M]
    (hcomm : ∀ x y : ↥M, x * y = y * x)
    (hodd : Odd (Fintype.card ↥M))
    (hm7 : 7 ≤ Fintype.card ↥M)
    (hα_inv : ∀ x : ↥M, a₀⁻¹ * x.1 * a₀ = x.1⁻¹) :
    Fintype.card ↥M ≤ (distinctProdSet (Fintype.card ↥M - 1)
      ((Finset.univ : Finset ↥M).image (fun m => a₀ * m.1))).card := by
  let cg : CommGroup ↥M := { (inferInstance : Group ↥M) with mul_comm := hcomm }
  exact @odd_comm_full_coset_inv_impossible_of_commGroup K _ _ a₀ ↥M cg inferInstance inferInstance
    Subtype.val Subtype.val_injective (fun _ _ => rfl) (fun _ => rfl) rfl hodd hm7 hα_inv

private lemma card_coset_le_of_subgroup {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    (S : Finset M) (H : Subgroup M)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ H) : S.card ≤ Nat.card ↥H := by
  classical
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : S.image (fun y => x₀⁻¹ * y) ⊆ (H : Set M).toFinset := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Set.mem_toFinset.mpr (hdiff x₀ hx₀ y hy)
    calc S.card = (S.image (fun y => x₀⁻¹ * y)).card :=
          (Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel hab)).symm
      _ ≤ (H : Set M).toFinset.card := Finset.card_le_card hsub
      _ = Nat.card ↥H := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_coset_right_le_of_subgroup {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    (S : Finset M) (H : Subgroup M)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ H) : S.card ≤ Nat.card ↥H := by
  classical
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : S.image (fun y => y * x₀⁻¹) ⊆ (H : Set M).toFinset := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Set.mem_toFinset.mpr (hdiff y hy x₀ hx₀)
    calc S.card = (S.image (fun y => y * x₀⁻¹)).card :=
          (Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel hab)).symm
      _ ≤ (H : Set M).toFinset.card := Finset.card_le_card hsub
      _ = Nat.card ↥H := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private def permConjHom {α β : Type*} (e : α ≃ β) : Equiv.Perm α →* Equiv.Perm β where
  toFun := e.permCongr
  map_one' := Equiv.permCongr_refl e
  map_mul' σ τ := by
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.mul_apply]

private lemma full_coset_q1_proper_idx5 {M : Type*} [Group M] [Fintype M]
    (hperf : commutator M = ⊤) (H : Subgroup M) (hHlt : H < ⊤) :
    5 * Nat.card ↥H ≤ Fintype.card M := by
  by_contra hlt
  have hmul := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card (α := M)] at hmul
  have hmul_pos : 0 < Nat.card ↥H * H.index := by rw [hmul]; exact Fintype.card_pos
  have hidx_pos : 0 < H.index := Nat.pos_of_mul_pos_left hmul_pos
  have hidx_ge2 : 2 ≤ H.index := by
    by_contra h1
    have hidx1 : H.index = 1 := by omega
    exact hHlt.ne (Subgroup.index_eq_one.mp hidx1)
  have hidx_le4 : H.index ≤ 4 := by
    have hcard_pos : 0 < Nat.card ↥H := Nat.card_pos
    nlinarith
  have : Fintype (M ⧸ H) := Fintype.ofFinite (M ⧸ H)
  let e := Fintype.equivFin (M ⧸ H)
  let ρ : M →* Equiv.Perm (Fin (Fintype.card (M ⧸ H))) :=
    (permConjHom e).comp (MulAction.toPermHom M (M ⧸ H))
  have hcard_le4 : Fintype.card (M ⧸ H) ≤ 4 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index]; exact hidx_le4
  have htriv := trivial_hom_of_perfect_to_perm_le_four hperf hcard_le4 ρ
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg1 : ρ g = 1 := htriv g
    have h1 : e.permCongr ((MulAction.toPermHom M (M ⧸ H)) g) = 1 := hg1
    have h2 : (MulAction.toPermHom M (M ⧸ H)) g = 1 :=
      e.permCongr.injective (h1.trans (Equiv.permCongr_refl e).symm)
    have hsmul : g • ((1 : M) : M ⧸ H) = ((1 : M) : M ⧸ H) := DFunLike.congr_fun h2 ((1 : M) : M ⧸ H)
    change (QuotientGroup.mk (g * 1) : M ⧸ H) = QuotientGroup.mk 1 at hsmul
    rw [mul_one, QuotientGroup.eq] at hsmul
    simpa using H.inv_mem hsmul
  exact hHlt.ne htop

private lemma full_coset_q1_idx5_imp60 {M : Type*} [Group M] [Fintype M]
    (hperf : commutator M = ⊤) (H : Subgroup M) (h5 : H.index = 5) :
    60 ≤ Fintype.card M := by
  classical
  have : Fintype (M ⧸ H) := Fintype.ofFinite (M ⧸ H)
  have hcard5 : Fintype.card (M ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index]; exact h5
  let e : (M ⧸ H) ≃ Fin 5 := (Fintype.equivFin (M ⧸ H)).trans (finCongr hcard5)
  let ρ : M →* Equiv.Perm (Fin 5) :=
    (permConjHom e).comp (MulAction.toPermHom M (M ⧸ H))
  have hker_le : ρ.ker ≤ H := fun g hg => by
    have h1 : e.permCongr ((MulAction.toPermHom M (M ⧸ H)) g) = 1 := hg
    have h2 : (MulAction.toPermHom M (M ⧸ H)) g = 1 :=
      e.permCongr.injective (h1.trans (Equiv.permCongr_refl e).symm)
    have hsmul : g • ((1 : M) : M ⧸ H) = ((1 : M) : M ⧸ H) := DFunLike.congr_fun h2 ((1 : M) : M ⧸ H)
    change (QuotientGroup.mk (g * 1) : M ⧸ H) = QuotientGroup.mk 1 at hsmul
    rw [mul_one, QuotientGroup.eq] at hsmul
    simpa using H.inv_mem hsmul
  have h5_dvd_range : 5 ∣ Fintype.card ↥ρ.range := by
    have hdvd : H.index ∣ ρ.ker.index := Subgroup.index_dvd_of_le hker_le
    rw [h5] at hdvd
    have hker_card : ρ.ker.index = Fintype.card ↥ρ.range := by
      rw [Subgroup.index, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
    rwa [hker_card] at hdvd
  have hsign : ∀ σ ∈ ρ.range, Equiv.Perm.sign σ = 1 := by
    rintro _ ⟨g, rfl⟩
    have hcom_le : commutator M ≤ (Equiv.Perm.sign.comp ρ).ker := by
      change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ (Equiv.Perm.sign.comp ρ).ker
      rw [Subgroup.commutator_le]
      rintro a - b -
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    have hg_mem : g ∈ commutator M := hperf ▸ Subgroup.mem_top g
    exact hcom_le hg_mem
  have hperf_range : commutator ↥ρ.range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    rcases hy with ⟨g, rfl⟩
    have hg_comm : g ∈ Subgroup.closure (commutatorSet M) := by
      rw [← commutator_eq_closure, hperf]; exact Subgroup.mem_top g
    have hin : ∀ h : M, h ∈ Subgroup.closure (commutatorSet M) →
        (⟨ρ h, ⟨h, rfl⟩⟩ : ↥ρ.range) ∈ commutator ↥ρ.range := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨a, b, rfl⟩
        have heq : (⟨ρ ⁅a, b⁆, ⟨⁅a, b⁆, rfl⟩⟩ : ↥ρ.range) =
            ⁅(⟨ρ a, ⟨a, rfl⟩⟩ : ↥ρ.range), (⟨ρ b, ⟨b, rfl⟩⟩ : ↥ρ.range)⁆ := by
          apply Subtype.ext; simp [commutatorElement_def]
        rw [heq]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      | one =>
        have : (⟨ρ 1, ⟨1, rfl⟩⟩ : ↥ρ.range) = 1 := Subtype.ext (map_one ρ)
        rw [this]; exact Subgroup.one_mem _
      | mul x z _ _ ihx ihz =>
        have heq : (⟨ρ (x * z), ⟨x * z, rfl⟩⟩ : ↥ρ.range) = ⟨ρ x, ⟨x, rfl⟩⟩ * ⟨ρ z, ⟨z, rfl⟩⟩ :=
          Subtype.ext (map_mul ρ x z)
        rw [heq]
        exact Subgroup.mul_mem _ ihx ihz
      | inv x _ ihx =>
        have heq : (⟨ρ x⁻¹, ⟨x⁻¹, rfl⟩⟩ : ↥ρ.range) = (⟨ρ x, ⟨x, rfl⟩⟩)⁻¹ := Subtype.ext (map_inv ρ x)
        rw [heq]
        exact Subgroup.inv_mem _ ihx
    exact hin g hg_comm
  have h60 := a5_perfect_five_dvd_card_sixty ρ.range hsign h5_dvd_range hperf_range
  have hdvd_m : Fintype.card ↥ρ.range ∣ Fintype.card M := by
    have hmul := Subgroup.card_mul_index ρ.ker
    have hker_card : ρ.ker.index = Fintype.card ↥ρ.range := by
      rw [Subgroup.index, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
    rw [hker_card, Nat.card_eq_fintype_card (α := M)] at hmul
    exact ⟨Nat.card ↥ρ.ker, by rw [← hmul, mul_comm]⟩
  have hm_pos : 0 < Fintype.card M := Fintype.card_pos
  rw [h60] at hdvd_m
  exact Nat.le_of_dvd hm_pos hdvd_m

private lemma full_coset_q1_proper_lt60 {M : Type*} [Group M] [Fintype M]
    (hperf : commutator M = ⊤) (H : Subgroup M) (hHlt : H < ⊤) (hm60 : Fintype.card M < 60) :
    6 * Nat.card ↥H ≤ Fintype.card M := by
  have h5 := full_coset_q1_proper_idx5 hperf H hHlt
  have hmul := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card (α := M)] at hmul
  have hne5 : H.index ≠ 5 := fun h => by have := full_coset_q1_idx5_imp60 hperf H h; omega
  have hge5 : 5 ≤ H.index := by nlinarith [Nat.card_pos (α := ↥H)]
  have hge6 : 6 ≤ H.index := by omega
  nlinarith [Nat.card_pos (α := ↥H)]

private def centralizerSub {M : Type*} [Group M] (u : M) : Subgroup M where
  carrier := {v : M | u * v = v * u}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change u * (a * b) = a * b * u
    calc u * (a * b) = (u * a) * b := (mul_assoc _ _ _).symm
      _ = (a * u) * b := by rw [ha]
      _ = a * (u * b) := mul_assoc _ _ _
      _ = a * (b * u) := by rw [hb]
      _ = a * b * u := (mul_assoc _ _ _).symm
  inv_mem' {a} ha := by
    change u * a⁻¹ = a⁻¹ * u
    calc u * a⁻¹ = a⁻¹ * (a * u) * a⁻¹ := by group
      _ = a⁻¹ * (u * a) * a⁻¹ := by rw [← ha]
      _ = a⁻¹ * u := by group

private def twAutSub {M : Type*} [Group M] (α : M ≃* M) (c : M) : Subgroup M where
  carrier := {u : M | α u = c * u * c⁻¹}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change α (a * b) = c * (a * b) * c⁻¹
    rw [map_mul, ha, hb]; group
  inv_mem' {a} ha := by
    change α a⁻¹ = c * a⁻¹ * c⁻¹
    rw [map_inv, ha]; group

private lemma four_in_cosetThree {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) (x y z p₁ p₂ p₃ p₄ : ↥(commutator K))
    (h1 : p₁ ∈ cosetThreeSet a₀ x y z) (h2 : p₂ ∈ cosetThreeSet a₀ x y z)
    (h3 : p₃ ∈ cosetThreeSet a₀ x y z) (h4 : p₄ ∈ cosetThreeSet a₀ x y z)
    (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n14 : p₁ ≠ p₄)
    (n23 : p₂ ≠ p₃) (n24 : p₂ ≠ p₄) (n34 : p₃ ≠ p₄) :
    4 ≤ (cosetThreeSet a₀ x y z).card := by
  have hsub : ({p₁, p₂, p₃, p₄} : Finset ↥(commutator K)) ⊆ cosetThreeSet a₀ x y z := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({p₁, p₂, p₃, p₄} : Finset ↥(commutator K)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34]
  exact hcard4 ▸ Finset.card_le_card hsub

private lemma full_coset_q1_center_lt {M : Type*} [Group M] [Fintype M]
    (hperf : commutator M = ⊤) (hm2 : 2 ≤ Fintype.card M) :
    Subgroup.center M < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have htriv : commutator M = ⊥ := by
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    rintro a - b -
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (by rw [htop]; trivial : a ∈ Subgroup.center M) b).symm
  rw [htriv] at hperf
  have hsub : Subsingleton M := ⟨fun a b => by
    have ha : a = 1 := Subgroup.mem_bot.mp (by rw [hperf]; trivial)
    have hb : b = 1 := Subgroup.mem_bot.mp (by rw [hperf]; trivial)
    rw [ha, hb]⟩
  have := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Perfect-`M` (`q = 1`) inner-automorphism case: picks non-commuting `x, y` and avoids
`C_M(x)`, `C_M(y)`, and three cosets solving `xzy = yzx`, `xyz = yzx`, `yxz = xzy` (index `≥ 5`). -/
private lemma full_coset_q1_inner {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hperf : commutator ↥(commutator K) = ⊤)
    (g : ↥(commutator K))
    (hg : ∀ u : ↥(commutator K), conjAutComm a₀ u = g * u * g⁻¹) :
    ∃ x y z : ↥(commutator K), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      4 ≤ (cosetThreeSet a₀ x y z).card := by
  classical
  let M := ↥(commutator K)
  let m := Fintype.card M
  let α := conjAutComm a₀
  have hcenter_lt : Subgroup.center M < ⊤ := by
    have hm7' : 7 ≤ Fintype.card M := hm7
    exact full_coset_q1_center_lt hperf (by omega)
  have hcent_lt : ∀ u : M, u ∉ Subgroup.center M → centralizerSub u < ⊤ := fun u hu => by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hu (Subgroup.mem_center_iff.mpr (fun v => by
      have hv : v ∈ centralizerSub u := by rw [htop]; trivial
      exact hv.symm))
  have hx_ex : ∃ x : M, x ∉ Subgroup.center M := by
    by_contra hno; push Not at hno
    exact hcenter_lt.ne (eq_top_iff.mpr (fun u _ => hno u))
  rcases hx_ex with ⟨x, hxZ⟩
  have hCx_lt : centralizerSub x < ⊤ := hcent_lt x hxZ
  have hy_ex : ∃ y : M, y ∉ centralizerSub x := by
    by_contra hno; push Not at hno
    exact hCx_lt.ne (eq_top_iff.mpr (fun u _ => hno u))
  rcases hy_ex with ⟨y, hyCx⟩
  have hxy_comm : x * y ≠ y * x := hyCx
  have hyZ : y ∉ Subgroup.center M := fun hy => hxy_comm (Subgroup.mem_center_iff.mp hy x)
  have hCy_lt : centralizerSub y < ⊤ := hcent_lt y hyZ
  have hxy_inv_Z : x * y⁻¹ ∉ Subgroup.center M := fun hz => hxy_comm (by
    have hc := Subgroup.mem_center_iff.mp hz y
    calc x * y = (x * y⁻¹) * y * y := by group
      _ = y * (x * y⁻¹) * y := by rw [← hc]
      _ = y * x := by group)
  have hCxy_lt : centralizerSub (x * y⁻¹) < ⊤ := hcent_lt (x * y⁻¹) hxy_inv_Z
  let A₁ : Finset M := (centralizerSub x : Set M).toFinset
  let A₂ : Finset M := (centralizerSub y : Set M).toFinset
  let S₁ : Finset M := Finset.univ.filter (fun z : M => x * z * y = y * z * x)
  let S₂ : Finset M := Finset.univ.filter (fun z : M => x * y * z = y * z * x)
  let S₃ : Finset M := Finset.univ.filter (fun z : M => y * x * z = x * z * y)
  have hA₁_le : 5 * A₁.card ≤ m := by
    have h5 := full_coset_q1_proper_idx5 hperf _ hCx_lt
    have heq : Nat.card ↥(centralizerSub x) = A₁.card := by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
    linarith
  have hA₂_le : 5 * A₂.card ≤ m := by
    have h5 := full_coset_q1_proper_idx5 hperf _ hCy_lt
    have heq : Nat.card ↥(centralizerSub y) = A₂.card := by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
    linarith
  have hS₁_le : 5 * S₁.card ≤ m := by
    have hle := card_coset_le_of_subgroup S₁ (centralizerSub (x * y⁻¹)) (fun z₁ hz₁ z₂ hz₂ => by
      rw [Finset.mem_filter] at hz₁ hz₂
      change (x * y⁻¹) * (z₁⁻¹ * z₂) = (z₁⁻¹ * z₂) * (x * y⁻¹)
      have h1 : x * z₁ = y * z₁ * (x * y⁻¹) := by
        calc x * z₁ = (x * z₁ * y) * y⁻¹ := by group
          _ = (y * z₁ * x) * y⁻¹ := by rw [hz₁.2]
          _ = y * z₁ * (x * y⁻¹) := by group
      have h2 : x * z₂ = y * z₂ * (x * y⁻¹) := by
        calc x * z₂ = (x * z₂ * y) * y⁻¹ := by group
          _ = (y * z₂ * x) * y⁻¹ := by rw [hz₂.2]
          _ = y * z₂ * (x * y⁻¹) := by group
      have h1' : z₁⁻¹ * y⁻¹ * x * z₁ = x * y⁻¹ := by
        calc z₁⁻¹ * y⁻¹ * x * z₁ = z₁⁻¹ * y⁻¹ * (y * z₁ * (x * y⁻¹)) := by rw [mul_assoc (z₁⁻¹ * y⁻¹), h1]
          _ = x * y⁻¹ := by group
      have h2' : z₂⁻¹ * y⁻¹ * x * z₂ = x * y⁻¹ := by
        calc z₂⁻¹ * y⁻¹ * x * z₂ = z₂⁻¹ * y⁻¹ * (y * z₂ * (x * y⁻¹)) := by rw [mul_assoc (z₂⁻¹ * y⁻¹), h2]
          _ = x * y⁻¹ := by group
      calc (x * y⁻¹) * (z₁⁻¹ * z₂) = (z₁⁻¹ * y⁻¹ * x * z₁) * (z₁⁻¹ * z₂) := by rw [h1']
        _ = z₁⁻¹ * z₂ * (z₂⁻¹ * y⁻¹ * x * z₂) := by group
        _ = (z₁⁻¹ * z₂) * (x * y⁻¹) := by rw [h2'])
    have h5 := full_coset_q1_proper_idx5 hperf _ hCxy_lt
    linarith
  have hS₂_le : 5 * S₂.card ≤ m := by
    have hle := card_coset_le_of_subgroup S₂ (centralizerSub x) (fun z₁ hz₁ z₂ hz₂ => by
      rw [Finset.mem_filter] at hz₁ hz₂
      change x * (z₁⁻¹ * z₂) = (z₁⁻¹ * z₂) * x
      have h1' : z₁⁻¹ * (y⁻¹ * x * y) * z₁ = x := by
        calc z₁⁻¹ * (y⁻¹ * x * y) * z₁ = z₁⁻¹ * y⁻¹ * (x * y * z₁) := by group
          _ = z₁⁻¹ * y⁻¹ * (y * z₁ * x) := by rw [hz₁.2]
          _ = x := by group
      have h2' : z₂⁻¹ * (y⁻¹ * x * y) * z₂ = x := by
        calc z₂⁻¹ * (y⁻¹ * x * y) * z₂ = z₂⁻¹ * y⁻¹ * (x * y * z₂) := by group
          _ = z₂⁻¹ * y⁻¹ * (y * z₂ * x) := by rw [hz₂.2]
          _ = x := by group
      calc x * (z₁⁻¹ * z₂) = (z₁⁻¹ * (y⁻¹ * x * y) * z₁) * (z₁⁻¹ * z₂) := by rw [h1']
        _ = (z₁⁻¹ * z₂) * (z₂⁻¹ * (y⁻¹ * x * y) * z₂) := by group
        _ = (z₁⁻¹ * z₂) * x := by rw [h2'])
    have h5 := full_coset_q1_proper_idx5 hperf _ hCx_lt
    linarith
  have hS₃_le : 5 * S₃.card ≤ m := by
    have hle := card_coset_le_of_subgroup S₃ (centralizerSub y) (fun z₁ hz₁ z₂ hz₂ => by
      rw [Finset.mem_filter] at hz₁ hz₂
      change y * (z₁⁻¹ * z₂) = (z₁⁻¹ * z₂) * y
      have h1' : z₁⁻¹ * (x⁻¹ * y * x) * z₁ = y := by
        calc z₁⁻¹ * (x⁻¹ * y * x) * z₁ = z₁⁻¹ * x⁻¹ * (y * x * z₁) := by group
          _ = z₁⁻¹ * x⁻¹ * (x * z₁ * y) := by rw [hz₁.2]
          _ = y := by group
      have h2' : z₂⁻¹ * (x⁻¹ * y * x) * z₂ = y := by
        calc z₂⁻¹ * (x⁻¹ * y * x) * z₂ = z₂⁻¹ * x⁻¹ * (y * x * z₂) := by group
          _ = z₂⁻¹ * x⁻¹ * (x * z₂ * y) := by rw [hz₂.2]
          _ = y := by group
      calc y * (z₁⁻¹ * z₂) = (z₁⁻¹ * (x⁻¹ * y * x) * z₁) * (z₁⁻¹ * z₂) := by rw [h1']
        _ = (z₁⁻¹ * z₂) * (z₂⁻¹ * (x⁻¹ * y * x) * z₂) := by group
        _ = (z₁⁻¹ * z₂) * y := by rw [h2'])
    have h5 := full_coset_q1_proper_idx5 hperf _ hCy_lt
    linarith
  have h1_inter : (1 : M) ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr
    ⟨Set.mem_toFinset.mpr (centralizerSub x).one_mem, Set.mem_toFinset.mpr (centralizerSub y).one_mem⟩
  have hU_lt : (A₁ ∪ A₂ ∪ S₁ ∪ S₂ ∪ S₃).card < m := by
    have h12 : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card - 1 := by
      have hu := Finset.card_union_add_card_inter A₁ A₂
      have hi : 1 ≤ (A₁ ∩ A₂).card := Finset.card_pos.mpr ⟨1, h1_inter⟩
      omega
    have hu1 := Finset.card_union_le (A₁ ∪ A₂) S₁
    have hu2 := Finset.card_union_le (A₁ ∪ A₂ ∪ S₁) S₂
    have hu3 := Finset.card_union_le (A₁ ∪ A₂ ∪ S₁ ∪ S₂) S₃
    have hA1pos : 1 ≤ A₁.card := Finset.card_pos.mpr ⟨1, (Finset.mem_inter.mp h1_inter).1⟩
    dsimp only [m] at hA₁_le hA₂_le hS₁_le hS₂_le hS₃_le ⊢
    omega
  rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
    0 < (Finset.univ \ (A₁ ∪ A₂ ∪ S₁ ∪ S₂ ∪ S₃)).card) with ⟨z, hz⟩
  rw [Finset.mem_sdiff] at hz
  have hz_not := hz.2
  have hzx : z ∉ centralizerSub x := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Set.mem_toFinset.mpr h)))))
  have hzy : z ∉ centralizerSub y := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Set.mem_toFinset.mpr h)))))
  have hzS₁ : x * z * y ≠ y * z * x := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have hzS₂ : x * y * z ≠ y * z * x := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hzS₃ : y * x * z ≠ x * z * y := fun h => hz_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hxy_ne : x ≠ y := fun h => hxy_comm (by rw [h])
  have hxz_ne : x ≠ z := fun h => hzx (by subst h; change x * x = x * x; rfl)
  have hyz_ne : y ≠ z := fun h => hzy (by subst h; change y * y = y * y; rfl)
  have hshift_prod : ∀ u v w : M, α (α (g * u)) * α (g * v) * (g * w) = g ^ 3 * (u * v * w) := fun u v w => by
    rw [hg, hg, hg, pow_three]; group
  refine ⟨g * x, g * y, g * z, fun h => hxy_ne (mul_left_cancel h),
    fun h => hxz_ne (mul_left_cancel h), fun h => hyz_ne (mul_left_cancel h), ?_⟩
  refine four_in_cosetThree a₀ (g * x) (g * y) (g * z)
    (g ^ 3 * (x * y * z)) (g ^ 3 * (y * x * z)) (g ^ 3 * (x * z * y)) (g ^ 3 * (y * z * x))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hshift_prod x y z]; simp [cosetThreeSet, α]
  · rw [← hshift_prod y x z]; simp [cosetThreeSet, α]
  · rw [← hshift_prod x z y]; simp [cosetThreeSet, α]
  · rw [← hshift_prod y z x]; simp [cosetThreeSet, α]
  · exact fun h => hxy_comm (mul_right_cancel (b := z) (mul_left_cancel h))
  · exact fun h => hzy (mul_left_cancel (a := x) (by simpa [mul_assoc] using mul_left_cancel h))
  · exact fun h => hzS₂ (mul_left_cancel h)
  · exact fun h => hzS₃ (mul_left_cancel h)
  · exact fun h => hzx (mul_left_cancel (a := y) (by simpa [mul_assoc] using mul_left_cancel h))
  · exact fun h => hzS₁ (mul_left_cancel h)

/-- Perfect-`M` (`q = 1`) outer case with `Fix(α) ≤ Z(M)`: uses `[M : Z(M)] ≥ 6` (index `5` is
impossible for nonabelian `M`) together with `[M : H] ≥ 5` (or `≥ 6` when `m < 60`) to choose `y`
giving four distinct products in `Π₃(a₀{1, x₀, y})`. -/
private lemma full_coset_q1_fix_le_center {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hperf : commutator ↥(commutator K) = ⊤)
    (htw_lt : ∀ c : ↥(commutator K), twAutSub (conjAutComm a₀) c < ⊤)
    (hfixZ : twAutSub (conjAutComm a₀) 1 ≤ Subgroup.center ↥(commutator K)) :
    ∃ x y z : ↥(commutator K), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      4 ≤ (cosetThreeSet a₀ x y z).card := by
  classical
  let M := ↥(commutator K)
  let m := Fintype.card M
  let α := conjAutComm a₀
  let fixSub := twAutSub α 1
  have hcenter_lt : Subgroup.center M < ⊤ := by
    have hm7' : 7 ≤ Fintype.card M := hm7
    exact full_coset_q1_center_lt hperf (by omega)
  have hcenter_le : 6 * Nat.card ↥(Subgroup.center M) ≤ m := by
    have h5 := full_coset_q1_proper_idx5 hperf _ hcenter_lt
    have hmul := Subgroup.card_mul_index (Subgroup.center M)
    rw [Nat.card_eq_fintype_card (α := M)] at hmul
    have hne5 : (Subgroup.center M).index ≠ 5 := fun h5' => by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hcard5 : Nat.card (M ⧸ Subgroup.center M) = 5 := by rw [← Subgroup.index]; exact h5'
      have hcyc := isCyclic_of_prime_card (α := M ⧸ Subgroup.center M) (p := 5) hcard5
      obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := M ⧸ Subgroup.center M)
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) q
      have hcomm : ∀ a b : M, a * b = b * a := fun a b => by
        rcases hq (QuotientGroup.mk' (Subgroup.center M) a) with ⟨ia, hia⟩
        rcases hq (QuotientGroup.mk' (Subgroup.center M) b) with ⟨ib, hib⟩
        have hza : g₀ ^ (-ia) * a ∈ Subgroup.center M := by
          rw [← QuotientGroup.ker_mk' (Subgroup.center M), MonoidHom.mem_ker, map_mul, map_zpow,
            ← hia, zpow_neg, inv_mul_cancel]
        have hzb : g₀ ^ (-ib) * b ∈ Subgroup.center M := by
          rw [← QuotientGroup.ker_mk' (Subgroup.center M), MonoidHom.mem_ker, map_mul, map_zpow,
            ← hib, zpow_neg, inv_mul_cancel]
        have ha_eq : a = g₀ ^ ia * (g₀ ^ (-ia) * a) := by group
        have hb_eq : b = g₀ ^ ib * (g₀ ^ (-ib) * b) := by group
        rw [ha_eq, hb_eq]
        have hc1 := Subgroup.mem_center_iff.mp hza
        have hc2 := Subgroup.mem_center_iff.mp hzb
        calc g₀ ^ ia * (g₀ ^ (-ia) * a) * (g₀ ^ ib * (g₀ ^ (-ib) * b))
            = (g₀ ^ ia * g₀ ^ ib) * ((g₀ ^ (-ia) * a) * (g₀ ^ (-ib) * b)) := by
              calc g₀ ^ ia * (g₀ ^ (-ia) * a) * (g₀ ^ ib * (g₀ ^ (-ib) * b))
                  = g₀ ^ ia * ((g₀ ^ (-ia) * a) * g₀ ^ ib) * (g₀ ^ (-ib) * b) := by group
                _ = g₀ ^ ia * (g₀ ^ ib * (g₀ ^ (-ia) * a)) * (g₀ ^ (-ib) * b) := by rw [← hc1 (g₀ ^ ib)]
                _ = (g₀ ^ ia * g₀ ^ ib) * ((g₀ ^ (-ia) * a) * (g₀ ^ (-ib) * b)) := by group
          _ = (g₀ ^ ib * g₀ ^ ia) * ((g₀ ^ (-ib) * b) * (g₀ ^ (-ia) * a)) := by
              rw [← zpow_add, add_comm ia ib, zpow_add, hc1 (g₀ ^ (-ib) * b)]
          _ = g₀ ^ ib * (g₀ ^ (-ib) * b) * (g₀ ^ ia * (g₀ ^ (-ia) * a)) := by
              calc (g₀ ^ ib * g₀ ^ ia) * ((g₀ ^ (-ib) * b) * (g₀ ^ (-ia) * a))
                  = g₀ ^ ib * ((g₀ ^ (-ib) * b) * g₀ ^ ia) * (g₀ ^ (-ia) * a) := by
                    have h1 := hc2 (g₀ ^ ia)
                    calc (g₀ ^ ib * g₀ ^ ia) * ((g₀ ^ (-ib) * b) * (g₀ ^ (-ia) * a))
                        = g₀ ^ ib * (g₀ ^ ia * (g₀ ^ (-ib) * b)) * (g₀ ^ (-ia) * a) := by group
                      _ = g₀ ^ ib * ((g₀ ^ (-ib) * b) * g₀ ^ ia) * (g₀ ^ (-ia) * a) := by rw [h1]
                _ = g₀ ^ ib * (g₀ ^ (-ib) * b) * (g₀ ^ ia * (g₀ ^ (-ia) * a)) := by group
      have htriv : commutator M = ⊥ := by
        rw [eq_bot_iff]
        change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ ⊥
        rw [Subgroup.commutator_le]
        rintro a - b -
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hcomm a b
      rw [htriv] at hperf
      have hsub : Subsingleton M := ⟨fun a b => by
        have ha : a = 1 := Subgroup.mem_bot.mp (by rw [hperf]; trivial)
        have hb : b = 1 := Subgroup.mem_bot.mp (by rw [hperf]; trivial)
        rw [ha, hb]⟩
      have hle1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      dsimp only [M] at hle1
      omega
    have hge5 : 5 ≤ (Subgroup.center M).index := by nlinarith [Nat.card_pos (α := ↥(Subgroup.center M))]
    have hge6 : 6 ≤ (Subgroup.center M).index := by omega
    nlinarith [Nat.card_pos (α := ↥(Subgroup.center M))]
  have hcent_lt : ∀ u : M, u ∉ Subgroup.center M → centralizerSub u < ⊤ := fun u hu => by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hu (Subgroup.mem_center_iff.mpr (fun v => by
      have hv : v ∈ centralizerSub u := by rw [htop]; trivial
      exact hv.symm))
  have hfix_iff : ∀ u : M, u ∈ fixSub ↔ α u = u := fun u => by
    change α u = 1 * u * 1⁻¹ ↔ α u = u
    simp
  have hx_ex' : ∃ x : M, x ∉ Subgroup.center M := by
    by_contra hno; push Not at hno
    exact hcenter_lt.ne (eq_top_iff.mpr (fun u _ => hno u))
  rcases hx_ex' with ⟨x₀, hx₀Z⟩
  have hx₀fix : x₀ ∉ fixSub := fun h => hx₀Z (hfixZ h)
  have hx₀1 : x₀ ≠ 1 := fun h => hx₀fix (h ▸ fixSub.one_mem)
  have hx₀α : α x₀ ≠ x₀ := fun h => hx₀fix ((hfix_iff x₀).mpr h)
  let A₀ : Finset M := (fixSub : Set M).toFinset
  let S₁ : Finset M := Finset.univ.filter (fun y : M => α x₀ * y = α y * x₀)
  let S₂ : Finset M := Finset.univ.filter (fun y : M => α x₀ * y = α (α x₀) * α y)
  let S₃ : Finset M := Finset.univ.filter (fun y : M => α y * x₀ = α (α x₀) * y)
  let S₄ : Finset M := Finset.univ.filter (fun y : M => α y * x₀ = α (α x₀) * α y)
  have hA₀_le : 6 * A₀.card ≤ m := by
    have hsub_le : Nat.card ↥fixSub ≤ Nat.card ↥(Subgroup.center M) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hfixZ)
    have hA₀eq : A₀.card = Nat.card ↥fixSub := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
    omega
  have hS₁_sub : S₁.card ≤ Nat.card ↥(twAutSub α x₀) := card_coset_le_of_subgroup S₁ (twAutSub α x₀) (fun y₁ hy₁ y₂ hy₂ => by
    rw [Finset.mem_filter] at hy₁ hy₂
    change α (y₁⁻¹ * y₂) = x₀ * (y₁⁻¹ * y₂) * x₀⁻¹
    have e1 : (α y₁)⁻¹ = x₀ * y₁⁻¹ * (α x₀)⁻¹ := by
      calc (α y₁)⁻¹ = x₀ * (α y₁ * x₀)⁻¹ := by group
        _ = x₀ * (α x₀ * y₁)⁻¹ := by rw [hy₁.2]
        _ = x₀ * y₁⁻¹ * (α x₀)⁻¹ := by group
    have e2 : α y₂ = α x₀ * y₂ * x₀⁻¹ := by rw [hy₂.2]; group
    rw [map_mul, map_inv, e1, e2]; group)
  have hS₂_sub : S₂.card ≤ Nat.card ↥(twAutSub α ((α (α x₀))⁻¹ * α x₀)) :=
    card_coset_right_le_of_subgroup S₂ (twAutSub α ((α (α x₀))⁻¹ * α x₀)) (fun y₁ hy₁ y₂ hy₂ => by
      rw [Finset.mem_filter] at hy₁ hy₂
      change α (y₁ * y₂⁻¹) = ((α (α x₀))⁻¹ * α x₀) * (y₁ * y₂⁻¹) * ((α (α x₀))⁻¹ * α x₀)⁻¹
      have e1 : α y₁ = (α (α x₀))⁻¹ * α x₀ * y₁ := by
        calc α y₁ = (α (α x₀))⁻¹ * (α (α x₀) * α y₁) := by group
          _ = (α (α x₀))⁻¹ * (α x₀ * y₁) := by rw [← hy₁.2]
          _ = (α (α x₀))⁻¹ * α x₀ * y₁ := by group
      have e2 : (α y₂)⁻¹ = y₂⁻¹ * (α x₀)⁻¹ * α (α x₀) := by
        calc (α y₂)⁻¹ = ((α (α x₀))⁻¹ * (α (α x₀) * α y₂))⁻¹ := by group
          _ = ((α (α x₀))⁻¹ * (α x₀ * y₂))⁻¹ := by rw [← hy₂.2]
          _ = y₂⁻¹ * (α x₀)⁻¹ * α (α x₀) := by group
      rw [map_mul, map_inv, e1, e2]; group)
  have hS₃_sub : S₃.card ≤ Nat.card ↥(twAutSub α x₀) := card_coset_le_of_subgroup S₃ (twAutSub α x₀) (fun y₁ hy₁ y₂ hy₂ => by
    rw [Finset.mem_filter] at hy₁ hy₂
    change α (y₁⁻¹ * y₂) = x₀ * (y₁⁻¹ * y₂) * x₀⁻¹
    have e1 : (α y₁)⁻¹ = x₀ * y₁⁻¹ * (α (α x₀))⁻¹ := by
      calc (α y₁)⁻¹ = x₀ * (α y₁ * x₀)⁻¹ := by group
        _ = x₀ * (α (α x₀) * y₁)⁻¹ := by rw [hy₁.2]
        _ = x₀ * y₁⁻¹ * (α (α x₀))⁻¹ := by group
    have e2 : α y₂ = α (α x₀) * y₂ * x₀⁻¹ := by
      calc α y₂ = (α y₂ * x₀) * x₀⁻¹ := by group
        _ = (α (α x₀) * y₂) * x₀⁻¹ := by rw [hy₂.2]
    rw [map_mul, map_inv, e1, e2]; group)
  have hS₄_sub : S₄.card ≤ Nat.card ↥(centralizerSub x₀) := by
    have hsub : S₄.image α ⊆ Finset.univ.filter (fun w : M => w * x₀ = α (α x₀) * w) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    calc S₄.card = (S₄.image α).card := (Finset.card_image_of_injective _ α.injective).symm
      _ ≤ (Finset.univ.filter (fun w : M => w * x₀ = α (α x₀) * w)).card := Finset.card_le_card hsub
      _ ≤ Nat.card ↥(centralizerSub x₀) := card_coset_le_of_subgroup _ (centralizerSub x₀) (fun w₁ hw₁ w₂ hw₂ => by
          rw [Finset.mem_filter] at hw₁ hw₂
          change x₀ * (w₁⁻¹ * w₂) = (w₁⁻¹ * w₂) * x₀
          have e1 : w₁⁻¹ * α (α x₀) * w₁ = x₀ := by
            calc w₁⁻¹ * α (α x₀) * w₁ = w₁⁻¹ * (α (α x₀) * w₁) := by group
              _ = w₁⁻¹ * (w₁ * x₀) := by rw [← hw₁.2]
              _ = x₀ := by group
          have e2 : w₂⁻¹ * α (α x₀) * w₂ = x₀ := by
            calc w₂⁻¹ * α (α x₀) * w₂ = w₂⁻¹ * (α (α x₀) * w₂) := by group
              _ = w₂⁻¹ * (w₂ * x₀) := by rw [← hw₂.2]
              _ = x₀ := by group
          calc x₀ * (w₁⁻¹ * w₂) = (w₁⁻¹ * α (α x₀) * w₁) * (w₁⁻¹ * w₂) := by rw [e1]
            _ = (w₁⁻¹ * w₂) * (w₂⁻¹ * α (α x₀) * w₂) := by group
            _ = (w₁⁻¹ * w₂) * x₀ := by rw [e2])
  have hU_lt : (A₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄).card < m := by
    have hu : (A₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ A₀.card + S₁.card + S₂.card + S₃.card + S₄.card := by
      calc (A₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄).card
          ≤ (A₀ ∪ S₁ ∪ S₂ ∪ S₃).card + S₄.card := Finset.card_union_le _ _
        _ ≤ (A₀ ∪ S₁ ∪ S₂).card + S₃.card + S₄.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (A₀ ∪ S₁).card + S₂.card + S₃.card + S₄.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ A₀.card + S₁.card + S₂.card + S₃.card + S₄.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    have h1 := full_coset_q1_proper_idx5 hperf _ (htw_lt x₀)
    have h2 := full_coset_q1_proper_idx5 hperf _ (htw_lt ((α (α x₀))⁻¹ * α x₀))
    have h4 := full_coset_q1_proper_idx5 hperf _ (hcent_lt x₀ hx₀Z)
    by_cases hm60 : m < 60
    · have h1' := full_coset_q1_proper_lt60 hperf _ (htw_lt x₀) hm60
      have h2' := full_coset_q1_proper_lt60 hperf _ (htw_lt ((α (α x₀))⁻¹ * α x₀)) hm60
      have h4' := full_coset_q1_proper_lt60 hperf _ (hcent_lt x₀ hx₀Z) hm60
      dsimp only [m, M, α] at *
      omega
    · dsimp only [m, M, α] at *
      omega
  rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
    0 < (Finset.univ \ (A₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄)).card) with ⟨y, hy⟩
  rw [Finset.mem_sdiff] at hy
  have hy_not := hy.2
  have hyfix : α y ≠ y := fun h => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Set.mem_toFinset.mpr ((hfix_iff y).mpr h))))))
  have hyS₁ : α x₀ * y ≠ α y * x₀ := fun h => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
  have hyS₂ : α x₀ * y ≠ α (α x₀) * α y := fun h => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have hyS₃ : α y * x₀ ≠ α (α x₀) * y := fun h => hy_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hyS₄ : α y * x₀ ≠ α (α x₀) * α y := fun h => hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hy1 : y ≠ 1 := fun h => hyfix (by simp [h])
  have hyx₀ : y ≠ x₀ := fun h => hyS₁ (by rw [h])
  refine ⟨1, x₀, y, hx₀1.symm, hy1.symm, hyx₀.symm, ?_⟩
  refine four_in_cosetThree a₀ 1 x₀ y
    (α x₀ * y) (α y * x₀) (α (α x₀) * y) (α (α x₀) * α y)
    ?_ ?_ ?_ ?_ hyS₁ ?_ hyS₂ hyS₃ hyS₄ ?_
  · simp [cosetThreeSet, α]
  · simp [cosetThreeSet, α]
  · simp [cosetThreeSet, α]
  · simp [cosetThreeSet, α]
  · exact fun h => hx₀α (α.injective (mul_right_cancel h)).symm
  · exact fun h => hyfix (mul_left_cancel h).symm

/-- Perfect-`M` (`q = 1`) outer case with a noncentral fixed element `h ∈ Fix(α) \ Z(M)`:
avoids at most five proper subgroups/cosets (either with `{1, h, y}` when `K_C2 < ⊤`, or with
`{1, x₀, y}` when `α²(u) = h * u * h⁻¹` identically). -/
private lemma full_coset_q1_fix_not_center {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hperf : commutator ↥(commutator K) = ⊤)
    (htw_lt : ∀ c : ↥(commutator K), twAutSub (conjAutComm a₀) c < ⊤)
    (hfixZ : ¬ twAutSub (conjAutComm a₀) 1 ≤ Subgroup.center ↥(commutator K)) :
    ∃ x y z : ↥(commutator K), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      4 ≤ (cosetThreeSet a₀ x y z).card := by
  classical
  let M := ↥(commutator K)
  let m := Fintype.card M
  let α := conjAutComm a₀
  let fixSub := twAutSub α 1
  have hfix_lt : fixSub < ⊤ := htw_lt 1
  have hfix_iff : ∀ u : M, u ∈ fixSub ↔ α u = u := fun u => by
    change α u = 1 * u * 1⁻¹ ↔ α u = u
    simp
  have hcent_lt : ∀ u : M, u ∉ Subgroup.center M → centralizerSub u < ⊤ := fun u hu => by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hu (Subgroup.mem_center_iff.mpr (fun v => by
      have hv : v ∈ centralizerSub u := by rw [htop]; trivial
      exact hv.symm))
  have hh_ex : ∃ h : M, h ∈ fixSub ∧ h ∉ Subgroup.center M := by
    by_contra hno; push Not at hno
    exact hfixZ hno
  rcases hh_ex with ⟨h, hhfix, hhZ⟩
  have hhα : α h = h := (hfix_iff h).mp hhfix
  have hh1 : h ≠ 1 := fun h1 => hhZ (h1 ▸ (Subgroup.center M).one_mem)
  let K_C : Subgroup M := twAutSub α h
  let K_C2 : Subgroup M :=
    { carrier := {u : M | α (α u) = h * u * h⁻¹}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change α (α (a * b)) = h * (a * b) * h⁻¹
        rw [map_mul, map_mul, ha, hb]; group
      inv_mem' := fun {a} ha => by
        change α (α a⁻¹) = h * a⁻¹ * h⁻¹
        rw [map_inv, map_inv, ha]; group }
  by_cases hC2_lt : K_C2 < ⊤
  · let A₁ : Finset M := (fixSub : Set M).toFinset
    let A₂ : Finset M := (K_C : Set M).toFinset
    let A₃ : Finset M := (K_C : Set M).toFinset.image α.symm
    let A₄ : Finset M := (centralizerSub h : Set M).toFinset.image α.symm
    let A₅ : Finset M := (K_C2 : Set M).toFinset
    have hA₁_le : 5 * A₁.card ≤ m := by
      have h5 := full_coset_q1_proper_idx5 hperf _ hfix_lt
      have heq : Nat.card ↥fixSub = A₁.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      linarith
    have hA₂_le : 5 * A₂.card ≤ m := by
      have h5 := full_coset_q1_proper_idx5 hperf _ (htw_lt h)
      have heq : Nat.card ↥K_C = A₂.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      linarith
    have hA₃_le : 5 * A₃.card ≤ m := by rw [Finset.card_image_of_injective _ α.symm.injective]; exact hA₂_le
    have hA₄_le : 5 * A₄.card ≤ m := by
      rw [Finset.card_image_of_injective _ α.symm.injective]
      have h5 := full_coset_q1_proper_idx5 hperf _ (hcent_lt h hhZ)
      have heq : Nat.card ↥(centralizerSub h) = (centralizerSub h : Set M).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      linarith
    have hA₅_le : 5 * A₅.card ≤ m := by
      have h5 := full_coset_q1_proper_idx5 hperf _ hC2_lt
      have heq : Nat.card ↥K_C2 = A₅.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      linarith
    have h1_inter : (1 : M) ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr
      ⟨Set.mem_toFinset.mpr fixSub.one_mem, Set.mem_toFinset.mpr K_C.one_mem⟩
    have hU_lt : (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅).card < m := by
      have h12 : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card - 1 := by
        have hu := Finset.card_union_add_card_inter A₁ A₂
        have hi : 1 ≤ (A₁ ∩ A₂).card := Finset.card_pos.mpr ⟨1, h1_inter⟩
        omega
      have hu : (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅).card ≤ (A₁ ∪ A₂).card + A₃.card + A₄.card + A₅.card :=
        (Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅).trans (Nat.add_le_add_right
          ((Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄).trans (Nat.add_le_add_right
            (Finset.card_union_le (A₁ ∪ A₂) A₃) A₄.card)) A₅.card)
      have hA1pos : 1 ≤ A₁.card := Finset.card_pos.mpr ⟨1, (Finset.mem_inter.mp h1_inter).1⟩
      dsimp only [m] at *
      omega
    rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
      0 < (Finset.univ \ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅)).card) with ⟨y, hy⟩
    rw [Finset.mem_sdiff] at hy
    have hy_not := hy.2
    have hyfix : α y ≠ y := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Set.mem_toFinset.mpr ((hfix_iff y).mpr h1))))))
    have hyKC : α y ≠ h * y * h⁻¹ := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Set.mem_toFinset.mpr h1)))))
    have hyKCα : α (α y) ≠ h * α y * h⁻¹ := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α y, Set.mem_toFinset.mpr h1, α.symm_apply_apply y⟩))))
    have hyChα : h * α y ≠ α y * h := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α y, Set.mem_toFinset.mpr h1, α.symm_apply_apply y⟩)))
    have hyKC2 : α (α y) ≠ h * y * h⁻¹ := fun h1 => hy_not (Finset.mem_union_right _ (Set.mem_toFinset.mpr h1))
    have hy1 : y ≠ 1 := fun h1 => hyfix (by simp [h1])
    have hyh : y ≠ h := fun h1 => hyfix (by rw [h1, hhα])
    refine ⟨1, h, y, hh1.symm, hy1.symm, hyh.symm, ?_⟩
    refine four_in_cosetThree a₀ 1 h y (h * y) (α y * h) (h * α y) (α (α y) * h)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [cosetThreeSet, α, hhα]
    · simp [cosetThreeSet, α, hhα]
    · simp [cosetThreeSet, α, hhα]
    · simp [cosetThreeSet, α, hhα]
    · exact fun heq => hyKC (by rw [heq]; group)
    · exact fun heq => hyfix (mul_left_cancel heq).symm
    · exact fun heq => hyKC2 (by rw [heq]; group)
    · exact fun heq => hyChα heq.symm
    · exact fun heq => hyfix (α.injective (mul_right_cancel heq)).symm
    · exact fun heq => hyKCα (by rw [heq]; group)
  · have hα2_eq : ∀ u : M, α (α u) = h * u * h⁻¹ := fun u => by
      have htop : K_C2 = ⊤ := by_contra fun hne => hC2_lt (lt_top_iff_ne_top.mpr hne)
      change u ∈ K_C2
      rw [htop]; trivial
    have hx_ex : ∃ x : M, x ∉ K_C ∧ x ∉ centralizerSub h := by
      let U₁ : Finset M := (K_C : Set M).toFinset
      let U₂ : Finset M := (centralizerSub h : Set M).toFinset
      have hU₁ : 5 * U₁.card ≤ m := by
        have h5 := full_coset_q1_proper_idx5 hperf _ (htw_lt h)
        have heq : Nat.card ↥K_C = U₁.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
        linarith
      have hU₂ : 5 * U₂.card ≤ m := by
        have h5 := full_coset_q1_proper_idx5 hperf _ (hcent_lt h hhZ)
        have heq : Nat.card ↥(centralizerSub h) = U₂.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
        linarith
      have hm7' : 7 ≤ m := hm7
      have hlt : (U₁ ∪ U₂).card < m := (Finset.card_union_le _ _).trans_lt (by omega)
      rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
        0 < (Finset.univ \ (U₁ ∪ U₂)).card) with ⟨x, hx⟩
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      push Not at hx
      exact ⟨x, fun h1 => hx.2.1 (Set.mem_toFinset.mpr h1), fun h2 => hx.2.2 (Set.mem_toFinset.mpr h2)⟩
    rcases hx_ex with ⟨x₀, hx₀KC, hx₀Ch⟩
    have hx₀Z : x₀ ∉ Subgroup.center M := fun hz => hx₀Ch (Subgroup.mem_center_iff.mp hz h)
    have hx₀1 : x₀ ≠ 1 := fun h1 => hx₀Z (h1 ▸ (Subgroup.center M).one_mem)
    let u₀ : M := h * x₀ * h⁻¹
    have hαx₀_ne_u₀ : α x₀ ≠ u₀ := hx₀KC
    let A₀ : Finset M := (fixSub : Set M).toFinset
    let S₁₂ : Finset M := Finset.univ.filter (fun y : M => α x₀ * y = α y * x₀)
    let S₁₄ : Finset M := Finset.univ.filter (fun y : M => α x₀ * y = u₀ * α y)
    let S₂₃ : Finset M := Finset.univ.filter (fun y : M => α y * x₀ = u₀ * y)
    let S₂₄ : Finset M := Finset.univ.filter (fun y : M => α y * x₀ = u₀ * α y)
    have hA₀_le : 5 * A₀.card ≤ m := by
      have h5 := full_coset_q1_proper_idx5 hperf _ hfix_lt
      have heq : Nat.card ↥fixSub = A₀.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      linarith
    have hS₁₂_le : 5 * S₁₂.card ≤ m := by
      have hle := card_coset_le_of_subgroup S₁₂ (twAutSub α x₀) (fun y₁ hy₁ y₂ hy₂ => by
        rw [Finset.mem_filter] at hy₁ hy₂
        change α (y₁⁻¹ * y₂) = x₀ * (y₁⁻¹ * y₂) * x₀⁻¹
        have e1 : (α y₁)⁻¹ = x₀ * y₁⁻¹ * (α x₀)⁻¹ := by
          calc (α y₁)⁻¹ = x₀ * (α y₁ * x₀)⁻¹ := by group
            _ = x₀ * (α x₀ * y₁)⁻¹ := by rw [hy₁.2]
            _ = x₀ * y₁⁻¹ * (α x₀)⁻¹ := by group
        have e2 : α y₂ = α x₀ * y₂ * x₀⁻¹ := by rw [hy₂.2]; group
        rw [map_mul, map_inv, e1, e2]; group)
      have h5 := full_coset_q1_proper_idx5 hperf _ (htw_lt x₀)
      linarith
    have hS₁₄_le : 5 * S₁₄.card ≤ m := by
      have hle := card_coset_right_le_of_subgroup S₁₄ (twAutSub α (u₀⁻¹ * α x₀)) (fun y₁ hy₁ y₂ hy₂ => by
        rw [Finset.mem_filter] at hy₁ hy₂
        change α (y₁ * y₂⁻¹) = (u₀⁻¹ * α x₀) * (y₁ * y₂⁻¹) * (u₀⁻¹ * α x₀)⁻¹
        have e1 : α y₁ = u₀⁻¹ * α x₀ * y₁ := by
          calc α y₁ = u₀⁻¹ * (u₀ * α y₁) := by group
            _ = u₀⁻¹ * (α x₀ * y₁) := by rw [← hy₁.2]
            _ = u₀⁻¹ * α x₀ * y₁ := by group
        have e2 : (α y₂)⁻¹ = y₂⁻¹ * (α x₀)⁻¹ * u₀ := by
          calc (α y₂)⁻¹ = (u₀⁻¹ * (u₀ * α y₂))⁻¹ := by group
            _ = (u₀⁻¹ * (α x₀ * y₂))⁻¹ := by rw [← hy₂.2]
            _ = y₂⁻¹ * (α x₀)⁻¹ * u₀ := by group
        rw [map_mul, map_inv, e1, e2]; group)
      have h5 := full_coset_q1_proper_idx5 hperf _ (htw_lt (u₀⁻¹ * α x₀))
      linarith
    have hS₂₃_le : 5 * S₂₃.card ≤ m := by
      have hle := card_coset_le_of_subgroup S₂₃ (twAutSub α x₀) (fun y₁ hy₁ y₂ hy₂ => by
        rw [Finset.mem_filter] at hy₁ hy₂
        change α (y₁⁻¹ * y₂) = x₀ * (y₁⁻¹ * y₂) * x₀⁻¹
        have e1 : (α y₁)⁻¹ = x₀ * y₁⁻¹ * u₀⁻¹ := by
          calc (α y₁)⁻¹ = x₀ * (α y₁ * x₀)⁻¹ := by group
            _ = x₀ * (u₀ * y₁)⁻¹ := by rw [hy₁.2]
            _ = x₀ * y₁⁻¹ * u₀⁻¹ := by group
        have e2 : α y₂ = u₀ * y₂ * x₀⁻¹ := by
          calc α y₂ = (α y₂ * x₀) * x₀⁻¹ := by group
            _ = (u₀ * y₂) * x₀⁻¹ := by rw [hy₂.2]
        rw [map_mul, map_inv, e1, e2]; group)
      have h5 := full_coset_q1_proper_idx5 hperf _ (htw_lt x₀)
      linarith
    have hS₂₄_le : 5 * S₂₄.card ≤ m := by
      have hle : S₂₄.card ≤ Nat.card ↥(centralizerSub x₀) := by
        have hsub : S₂₄.image α ⊆ Finset.univ.filter (fun w : M => w * x₀ = u₀ * w) := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        calc S₂₄.card = (S₂₄.image α).card := (Finset.card_image_of_injective _ α.injective).symm
          _ ≤ (Finset.univ.filter (fun w : M => w * x₀ = u₀ * w)).card := Finset.card_le_card hsub
          _ ≤ Nat.card ↥(centralizerSub x₀) := card_coset_le_of_subgroup _ (centralizerSub x₀) (fun w₁ hw₁ w₂ hw₂ => by
              rw [Finset.mem_filter] at hw₁ hw₂
              change x₀ * (w₁⁻¹ * w₂) = (w₁⁻¹ * w₂) * x₀
              have e1 : w₁⁻¹ * u₀ * w₁ = x₀ := by
                calc w₁⁻¹ * u₀ * w₁ = w₁⁻¹ * (u₀ * w₁) := by group
                  _ = w₁⁻¹ * (w₁ * x₀) := by rw [← hw₁.2]
                  _ = x₀ := by group
              have e2 : w₂⁻¹ * u₀ * w₂ = x₀ := by
                calc w₂⁻¹ * u₀ * w₂ = w₂⁻¹ * (u₀ * w₂) := by group
                  _ = w₂⁻¹ * (w₂ * x₀) := by rw [← hw₂.2]
                  _ = x₀ := by group
              calc x₀ * (w₁⁻¹ * w₂) = (w₁⁻¹ * u₀ * w₁) * (w₁⁻¹ * w₂) := by rw [e1]
                _ = (w₁⁻¹ * w₂) * (w₂⁻¹ * u₀ * w₂) := by group
                _ = (w₁⁻¹ * w₂) * x₀ := by rw [e2])
      have h5 := full_coset_q1_proper_idx5 hperf _ (hcent_lt x₀ hx₀Z)
      linarith
    have hh_inter : h ∈ A₀ ∩ S₂₃ := Finset.mem_inter.mpr
      ⟨Set.mem_toFinset.mpr hhfix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hhα]; dsimp [u₀]; group⟩⟩
    have hU_lt : (A₀ ∪ S₂₃ ∪ S₁₂ ∪ S₁₄ ∪ S₂₄).card < m := by
      have h03 : (A₀ ∪ S₂₃).card ≤ A₀.card + S₂₃.card - 1 := by
        have hu := Finset.card_union_add_card_inter A₀ S₂₃
        have hi : 1 ≤ (A₀ ∩ S₂₃).card := Finset.card_pos.mpr ⟨h, hh_inter⟩
        omega
      have hu : (A₀ ∪ S₂₃ ∪ S₁₂ ∪ S₁₄ ∪ S₂₄).card ≤
          (A₀ ∪ S₂₃).card + S₁₂.card + S₁₄.card + S₂₄.card := by
        calc (A₀ ∪ S₂₃ ∪ S₁₂ ∪ S₁₄ ∪ S₂₄).card
            ≤ (A₀ ∪ S₂₃ ∪ S₁₂ ∪ S₁₄).card + S₂₄.card := Finset.card_union_le _ _
          _ ≤ (A₀ ∪ S₂₃ ∪ S₁₂).card + S₁₄.card + S₂₄.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (A₀ ∪ S₂₃).card + S₁₂.card + S₁₄.card + S₂₄.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      have hA0pos : 1 ≤ A₀.card := Finset.card_pos.mpr ⟨h, (Finset.mem_inter.mp hh_inter).1⟩
      dsimp only [m, M] at *
      omega
    rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
      0 < (Finset.univ \ (A₀ ∪ S₂₃ ∪ S₁₂ ∪ S₁₄ ∪ S₂₄)).card) with ⟨y, hy⟩
    rw [Finset.mem_sdiff] at hy
    have hy_not := hy.2
    have hyfix : α y ≠ y := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Set.mem_toFinset.mpr ((hfix_iff y).mpr h1))))))
    have hyS₂₃ : α y * x₀ ≠ u₀ * y := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))))
    have hyS₁₂ : α x₀ * y ≠ α y * x₀ := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))))
    have hyS₁₄ : α x₀ * y ≠ u₀ * α y := fun h1 => hy_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
    have hyS₂₄ : α y * x₀ ≠ u₀ * α y := fun h1 => hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    have hy1 : y ≠ 1 := fun h1 => hyfix (by simp [h1])
    have hyx₀ : y ≠ x₀ := fun h1 => hyS₁₂ (by rw [h1])
    refine ⟨1, x₀, y, hx₀1.symm, hy1.symm, hyx₀.symm, ?_⟩
    have hm1 : α x₀ * y ∈ cosetThreeSet a₀ 1 x₀ y := by simp [cosetThreeSet, α]
    have hm2 : α y * x₀ ∈ cosetThreeSet a₀ 1 x₀ y := by simp [cosetThreeSet, α]
    have hm3 : u₀ * y ∈ cosetThreeSet a₀ 1 x₀ y := by
      have h0 : α (α x₀) * α 1 * y ∈ cosetThreeSet a₀ 1 x₀ y := by simp [cosetThreeSet, α]
      rwa [hα2_eq x₀, show α 1 = 1 from map_one α, mul_one] at h0
    have hm4 : u₀ * α y ∈ cosetThreeSet a₀ 1 x₀ y := by
      have h0 : α (α x₀) * α y * 1 ∈ cosetThreeSet a₀ 1 x₀ y := by simp [cosetThreeSet, α]
      rwa [hα2_eq x₀, mul_one] at h0
    exact four_in_cosetThree a₀ 1 x₀ y (α x₀ * y) (α y * x₀) (u₀ * y) (u₀ * α y)
      hm1 hm2 hm3 hm4 hyS₁₂
      (fun heq => hαx₀_ne_u₀ (mul_right_cancel heq))
      hyS₁₄ hyS₂₃ hyS₂₄
      (fun heq => hyfix (mul_left_cancel heq).symm)

private lemma full_coset_q1 {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hperf : commutator ↥(commutator K) = ⊤) :
    ∃ x y z : ↥(commutator K), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      4 ≤ (cosetThreeSet a₀ x y z).card := by
  by_cases hinner : ∃ g : ↥(commutator K), ∀ u : ↥(commutator K), conjAutComm a₀ u = g * u * g⁻¹
  · rcases hinner with ⟨g, hg⟩
    exact full_coset_q1_inner a₀ hm7 hperf g hg
  · push Not at hinner
    have htw_lt : ∀ c : ↥(commutator K), twAutSub (conjAutComm a₀) c < ⊤ := fun c => by
      rw [lt_top_iff_ne_top]
      intro htop
      rcases hinner c with ⟨u, hu⟩
      have huc : u ∈ twAutSub (conjAutComm a₀) c := by rw [htop]; trivial
      exact hu huc
    by_cases hfixZ : twAutSub (conjAutComm a₀) 1 ≤ Subgroup.center ↥(commutator K)
    · exact full_coset_q1_fix_le_center a₀ hm7 hperf htw_lt hfixZ
    · exact full_coset_q1_fix_not_center a₀ hm7 hperf htw_lt hfixZ

/-- The `m = 4` case of `full_coset_impossible`. -/
private lemma full_coset_m4 {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm4 : Fintype.card ↥(commutator K) = 4)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  have hQ4_or : (∃ x y : ↥M, x * y ≠ y * x) → False := fun ⟨x, y, hxy⟩ => by
    by_cases hcyc : IsCyclic ↥M
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥M)
      rcases hg x with ⟨ix, rfl⟩
      rcases hg y with ⟨iy, rfl⟩
      exact hxy (by rw [← zpow_add, add_comm ix iy, zpow_add])
    · have hord2 : ∀ z : ↥M, z ^ 2 = 1 := fun z => by
        have hd : orderOf z ∣ 4 := by rw [← hm4]; exact orderOf_dvd_card
        have hne4 : orderOf z ≠ 4 := fun h => hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
          ⟨z, by rw [Nat.card_eq_fintype_card]; exact h.trans hm4.symm⟩)
        have hle := Nat.le_of_dvd (by norm_num) hd
        have h0 : orderOf z ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
        have h3 : orderOf z ≠ 3 := fun h => by rw [h] at hd; norm_num at hd
        have hcas : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 4 := by omega
        rcases hcas with ho | ho | ho
        · rw [orderOf_eq_one_iff.mp ho, one_pow]
        · rw [← ho, pow_orderOf_eq_one]
        · exact absurd ho hne4
      have hinv : ∀ z : ↥M, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by simpa [sq] using hord2 z)
      exact hxy (by calc x * y = (x * y)⁻¹ := (hinv _).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
        _ = y * x := by rw [hinv x, hinv y])
  have hcommM : ∀ x y : ↥M, x * y = y * x := by
    by_contra h; push Not at h; exact hQ4_or h
  have hcomm_bot : commutator ↥M = ⊥ := by
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup ↥M), ⊤⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    rintro a - b -
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcommM a b
  have hπ_inj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp (by rw [QuotientGroup.ker_mk', hcomm_bot])
  have hπ_bij : Function.Bijective π := ⟨hπ_inj, QuotientGroup.mk'_surjective _⟩
  have hq4 : Fintype.card Q = 4 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective π hπ_bij), Nat.card_eq_fintype_card, hm4]
  by_cases hcyc : IsCyclic Q
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
    have hord : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hq4]
    let j := g ^ 2
    have hj1 : j ≠ 1 := fun h => by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hj2 : j ^ 2 = 1 := by simp [j, ← pow_mul, ← hord, pow_orderOf_eq_one]
    have huniq : ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = j := fun x hx => by
      rcases hg x with ⟨k, rfl⟩
      have hd : (4 : ℤ) ∣ 2 * k := by
        have hd' : (orderOf g : ℤ) ∣ 2 * k :=
          orderOf_dvd_iff_zpow_eq_one.mpr (by rw [mul_comm, zpow_mul]; simpa using hx)
        rwa [hord] at hd'
      have hkm : k % 4 = 0 ∨ k % 4 = 2 := by omega
      have hg4 : g ^ (4 : ℤ) = 1 := by
        have : g ^ 4 = 1 := by rw [← hord, pow_orderOf_eq_one]
        exact_mod_cast this
      have heq : g ^ k = g ^ (k % 4) := by
        have hmod : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
        conv_lhs => rw [hmod, zpow_add, zpow_mul, hg4, one_zpow, one_mul]
      rcases hkm with hk0 | hk2
      · left; dsimp only; rw [heq, hk0, zpow_zero]
      · right; dsimp only; rw [heq, hk2]; exact zpow_ofNat g 2
    exact no_bijective_conj_div_of_unique_involution hQ_comm ⟨j, hj1, hj2, huniq⟩ αQ hsurjQ
  · have hord2 : ∀ z : Q, z ^ 2 = 1 := fun z => by
      have hd : orderOf z ∣ 4 := by rw [← hq4]; exact orderOf_dvd_card
      have hne4 : orderOf z ≠ 4 := fun h => hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
        ⟨z, by rw [Nat.card_eq_fintype_card]; exact h.trans hq4.symm⟩)
      have hle := Nat.le_of_dvd (by norm_num) hd
      have h0 : orderOf z ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
      have h3 : orderOf z ≠ 3 := fun h => by rw [h] at hd; norm_num at hd
      have hcas : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 4 := by omega
      rcases hcas with ho | ho | ho
      · rw [orderOf_eq_one_iff.mp ho, one_pow]
      · rw [← ho, pow_orderOf_eq_one]
      · exact absurd ho hne4
    have hinvQ : ∀ z : Q, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by simpa [sq] using hord2 z)
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq4]; omega :
      0 < (Finset.univ.erase (1 : Q)).card) with ⟨e₁, he₁⟩
    have he₁1 : e₁ ≠ 1 := (Finset.mem_erase.mp he₁).1
    let e₂ : Q := αQ e₁
    let e₃ : Q := e₁ * e₂
    have he₂1 : e₂ ≠ 1 := fun h => he₁1 (αQ.injective (h.trans (map_one αQ).symm))
    have he₁₂ : e₁ ≠ e₂ := fun h => he₁1 (hfixQ e₁ h.symm)
    have he₃1 : e₃ ≠ 1 := fun h => he₁₂ (by
      have h' : e₁ = e₂⁻¹ := eq_inv_of_mul_eq_one_left h
      rwa [hinvQ e₂] at h')
    have he₃_e₁ : e₃ ≠ e₁ := fun h => he₂1 (mul_left_cancel (a := e₁) (by simpa [e₃] using h))
    have he₃_e₂ : e₃ ≠ e₂ := fun h => he₁1 (mul_right_cancel (b := e₂) (by simpa [e₃] using h))
    have hQuniv : ({1, e₁, e₂, e₃} : Finset Q) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_univ, hq4, Finset.card_insert_of_notMem (by simp [he₁1.symm, he₂1.symm, he₃1.symm]),
          Finset.card_insert_of_notMem (by simp [he₁₂, he₃_e₁.symm]), Finset.card_pair he₃_e₂.symm])
    have hαe₂ : αQ e₂ = e₃ := by
      have hmem : αQ e₂ ∈ ({1, e₁, e₂, e₃} : Finset Q) := hQuniv ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exfalso; exact he₂1 (αQ.injective (h.trans (map_one αQ).symm))
      · exfalso
        have hfix3 : αQ e₃ = e₃ := by
          dsimp [e₃]; rw [map_mul, show αQ e₁ = e₂ from rfl, h, hQ_comm e₂ e₁]
        exact he₃1 (hfixQ e₃ hfix3)
      · exfalso; exact he₂1 (hfixQ e₂ h)
      · exact h
    have hαe₃ : αQ e₃ = e₁ := by
      dsimp [e₃]; rw [map_mul, hαe₂]; dsimp [e₂, e₃]
      calc e₂ * (e₁ * e₂) = (e₁ * e₂) * e₂ := hQ_comm e₂ (e₁ * e₂)
        _ = e₁ * (e₂ * e₂) := mul_assoc _ _ _
        _ = e₁ := by rw [show e₂ * e₂ = 1 from by simpa [sq] using hord2 e₂, mul_one]
    obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk'_surjective _ e₁
    obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective _ e₂
    obtain ⟨x₃, hx₃⟩ := QuotientGroup.mk'_surjective _ e₃
    have hx₁₂ : x₁ ≠ x₂ := fun h => he₁₂ (by rw [← hx₁, ← hx₂, h])
    have hx₁₃ : x₁ ≠ x₃ := fun h => he₃_e₁ (by rw [← hx₃, ← hx₁, h])
    have hx₂₃ : x₂ ≠ x₃ := fun h => he₃_e₂ (by rw [← hx₃, ← hx₂, h])
    have h4_im : 4 ≤ ((cosetThreeSet a₀ x₁ x₂ x₃).image π).card := by
      have hsub : ({1, e₁, e₂, e₃} : Finset Q) ⊆ (cosetThreeSet a₀ x₁ x₂ x₃).image π := by
        intro q hq
        have hπ_α : ∀ u : ↥M, π (α u) = αQ (π u) := fun u => rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hq | hq | hq | hq
        · refine Finset.mem_image.mpr ⟨α (α x₁) * α x₃ * x₂, by simp [cosetThreeSet, α], ?_⟩
          rw [hq, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₁, hx₃, hx₂, show αQ e₁ = e₂ from rfl, hαe₂, hαe₃]
          calc e₃ * e₁ * e₂ = e₃ * (e₁ * e₂) := mul_assoc _ _ _
            _ = e₃ * e₃ := rfl
            _ = 1 := by simpa [sq] using hord2 e₃
        · refine Finset.mem_image.mpr ⟨α (α x₂) * α x₃ * x₁, by simp [cosetThreeSet, α], ?_⟩
          rw [hq, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₂, hx₃, hx₁, hαe₂, hαe₃]
          rw [show e₁ * e₁ = 1 from by simpa [sq] using hord2 e₁, one_mul]
        · refine Finset.mem_image.mpr ⟨α (α x₃) * α x₁ * x₂, by simp [cosetThreeSet, α], ?_⟩
          rw [hq, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₃, hx₁, hx₂, hαe₃, show αQ e₁ = e₂ from rfl]
          rw [show e₂ * e₂ = 1 from by simpa [sq] using hord2 e₂, one_mul]
        · refine Finset.mem_image.mpr ⟨α (α x₁) * α x₂ * x₃, by simp [cosetThreeSet, α], ?_⟩
          rw [hq, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₁, hx₂, hx₃, show αQ e₁ = e₂ from rfl, hαe₂]
          rw [show e₃ * e₃ = 1 from by simpa [sq] using hord2 e₃, one_mul]
      calc 4 = ({1, e₁, e₂, e₃} : Finset Q).card := by
            rw [Finset.card_insert_of_notMem (by simp [he₁1.symm, he₂1.symm, he₃1.symm]),
              Finset.card_insert_of_notMem (by simp [he₁₂, he₃_e₁.symm]), Finset.card_pair he₃_e₂.symm]
        _ ≤ ((cosetThreeSet a₀ x₁ x₂ x₃).image π).card := Finset.card_le_card hsub
    have h4_coset := h4_im.trans Finset.card_image_le
    have hle_dps := h4_coset.trans (cosetThreeSet_card_le_distinctProdSet a₀ x₁ x₂ x₃ hx₁₂ hx₁₃ hx₂₃)
    have hsub_dps : ({x₁, x₂, x₃} : Finset ↥M).image (fun u => a₀ * u.1) ⊆
        (Finset.univ : Finset ↥M).image (fun u => a₀ * u.1) :=
      Finset.image_subset_image (Finset.subset_univ _)
    have hle_all := hle_dps.trans (Finset.card_le_card (distinctProdSet_mono (r := 3) hsub_dps))
    have h3 : Fintype.card ↥(commutator K) - 1 = 3 := by omega
    rw [h3] at hX_le
    dsimp only [M] at hle_all
    omega

/-- `m = 5` (`M ≅ C₅`, `α(g) = g^r` with `r ∈ {2, 3, 4}`): five explicit distinct `4`-tuples in
`{0..4}` realize all five residues `r^3 a + r^2 b + r c + d (mod 5)` inside `Π₄(a₀M)`. -/
private lemma full_coset_m5 {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm5 : Fintype.card ↥(commutator K) = 5)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : IsCyclic ↥M := isCyclic_of_prime_card (α := ↥M) (p := 5) (by rw [Nat.card_eq_fintype_card]; exact hm5)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥M)
  have hord : orderOf g = 5 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hm5]
  have hg_pow_inj : ∀ i j : ℕ, i < 5 → j < 5 → g ^ i = g ^ j → i = j := fun i j hi hj heq => by
    rcases le_total j i with hji | hij
    · have hdiff1 : g ^ (i - j) = 1 := mul_right_cancel (b := g ^ j) (by
        rw [← pow_add, Nat.sub_add_cancel hji, heq, one_mul])
      have h5d : 5 ∣ i - j := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hdiff1
      obtain ⟨k, hk⟩ := h5d
      omega
    · have hdiff1 : g ^ (j - i) = 1 := mul_right_cancel (b := g ^ i) (by
        rw [← pow_add, Nat.sub_add_cancel hij, ← heq, one_mul])
      have h5d : 5 ∣ j - i := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hdiff1
      obtain ⟨k, hk⟩ := h5d
      omega
  have hcomm_M : ∀ x y : ↥M, x * y = y * x := fun x y => by
    rcases hg x with ⟨ix, rfl⟩
    rcases hg y with ⟨iy, rfl⟩
    rw [← zpow_add, add_comm ix iy, zpow_add]
  have htriv_M : commutator ↥M = ⊥ := by
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup ↥M), ⊤⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    rintro a - b -
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hcomm_M a b
  have hπ_inj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp (by rw [QuotientGroup.ker_mk', htriv_M])
  have hfix_M : ∀ u : ↥M, α u = u → u = 1 := fun u hu =>
    hπ_inj (by rw [map_one]; exact hfixQ (π u) (by change π (α u) = π u; rw [hu]))
  rcases hg (α g) with ⟨rk, hrk⟩
  have hr_ex : ∃ r : ℕ, r < 5 ∧ α g = g ^ r := by
    refine ⟨(rk % 5).toNat, by omega, ?_⟩
    rw [← hrk]
    dsimp only
    have hmod : rk = 5 * (rk / 5) + rk % 5 := (Int.mul_ediv_add_emod rk 5).symm
    conv_lhs => rw [hmod, zpow_add, zpow_mul]
    have hg5 : g ^ (5 : ℤ) = 1 := by
      have : g ^ 5 = 1 := by rw [← hord, pow_orderOf_eq_one]
      exact_mod_cast this
    rw [hg5, one_zpow, one_mul]
    have hnn : 0 ≤ rk % 5 := Int.emod_nonneg rk (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rcases hr_ex with ⟨r, hr5, hαg⟩
  have hr0 : r ≠ 0 := fun h => by
    subst h; simp only [pow_zero] at hαg
    have : g = 1 := α.injective (hαg.trans (map_one α).symm)
    rw [this, orderOf_one] at hord; omega
  have hr1 : r ≠ 1 := fun h => by
    subst h; simp only [pow_one] at hαg
    have := hfix_M g hαg
    rw [this, orderOf_one] at hord; omega
  have hα_pow : ∀ (k n : ℕ), (α^[k]) (g ^ n) = g ^ (r ^ k * n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ihk =>
      intro n
      rw [Function.iterate_succ_apply', ihk n, map_pow, hαg, ← pow_mul]
      congr 1; rw [pow_succ']; ring
  have hprod4 : ∀ a b c d : ℕ, a < 5 → b < 5 → c < 5 → d < 5 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a₀ ^ 4 * (g ^ (r ^ 3 * a + r ^ 2 * b + r * c + d)).1 ∈
        distinctProdSet 4 ((Finset.univ : Finset ↥M).image (fun u => a₀ * u.1)) := by
    intro a b c d ha hb hc hd nab nac nad nbc nbd ncd
    have hneq : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → a₀ * (g ^ i).1 ≠ a₀ * (g ^ j).1 :=
      fun i j hi hj hij heq => hij (hg_pow_inj i j hi hj (Subtype.ext (mul_left_cancel heq)))
    refine mem_distinctProdSet.mpr ⟨[a₀ * (g ^ a).1, a₀ * (g ^ b).1, a₀ * (g ^ c).1, a₀ * (g ^ d).1],
      ?_, ?_, by simp, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hneq a b ha hb nab, hneq a c ha hc nac, hneq a d ha hd nad⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hneq b c hb hc nbc, hneq b d hb hd nbd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hneq c d hc hd ncd
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hprod_4 : ∀ u v w z : ↥M, a₀ * u.1 * (a₀ * v.1 * (a₀ * w.1 * (a₀ * z.1))) =
          a₀ ^ 4 * (α (α (α u)) * α (α v) * α w * z).1 := fun u v w z => by
        simp only [α, conjAutComm, MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mul,
          pow_succ, pow_zero, one_mul]
        group
      have h1 : a₀ * (g ^ a).1 * (a₀ * (g ^ b).1 * (a₀ * (g ^ c).1 * (a₀ * (g ^ d).1))) =
          a₀ ^ 4 * (α (α (α (g ^ a))) * α (α (g ^ b)) * α (g ^ c) * g ^ d).1 :=
        hprod_4 (g ^ a) (g ^ b) (g ^ c) (g ^ d)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [h1]
      change a₀ ^ 4 * ((α^[3]) (g ^ a) * (α^[2]) (g ^ b) * (α^[1]) (g ^ c) * g ^ d).1 = _
      rw [hα_pow 3 a, hα_pow 2 b, hα_pow 1 c, ← pow_add, ← pow_add, ← pow_add]
      congr 2; congr 1; ring
  have hg_mod : ∀ k : ℕ, g ^ k = g ^ (k % 5) := fun k => by
    have hg5 : g ^ 5 = 1 := by rw [← hord, pow_orderOf_eq_one]
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hg5, one_pow, one_mul]
  have hneq_all : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      a₀ ^ 4 * (g ^ i).1 ≠ a₀ ^ 4 * (g ^ j).1 := fun i j hi hj hij heq =>
    hij (hg_pow_inj i j hi hj (Subtype.ext (mul_left_cancel heq)))
  let W5 : Finset K := {a₀ ^ 4 * (g ^ 0).1, a₀ ^ 4 * (g ^ 1).1, a₀ ^ 4 * (g ^ 2).1,
    a₀ ^ 4 * (g ^ 3).1, a₀ ^ 4 * (g ^ 4).1}
  have hW5_card : W5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hneq_all 0 1 (by omega) (by omega) (by omega),
            hneq_all 0 2 (by omega) (by omega) (by omega),
            hneq_all 0 3 (by omega) (by omega) (by omega),
            hneq_all 0 4 (by omega) (by omega) (by omega)⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hneq_all 1 2 (by omega) (by omega) (by omega),
            hneq_all 1 3 (by omega) (by omega) (by omega),
            hneq_all 1 4 (by omega) (by omega) (by omega)⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hneq_all 2 3 (by omega) (by omega) (by omega),
            hneq_all 2 4 (by omega) (by omega) (by omega)⟩),
      Finset.card_pair (hneq_all 3 4 (by omega) (by omega) (by omega))]
  have hW5_sub : W5 ⊆ distinctProdSet 4 ((Finset.univ : Finset ↥M).image (fun u => a₀ * u.1)) := by
    have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have check_tuple : ∀ (t : ℕ) (a b c d : ℕ), t < 5 → a < 5 → b < 5 → c < 5 → d < 5 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (r ^ 3 * a + r ^ 2 * b + r * c + d) % 5 = t →
        a₀ ^ 4 * (g ^ t).1 ∈ distinctProdSet 4 ((Finset.univ : Finset ↥M).image (fun u => a₀ * u.1)) := by
      intro t a b c d _ ha hb hc hd nab nac nad nbc nbd ncd hmod
      have hm := hprod4 a b c d ha hb hc hd nab nac nad nbc nbd ncd
      rwa [hg_mod (r ^ 3 * a + r ^ 2 * b + r * c + d), hmod] at hm
    rcases hr_cases with rfl | rfl | rfl
    · intro w hw; simp only [W5, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact check_tuple 0 1 3 4 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 1 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 2 1 2 4 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 3 1 3 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 4 2 3 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    · intro w hw; simp only [W5, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact check_tuple 0 1 2 4 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 1 2 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 2 1 4 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 3 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 4 1 3 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    · intro w hw; simp only [W5, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact check_tuple 0 1 2 4 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 1 3 1 4 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 2 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 3 2 1 4 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      · exact check_tuple 4 1 3 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  have hle5 := Finset.card_le_card hW5_sub
  have h4 : Fintype.card ↥(commutator K) - 1 = 4 := by omega
  rw [h4] at hX_le
  dsimp only [M] at hle5
  omega

/-- `q = 4`: excludes `C₄` by `no_bijective_conj_div_of_unique_involution`, leaving `Q ≅ V₄`
with `αQ` a `3`-cycle; lifting `{e₁, e₂, e₃}` to `M` yields all four cosets in `Q`. -/
private lemma full_coset_q4 {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥(commutator K) → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hq4 : Nat.card (↥(commutator K) ⧸ commutator ↥(commutator K)) = 4)
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  have hq4' : Fintype.card Q = 4 := by rw [← Nat.card_eq_fintype_card]; exact hq4
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  by_cases hcyc : IsCyclic Q
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
    have hord : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hq4']
    let j := g ^ 2
    have hj1 : j ≠ 1 := fun h => by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hj2 : j ^ 2 = 1 := by simp [j, ← pow_mul, ← hord, pow_orderOf_eq_one]
    have huniq : ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = j := fun x hx => by
      rcases hg x with ⟨k, rfl⟩
      have hd : (4 : ℤ) ∣ 2 * k := by
        have hd' : (orderOf g : ℤ) ∣ 2 * k :=
          orderOf_dvd_iff_zpow_eq_one.mpr (by rw [mul_comm, zpow_mul]; simpa using hx)
        rwa [hord] at hd'
      have hkm : k % 4 = 0 ∨ k % 4 = 2 := by omega
      have hg4 : g ^ (4 : ℤ) = 1 := by
        have : g ^ 4 = 1 := by rw [← hord, pow_orderOf_eq_one]
        exact_mod_cast this
      have heq : g ^ k = g ^ (k % 4) := by
        have hmod : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
        conv_lhs => rw [hmod, zpow_add, zpow_mul, hg4, one_zpow, one_mul]
      rcases hkm with hk0 | hk2
      · left; dsimp only; rw [heq, hk0, zpow_zero]
      · right; dsimp only; rw [heq, hk2]; exact zpow_ofNat g 2
    exact no_bijective_conj_div_of_unique_involution hQ_comm ⟨j, hj1, hj2, huniq⟩ αQ hsurjQ
  · have hord2 : ∀ z : Q, z ^ 2 = 1 := fun z => by
      have hd : orderOf z ∣ 4 := by rw [← hq4']; exact orderOf_dvd_card
      have hne4 : orderOf z ≠ 4 := fun h => hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
        ⟨z, by rw [Nat.card_eq_fintype_card]; exact h.trans hq4'.symm⟩)
      have hle := Nat.le_of_dvd (by norm_num) hd
      have h0 : orderOf z ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
      have h3 : orderOf z ≠ 3 := fun h => by rw [h] at hd; norm_num at hd
      have hcas : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 4 := by omega
      rcases hcas with ho | ho | ho
      · rw [orderOf_eq_one_iff.mp ho, one_pow]
      · rw [← ho, pow_orderOf_eq_one]
      · exact absurd ho hne4
    have hinvQ : ∀ z : Q, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by simpa [sq] using hord2 z)
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq4']; omega :
      0 < (Finset.univ.erase (1 : Q)).card) with ⟨e₁, he₁⟩
    have he₁1 : e₁ ≠ 1 := (Finset.mem_erase.mp he₁).1
    let e₂ : Q := αQ e₁
    let e₃ : Q := e₁ * e₂
    have he₂1 : e₂ ≠ 1 := fun h => he₁1 (αQ.injective (h.trans (map_one αQ).symm))
    have he₁₂ : e₁ ≠ e₂ := fun h => he₁1 (hfixQ e₁ h.symm)
    have he₃1 : e₃ ≠ 1 := fun h => he₁₂ (by
      have h' : e₁ = e₂⁻¹ := eq_inv_of_mul_eq_one_left h
      rwa [hinvQ e₂] at h')
    have he₃_e₁ : e₃ ≠ e₁ := fun h => he₂1 (mul_left_cancel (a := e₁) (by simpa [e₃] using h))
    have he₃_e₂ : e₃ ≠ e₂ := fun h => he₁1 (mul_right_cancel (b := e₂) (by simpa [e₃] using h))
    have hQuniv : ({1, e₁, e₂, e₃} : Finset Q) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_univ, hq4', Finset.card_insert_of_notMem (by simp [he₁1.symm, he₂1.symm, he₃1.symm]),
          Finset.card_insert_of_notMem (by simp [he₁₂, he₃_e₁.symm]), Finset.card_pair he₃_e₂.symm])
    have hαe₂ : αQ e₂ = e₃ := by
      have hmem : αQ e₂ ∈ ({1, e₁, e₂, e₃} : Finset Q) := hQuniv ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exfalso; exact he₂1 (αQ.injective (h.trans (map_one αQ).symm))
      · exfalso
        have hfix3 : αQ e₃ = e₃ := by
          dsimp [e₃]; rw [map_mul, show αQ e₁ = e₂ from rfl, h, hQ_comm e₂ e₁]
        exact he₃1 (hfixQ e₃ hfix3)
      · exfalso; exact he₂1 (hfixQ e₂ h)
      · exact h
    have hαe₃ : αQ e₃ = e₁ := by
      dsimp [e₃]; rw [map_mul, hαe₂]; dsimp [e₂, e₃]
      calc e₂ * (e₁ * e₂) = (e₁ * e₂) * e₂ := hQ_comm e₂ (e₁ * e₂)
        _ = e₁ * (e₂ * e₂) := mul_assoc _ _ _
        _ = e₁ := by rw [show e₂ * e₂ = 1 from by simpa [sq] using hord2 e₂, mul_one]
    obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk'_surjective _ e₁
    obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective _ e₂
    obtain ⟨x₃, hx₃⟩ := QuotientGroup.mk'_surjective _ e₃
    have hx₁₂ : x₁ ≠ x₂ := fun h => he₁₂ (by rw [← hx₁, ← hx₂, h])
    have hx₁₃ : x₁ ≠ x₃ := fun h => he₃_e₁ (by rw [← hx₃, ← hx₁, h])
    have hx₂₃ : x₂ ≠ x₃ := fun h => he₃_e₂ (by rw [← hx₃, ← hx₂, h])
    have h4_im : 4 ≤ ((cosetThreeSet a₀ x₁ x₂ x₃).image π).card := by
      have hsub : ({1, e₁, e₂, e₃} : Finset Q) ⊆ (cosetThreeSet a₀ x₁ x₂ x₃).image π := by
        intro w hw
        have hπ_α : ∀ u : ↥M, π (α u) = αQ (π u) := fun u => rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw | hw
        · refine Finset.mem_image.mpr ⟨α (α x₁) * α x₃ * x₂, by simp [cosetThreeSet, α], ?_⟩
          rw [hw, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₁, hx₃, hx₂, show αQ e₁ = e₂ from rfl, hαe₂, hαe₃]
          calc e₃ * e₁ * e₂ = e₃ * (e₁ * e₂) := mul_assoc _ _ _
            _ = e₃ * e₃ := rfl
            _ = 1 := by simpa [sq] using hord2 e₃
        · refine Finset.mem_image.mpr ⟨α (α x₂) * α x₃ * x₁, by simp [cosetThreeSet, α], ?_⟩
          rw [hw, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₂, hx₃, hx₁, hαe₂, hαe₃]
          rw [show e₁ * e₁ = 1 from by simpa [sq] using hord2 e₁, one_mul]
        · refine Finset.mem_image.mpr ⟨α (α x₃) * α x₁ * x₂, by simp [cosetThreeSet, α], ?_⟩
          rw [hw, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₃, hx₁, hx₂, hαe₃, show αQ e₁ = e₂ from rfl]
          rw [show e₂ * e₂ = 1 from by simpa [sq] using hord2 e₂, one_mul]
        · refine Finset.mem_image.mpr ⟨α (α x₁) * α x₂ * x₃, by simp [cosetThreeSet, α], ?_⟩
          rw [hw, map_mul, map_mul, hπ_α, hπ_α, hπ_α, hx₁, hx₂, hx₃, show αQ e₁ = e₂ from rfl, hαe₂]
          rw [show e₃ * e₃ = 1 from by simpa [sq] using hord2 e₃, one_mul]
      calc 4 = ({1, e₁, e₂, e₃} : Finset Q).card := by
            rw [Finset.card_insert_of_notMem (by simp [he₁1.symm, he₂1.symm, he₃1.symm]),
              Finset.card_insert_of_notMem (by simp [he₁₂, he₃_e₁.symm]), Finset.card_pair he₃_e₂.symm]
        _ ≤ ((cosetThreeSet a₀ x₁ x₂ x₃).image π).card := Finset.card_le_card hsub
    exact coset_pigeonhole_of_three a₀ hm7 hIH hX_le x₁ x₂ x₃ hx₁₂ hx₁₃ hx₂₃ (h4_im.trans Finset.card_image_le)

/-- `q = 3`: avoiding `4` distinct products in `Π₃(a₀{1, y, z})` for lifts `π y = g, π z = g²`
forces `α²(y) * z = α²(z) * y`, which makes `H = [M, M]` central and `M` abelian (`|M| = 3 < 7`). -/
private lemma full_coset_q3 {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥(commutator K) → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hq3 : Nat.card (↥(commutator K) ⧸ commutator ↥(commutator K)) = 3)
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  have hq3' : Fintype.card Q = 3 := by rw [← Nat.card_eq_fintype_card]; exact hq3
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcyc : IsCyclic Q := isCyclic_of_prime_card (α := Q) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hq3')
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hord : orderOf g = 3 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hq3']
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have hg3 : g ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hg2_ne1 : g ^ 2 ≠ 1 := fun h => by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hg2_neg : g ^ 2 ≠ g := fun h => hg1 (mul_right_cancel (b := g) (by simpa [sq] using h))
  have hQ_all : ∀ u : Q, u = 1 ∨ u = g ∨ u = g ^ 2 := fun u => by
    have hsub : ({1, g, g ^ 2} : Finset Q) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [Finset.card_univ, hq3', Finset.card_insert_of_notMem (by simp [hg1.symm, hg2_ne1.symm]),
          Finset.card_pair hg2_neg.symm])
    have hu : u ∈ ({1, g, g ^ 2} : Finset Q) := hsub ▸ Finset.mem_univ u
    simpa using hu
  have hαg : αQ g = g ^ 2 := by
    rcases hQ_all (αQ g) with h | h | h
    · exfalso; exact hg1 (αQ.injective (h.trans (map_one αQ).symm))
    · exfalso; exact hg1 (hfixQ g h)
    · exact h
  have hαg2 : αQ (g ^ 2) = g := by
    rw [map_pow, hαg, ← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by norm_num, pow_add, hg3, one_mul, pow_one]
  have hcoll : ∀ y z : ↥M, π y = g → π z = g ^ 2 → α (α y) * z = α (α z) * y := by
    intro y z hy hz
    by_contra hne
    have hy1 : y ≠ 1 := fun h => hg1 (by rw [← hy, h, map_one])
    have hz1 : z ≠ 1 := fun h => hg2_ne1 (by rw [← hz, h, map_one])
    have hyz : y ≠ z := fun h => hg2_neg (by rw [← hz, ← hy, h])
    have hπ_α : ∀ u : ↥M, π (α u) = αQ (π u) := fun u => rfl
    have hp1 : π (α y * z) = g := by
      rw [map_mul, hπ_α, hy, hz, hαg, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hg3, one_mul, pow_one]
    have hp2 : π (α z * y) = g ^ 2 := by
      rw [map_mul, hπ_α, hz, hy, hαg2, ← sq]
    have hp3 : π (α (α y) * z) = 1 := by
      rw [map_mul, hπ_α, hπ_α, hy, hz, hαg, hαg2, ← pow_succ', hg3]
    have hp4 : π (α (α z) * y) = 1 := by
      rw [map_mul, hπ_α, hπ_α, hz, hy, hαg2, hαg, ← pow_succ, hg3]
    have hmem1 : α y * z ∈ cosetThreeSet a₀ 1 y z := by simp [cosetThreeSet, α]
    have hmem2 : α z * y ∈ cosetThreeSet a₀ 1 y z := by simp [cosetThreeSet, α]
    have hmem3 : α (α y) * z ∈ cosetThreeSet a₀ 1 y z := by simp [cosetThreeSet, α]
    have hmem4 : α (α z) * y ∈ cosetThreeSet a₀ 1 y z := by simp [cosetThreeSet, α]
    have hsub : ({α y * z, α z * y, α (α y) * z, α (α z) * y} : Finset ↥M) ⊆ cosetThreeSet a₀ 1 y z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have n12 : α y * z ≠ α z * y := fun heq => hg2_neg (by rw [← hp2, ← hp1, heq])
    have n13 : α y * z ≠ α (α y) * z := fun heq => hg1 (by rw [← hp1, ← hp3, heq])
    have n14 : α y * z ≠ α (α z) * y := fun heq => hg1 (by rw [← hp1, ← hp4, heq])
    have n23 : α z * y ≠ α (α y) * z := fun heq => hg2_ne1 (by rw [← hp2, ← hp3, heq])
    have n24 : α z * y ≠ α (α z) * y := fun heq => hg2_ne1 (by rw [← hp2, ← hp4, heq])
    have h4 : 4 ≤ (cosetThreeSet a₀ 1 y z).card := by
      have hcard4 : ({α y * z, α z * y, α (α y) * z, α (α z) * y} : Finset ↥M).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
          Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair hne]
      exact hcard4 ▸ Finset.card_le_card hsub
    exact coset_pigeonhole_of_three a₀ hm7 hIH hX_le 1 y z hy1.symm hz1.symm hyz h4
  obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk'_surjective _ g
  obtain ⟨z₀, hz₀⟩ := QuotientGroup.mk'_surjective _ (g ^ 2)
  let H := commutator ↥M
  have hαH : ∀ h : ↥M, h ∈ H → α (α h) ∈ H := fun h hh => by
    change h ∈ Subgroup.comap (α.trans α).toMonoidHom H
    exact comm_le_comap_aut (α.trans α) hh
  have hπ1 : ∀ u ∈ H, π u = 1 := fun u hu => (QuotientGroup.eq_one_iff u).mpr hu
  have hy_conj : ∀ y : ↥M, π y = g → ∀ h ∈ H, y * h = α (α h) * y := fun y hy h hh => by
    have hz0h : π (z₀ * h) = g ^ 2 := by rw [map_mul, hz₀, hπ1 h hh, mul_one]
    have h1 := hcoll y z₀ hy hz₀
    have h2 := hcoll y (z₀ * h) hy hz0h
    have h3 : α (α z₀) * (y * h) = α (α z₀) * (α (α h) * y) := by
      calc α (α z₀) * (y * h) = (α (α z₀) * y) * h := (mul_assoc _ _ _).symm
        _ = (α (α y) * z₀) * h := by rw [← h1]
        _ = α (α y) * (z₀ * h) := mul_assoc _ _ _
        _ = α (α (z₀ * h)) * y := h2
        _ = α (α z₀) * (α (α h) * y) := by rw [map_mul, map_mul, mul_assoc]
    exact mul_left_cancel h3
  have hz₀_conj : ∀ w ∈ H, α (α w) * z₀ = z₀ * w := fun w hw => by
    have hy0w : π (y₀ * w) = g := by rw [map_mul, hy₀, hπ1 w hw, mul_one]
    have h1 := hcoll y₀ z₀ hy₀ hz₀
    have h2 := hcoll (y₀ * w) z₀ hy0w hz₀
    have h3 : α (α y₀) * (α (α w) * z₀) = α (α y₀) * (z₀ * w) := by
      calc α (α y₀) * (α (α w) * z₀) = α (α (y₀ * w)) * z₀ := by rw [map_mul, map_mul, mul_assoc]
        _ = α (α z₀) * (y₀ * w) := h2
        _ = (α (α z₀) * y₀) * w := (mul_assoc _ _ _).symm
        _ = (α (α y₀) * z₀) * w := by rw [← h1]
        _ = α (α y₀) * (z₀ * w) := mul_assoc _ _ _
    exact mul_left_cancel h3
  have hH_comm : ∀ w₁ ∈ H, ∀ w₂ ∈ H, w₁ * w₂ = w₂ * w₁ := fun w₁ hw₁ w₂ hw₂ => by
    have hy0w₁ : π (y₀ * w₁) = g := by rw [map_mul, hy₀, hπ1 w₁ hw₁, mul_one]
    have h1 := hy_conj y₀ hy₀ w₂ hw₂
    have h2 := hy_conj (y₀ * w₁) hy0w₁ w₂ hw₂
    have h3 : y₀ * (w₁ * w₂) = y₀ * (w₂ * w₁) := by
      calc y₀ * (w₁ * w₂) = (y₀ * w₁) * w₂ := (mul_assoc _ _ _).symm
        _ = α (α w₂) * (y₀ * w₁) := h2
        _ = (α (α w₂) * y₀) * w₁ := (mul_assoc _ _ _).symm
        _ = (y₀ * w₂) * w₁ := by rw [← h1]
        _ = y₀ * (w₂ * w₁) := mul_assoc _ _ _
    exact mul_left_cancel h3
  have hα2_H : ∀ h ∈ H, α (α h) = h := fun h hh => by
    have hy2z : π (z₀⁻¹ * y₀ ^ 2) = 1 := by
      rw [map_mul, map_inv, map_pow, hy₀, hz₀, inv_mul_cancel]
    have hh₀ : z₀⁻¹ * y₀ ^ 2 ∈ H := (QuotientGroup.eq_one_iff _).mp hy2z
    set h₀ := z₀⁻¹ * y₀ ^ 2
    have hy0_sq : y₀ ^ 2 = z₀ * h₀ := by dsimp [h₀]; group
    have hLHS : y₀ ^ 2 * h = α (α (α (α h))) * y₀ ^ 2 := by
      have hα2h : α (α h) ∈ H := hαH h hh
      calc y₀ ^ 2 * h = y₀ * (y₀ * h) := by rw [sq, mul_assoc]
        _ = y₀ * (α (α h) * y₀) := by rw [hy_conj y₀ hy₀ h hh]
        _ = (y₀ * α (α h)) * y₀ := (mul_assoc _ _ _).symm
        _ = (α (α (α (α h))) * y₀) * y₀ := by rw [hy_conj y₀ hy₀ (α (α h)) hα2h]
        _ = α (α (α (α h))) * y₀ ^ 2 := by rw [sq, mul_assoc]
    have hRHS : y₀ ^ 2 * h = α (α h) * y₀ ^ 2 := by
      calc y₀ ^ 2 * h = z₀ * (h₀ * h) := by rw [hy0_sq, mul_assoc]
        _ = z₀ * (h * h₀) := by rw [hH_comm h₀ hh₀ h hh]
        _ = (z₀ * h) * h₀ := (mul_assoc _ _ _).symm
        _ = (α (α h) * z₀) * h₀ := by rw [hz₀_conj h hh]
        _ = α (α h) * y₀ ^ 2 := by rw [mul_assoc, ← hy0_sq]
    have heq : α (α (α (α h))) = α (α h) := mul_right_cancel (b := y₀ ^ 2) (hLHS.symm.trans hRHS)
    exact α.injective (α.injective heq)
  have hH_center : ∀ h ∈ H, ∀ u : ↥M, u * h = h * u := fun h hh u => by
    have hy0h : y₀ * h = h * y₀ := by rw [hy_conj y₀ hy₀ h hh, hα2_H h hh]
    have hz0h : z₀ * h = h * z₀ := by rw [← hz₀_conj h hh, hα2_H h hh]
    rcases hQ_all (π u) with hu | hu | hu
    · exact hH_comm u ((QuotientGroup.eq_one_iff u).mp hu) h hh
    · have hw : y₀⁻¹ * u ∈ H := (QuotientGroup.eq_one_iff _).mp (by
        change π (y₀⁻¹ * u) = 1; rw [map_mul, map_inv, hu, hy₀, inv_mul_cancel])
      have hu_eq : u = y₀ * (y₀⁻¹ * u) := by group
      rw [hu_eq, mul_assoc, hH_comm (y₀⁻¹ * u) hw h hh, ← mul_assoc, hy0h, mul_assoc]
    · have hw : z₀⁻¹ * u ∈ H := (QuotientGroup.eq_one_iff _).mp (by
        change π (z₀⁻¹ * u) = 1; rw [map_mul, map_inv, hu, hz₀, inv_mul_cancel])
      have hu_eq : u = z₀ * (z₀⁻¹ * u) := by group
      rw [hu_eq, mul_assoc, hH_comm (z₀⁻¹ * u) hw h hh, ← mul_assoc, hz0h, mul_assoc]
  have hyz_comm : y₀ * z₀ = z₀ * y₀ := by
    have hyzH : y₀ * z₀ ∈ H := (QuotientGroup.eq_one_iff _).mp (by
      change π (y₀ * z₀) = 1; rw [map_mul, hy₀, hz₀, ← pow_succ', hg3])
    have h1 := hH_center (y₀ * z₀) hyzH y₀
    calc y₀ * z₀ = y₀⁻¹ * (y₀ * (y₀ * z₀)) := by group
      _ = y₀⁻¹ * ((y₀ * z₀) * y₀) := by rw [← h1]
      _ = z₀ * y₀ := by group
  have hM_comm : ∀ u v : ↥M, u * v = v * u := fun u v => by
    have hdecomp : ∀ x : ↥M, (∃ h ∈ H, x = h) ∨ (∃ h ∈ H, x = y₀ * h) ∨ (∃ h ∈ H, x = z₀ * h) := fun x => by
      rcases hQ_all (π x) with hx | hx | hx
      · left; exact ⟨x, (QuotientGroup.eq_one_iff x).mp hx, rfl⟩
      · right; left; exact ⟨y₀⁻¹ * x, (QuotientGroup.eq_one_iff _).mp (by
          change π (y₀⁻¹ * x) = 1; rw [map_mul, map_inv, hx, hy₀, inv_mul_cancel]), by group⟩
      · right; right; exact ⟨z₀⁻¹ * x, (QuotientGroup.eq_one_iff _).mp (by
          change π (z₀⁻¹ * x) = 1; rw [map_mul, map_inv, hx, hz₀, inv_mul_cancel]), by group⟩
    rcases hdecomp u with ⟨h₁, hh₁, hu_eq⟩ | ⟨h₁, hh₁, hu_eq⟩ | ⟨h₁, hh₁, hu_eq⟩
    · rw [hu_eq]; exact (hH_center h₁ hh₁ v).symm
    · rcases hdecomp v with ⟨h₂, hh₂, hv_eq⟩ | ⟨h₂, hh₂, hv_eq⟩ | ⟨h₂, hh₂, hv_eq⟩
      · rw [hv_eq]; exact hH_center h₂ hh₂ u
      · rw [hu_eq, hv_eq]
        calc y₀ * h₁ * (y₀ * h₂) = y₀ * (h₁ * y₀) * h₂ := by group
          _ = y₀ * (y₀ * h₁) * h₂ := by rw [← hH_center h₁ hh₁ y₀]
          _ = y₀ * y₀ * (h₁ * h₂) := by group
          _ = y₀ * y₀ * (h₂ * h₁) := by rw [hH_comm h₁ hh₁ h₂ hh₂]
          _ = y₀ * (y₀ * h₂) * h₁ := by group
          _ = y₀ * (h₂ * y₀) * h₁ := by rw [hH_center h₂ hh₂ y₀]
          _ = y₀ * h₂ * (y₀ * h₁) := by group
      · rw [hu_eq, hv_eq]
        calc y₀ * h₁ * (z₀ * h₂) = y₀ * (h₁ * z₀) * h₂ := by group
          _ = y₀ * (z₀ * h₁) * h₂ := by rw [← hH_center h₁ hh₁ z₀]
          _ = (y₀ * z₀) * (h₁ * h₂) := by group
          _ = (z₀ * y₀) * (h₂ * h₁) := by rw [hyz_comm, hH_comm h₁ hh₁ h₂ hh₂]
          _ = z₀ * (y₀ * h₂) * h₁ := by group
          _ = z₀ * (h₂ * y₀) * h₁ := by rw [hH_center h₂ hh₂ y₀]
          _ = z₀ * h₂ * (y₀ * h₁) := by group
    · rcases hdecomp v with ⟨h₂, hh₂, hv_eq⟩ | ⟨h₂, hh₂, hv_eq⟩ | ⟨h₂, hh₂, hv_eq⟩
      · rw [hv_eq]; exact hH_center h₂ hh₂ u
      · rw [hu_eq, hv_eq]
        calc z₀ * h₁ * (y₀ * h₂) = z₀ * (h₁ * y₀) * h₂ := by group
          _ = z₀ * (y₀ * h₁) * h₂ := by rw [← hH_center h₁ hh₁ y₀]
          _ = (z₀ * y₀) * (h₁ * h₂) := by group
          _ = (y₀ * z₀) * (h₂ * h₁) := by rw [hyz_comm, hH_comm h₁ hh₁ h₂ hh₂]
          _ = y₀ * (z₀ * h₂) * h₁ := by group
          _ = y₀ * (h₂ * z₀) * h₁ := by rw [hH_center h₂ hh₂ z₀]
          _ = y₀ * h₂ * (z₀ * h₁) := by group
      · rw [hu_eq, hv_eq]
        calc z₀ * h₁ * (z₀ * h₂) = z₀ * (h₁ * z₀) * h₂ := by group
          _ = z₀ * (z₀ * h₁) * h₂ := by rw [← hH_center h₁ hh₁ z₀]
          _ = (z₀ * z₀) * (h₁ * h₂) := by group
          _ = (z₀ * z₀) * (h₂ * h₁) := by rw [hH_comm h₁ hh₁ h₂ hh₂]
          _ = z₀ * (z₀ * h₂) * h₁ := by group
          _ = z₀ * (h₂ * z₀) * h₁ := by rw [hH_center h₂ hh₂ z₀]
          _ = z₀ * h₂ * (z₀ * h₁) := by group
  have hH_bot : H = ⊥ := by
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup ↥M), ⊤⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    rintro a - b -
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hM_comm a b
  have hπ_inj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp (by
    dsimp only [H] at hH_bot; rw [QuotientGroup.ker_mk', hH_bot])
  have hm_eq3 : Fintype.card ↥M = 3 := by
    rw [← hq3', ← Nat.card_eq_fintype_card (α := ↥M), ← Nat.card_eq_fintype_card (α := Q)]
    exact Nat.card_congr (Equiv.ofBijective π ⟨hπ_inj, QuotientGroup.mk'_surjective _⟩)
  dsimp only [M] at hm_eq3
  omega

/-- `q ≥ 5` with `αQ² ≠ id`: solves `αQ(h₁)h₁⁻¹ = αQ(g₀)αQ²(g₀)⁻¹` and `αQ(h₂)h₂⁻¹ = αQ²(g₀)g₀⁻¹`,
so lifting `g₀` and any `h₀ ∉ {1, g₀, h₁, h₂}` gives four distinct `π`-images in `Q`. -/
private lemma full_coset_q5_not_inv {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥(commutator K) → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hq5 : 5 ≤ Nat.card (↥(commutator K) ⧸ commutator ↥(commutator K)))
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1)
    (g₀ : ↥(commutator K) ⧸ commutator ↥(commutator K))
    (hg₀2 : conjAutAb a₀ (conjAutAb a₀ g₀) ≠ g₀) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  have hq5' : 5 ≤ Fintype.card Q := by rw [← Nat.card_eq_fintype_card]; exact hq5
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  have hg₀1 : g₀ ≠ 1 := fun h => hg₀2 (by simp [h])
  have hg₀_ne_α : αQ g₀ ≠ g₀ := fun h => hg₀2 (by rw [h, h])
  obtain ⟨h₁, hh₁⟩ := hsurjQ (αQ g₀ * (αQ (αQ g₀))⁻¹)
  obtain ⟨h₂, hh₂⟩ := hsurjQ (αQ (αQ g₀) * g₀⁻¹)
  let F : Finset Q := {1, g₀, h₁, h₂}
  have hF_le : F.card ≤ 4 := Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
    (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
    0 < (Finset.univ \ F).card) with ⟨h₀, hh₀⟩
  rw [Finset.mem_sdiff] at hh₀
  have hh₀F := hh₀.2
  have hh₀1 : h₀ ≠ 1 := fun h => hh₀F (by simp [F, h])
  have hh₀g₀ : h₀ ≠ g₀ := fun h => hh₀F (by simp [F, h])
  have hh₀h₁ : h₀ ≠ h₁ := fun h => hh₀F (by simp [F, h])
  have hh₀h₂ : h₀ ≠ h₂ := fun h => hh₀F (by simp [F, h])
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk'_surjective _ g₀
  obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk'_surjective _ h₀
  have hx₀1 : x₀ ≠ 1 := fun h => hg₀1 (by rw [← hx₀, h, map_one])
  have hy₀1 : y₀ ≠ 1 := fun h => hh₀1 (by rw [← hy₀, h, map_one])
  have hxy₀ : x₀ ≠ y₀ := fun h => hh₀g₀ (by rw [← hy₀, ← hx₀, h])
  have hp13 : αQ g₀ * h₀ ≠ αQ (αQ g₀) * h₀ := fun h => hg₀_ne_α (αQ.injective (mul_right_cancel h).symm)
  have hp34 : αQ (αQ g₀) * h₀ ≠ αQ (αQ g₀) * αQ h₀ := fun h => hh₀1 (hfixQ h₀ (mul_left_cancel h).symm)
  have hp12 : αQ g₀ * h₀ ≠ αQ h₀ * g₀ := fun h => hh₀g₀ (hinjQ (by
    calc αQ h₀ * h₀⁻¹ = (αQ h₀ * g₀) * g₀⁻¹ * h₀⁻¹ := by group
      _ = (αQ g₀ * h₀) * g₀⁻¹ * h₀⁻¹ := by rw [← h]
      _ = αQ g₀ * (h₀ * g₀⁻¹) * h₀⁻¹ := by group
      _ = αQ g₀ * (g₀⁻¹ * h₀) * h₀⁻¹ := by rw [hQ_comm h₀ g₀⁻¹]
      _ = αQ g₀ * g₀⁻¹ := by group))
  have hp24 : αQ h₀ * g₀ ≠ αQ (αQ g₀) * αQ h₀ := fun h => hg₀2 (mul_right_cancel (b := αQ h₀) (by
    calc αQ (αQ g₀) * αQ h₀ = αQ h₀ * g₀ := h.symm
      _ = g₀ * αQ h₀ := hQ_comm _ _))
  have hp14 : αQ g₀ * h₀ ≠ αQ (αQ g₀) * αQ h₀ := fun h => hh₀h₁ (hinjQ (by
    have he1 : αQ (αQ g₀) * αQ h₀ * h₀⁻¹ = αQ g₀ := by rw [← h, mul_assoc, mul_inv_cancel, mul_one]
    calc αQ h₀ * h₀⁻¹ = (αQ (αQ g₀))⁻¹ * (αQ (αQ g₀) * αQ h₀ * h₀⁻¹) := by group
      _ = (αQ (αQ g₀))⁻¹ * αQ g₀ := by rw [he1]
      _ = αQ g₀ * (αQ (αQ g₀))⁻¹ := hQ_comm _ _
      _ = αQ h₁ * h₁⁻¹ := hh₁.symm))
  have hp23 : αQ h₀ * g₀ ≠ αQ (αQ g₀) * h₀ := fun h => hh₀h₂ (hinjQ (by
    calc αQ h₀ * h₀⁻¹ = (αQ h₀ * g₀) * g₀⁻¹ * h₀⁻¹ := by group
      _ = (αQ (αQ g₀) * h₀) * g₀⁻¹ * h₀⁻¹ := by rw [h]
      _ = αQ (αQ g₀) * (h₀ * g₀⁻¹) * h₀⁻¹ := by group
      _ = αQ (αQ g₀) * (g₀⁻¹ * h₀) * h₀⁻¹ := by rw [hQ_comm h₀ g₀⁻¹]
      _ = αQ (αQ g₀) * g₀⁻¹ := by group
      _ = αQ h₂ * h₂⁻¹ := hh₂.symm))
  have h4_im : 4 ≤ ((cosetThreeSet a₀ 1 x₀ y₀).image π).card := by
    have hπ_α : ∀ u : ↥M, π (α u) = αQ (π u) := fun u => rfl
    have hsub : ({αQ g₀ * h₀, αQ h₀ * g₀, αQ (αQ g₀) * h₀, αQ (αQ g₀) * αQ h₀} : Finset Q) ⊆
        (cosetThreeSet a₀ 1 x₀ y₀).image π := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · refine Finset.mem_image.mpr ⟨α x₀ * y₀, by simp [cosetThreeSet, α], ?_⟩
        rw [map_mul, hπ_α, hx₀, hy₀]
      · refine Finset.mem_image.mpr ⟨α y₀ * x₀, by simp [cosetThreeSet, α], ?_⟩
        rw [map_mul, hπ_α, hx₀, hy₀]
      · refine Finset.mem_image.mpr ⟨α (α x₀) * y₀, by simp [cosetThreeSet, α], ?_⟩
        rw [map_mul, hπ_α, hπ_α, hx₀, hy₀]
      · refine Finset.mem_image.mpr ⟨α (α x₀) * α y₀, by simp [cosetThreeSet, α], ?_⟩
        rw [map_mul, hπ_α, hπ_α, hπ_α, hx₀, hy₀]
    have hcard4 : ({αQ g₀ * h₀, αQ h₀ * g₀, αQ (αQ g₀) * h₀, αQ (αQ g₀) * αQ h₀} : Finset Q).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
        Finset.card_insert_of_notMem (by simp [hp23, hp24]), Finset.card_pair hp34]
    exact hcard4 ▸ Finset.card_le_card hsub
  exact coset_pigeonhole_of_three a₀ hm7 hIH hX_le 1 x₀ y₀ hx₀1.symm hy₀1.symm hxy₀ (h4_im.trans Finset.card_image_le)

/-- `q ≥ 5` with `αQ² = id` (forcing `αQ(u) = u⁻¹` and odd `q`): either `[M, M] = ⊥` (handled by
`odd_comm_full_coset_inv_impossible`), or collision of `α²(u)v` makes `[M, M]` central and forces
`[a, b] = 1` outside `π b ∈ {π a, (π a)⁻¹}`, which propagates to all pairs since `q ≥ 5`. -/
private lemma full_coset_q5_inv {K : Type*} [Group K] [DecidableEq K]
    (a₀ : K) [Fintype ↥(commutator K)]
    (hm7 : 7 ≤ Fintype.card ↥(commutator K))
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥(commutator K) → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hsurjQ : Function.Surjective (fun q : ↥(commutator K) ⧸ commutator ↥(commutator K) => conjAutAb a₀ q * q⁻¹))
    (hq5 : 5 ≤ Nat.card (↥(commutator K) ⧸ commutator ↥(commutator K)))
    (hX_le : (distinctProdSet (Fintype.card ↥(commutator K) - 1)
      ((Finset.univ : Finset ↥(commutator K)).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥(commutator K) - 1)
    (hαQ2 : ∀ g₀ : ↥(commutator K) ⧸ commutator ↥(commutator K), conjAutAb a₀ (conjAutAb a₀ g₀) = g₀) : False := by
  classical
  let M : Subgroup K := commutator K
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  let q := Fintype.card Q
  have hq5' : 5 ≤ q := by change 5 ≤ Fintype.card Q; rw [← Nat.card_eq_fintype_card]; exact hq5
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let α : ↥M ≃* ↥M := conjAutComm a₀
  let αQ : Q ≃* Q := conjAutAb a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hinjQ : Function.Injective (fun q : Q => αQ q * q⁻¹) :=
    (Finite.injective_iff_surjective (f := (conjDivHom a₀ : Q → Q))).mpr hsurjQ
  have hfixQ : ∀ u : Q, αQ u = u → u = 1 := fun u hu =>
    hinjQ (by simp [hu] : αQ u * u⁻¹ = αQ 1 * (1 : Q)⁻¹)
  have hαQ_inv : ∀ u : Q, αQ u = u⁻¹ := fun u => by
    have hfix_prod : αQ (αQ u * u) = αQ u * u := by
      rw [map_mul, hαQ2 u, hQ_comm u (αQ u)]
    have h1 := hfixQ (αQ u * u) hfix_prod
    exact eq_inv_of_mul_eq_one_left h1
  have hodd_q : Odd q := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j, hj⟩ := exists_prime_orderOf_dvd_card 2 h2
    have hj1 : j ≠ 1 := fun h => by rw [h, orderOf_one] at hj; omega
    have hj2 : j ^ 2 = 1 := by rw [← hj, pow_orderOf_eq_one]
    have hj_inv : j⁻¹ = j := inv_eq_of_mul_eq_one_right (by simpa [sq] using hj2)
    exact hj1 (hfixQ j (by rw [hαQ_inv j, hj_inv]))
  have hsq_Q_one : ∀ u : Q, u ^ 2 = 1 → u = 1 := fun u hu => by
    have hd1 : orderOf u ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hu
    have hd2 : Odd (orderOf u) := hodd_q.of_dvd_nat orderOf_dvd_card
    have hle2 := Nat.le_of_dvd (by norm_num) hd1
    have h0 : orderOf u ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd1; omega
    have h2 : orderOf u ≠ 2 := fun h => by rw [h] at hd2; exact absurd hd2 (by decide)
    have ho1 : orderOf u = 1 := by omega
    exact orderOf_eq_one_iff.mp ho1
  have hsq_Q_inj : Function.Injective (fun u : Q => u ^ 2) := fun a b hab => by
    dsimp only at hab
    have h1 : (a * b⁻¹) ^ 2 = 1 := by
      calc (a * b⁻¹) ^ 2 = (a * b⁻¹) * (a * b⁻¹) := sq _
        _ = (a * a) * (b⁻¹ * b⁻¹) := by
            rw [mul_assoc a b⁻¹ (a * b⁻¹), ← mul_assoc b⁻¹ a b⁻¹, hQ_comm b⁻¹ a]; group
        _ = a ^ 2 * (b⁻¹) ^ 2 := by rw [sq, sq]
        _ = b ^ 2 * (b⁻¹) ^ 2 := by rw [hab]
        _ = 1 := by simp [sq]
    exact mul_inv_eq_one.mp (hsq_Q_one _ h1)
  by_cases hH_bot : commutator ↥M = ⊥
  · have hπ_inj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp (by rw [QuotientGroup.ker_mk', hH_bot])
    have hcomm_M : ∀ x y : ↥M, x * y = y * x := fun x y => hπ_inj (by rw [map_mul, map_mul, hQ_comm])
    have hm_eq_q : Fintype.card ↥M = q := by
      dsimp only [q]
      rw [← Nat.card_eq_fintype_card (α := ↥M), ← Nat.card_eq_fintype_card (α := Q)]
      exact Nat.card_congr (Equiv.ofBijective π ⟨hπ_inj, QuotientGroup.mk'_surjective _⟩)
    have hodd_m : Odd (Fintype.card ↥M) := hm_eq_q ▸ hodd_q
    have hα_inv : ∀ x : ↥M, a₀⁻¹ * x.1 * a₀ = x.1⁻¹ := fun x => by
      have hπ_α : π (α x) = π x⁻¹ := by rw [map_inv]; exact hαQ_inv (π x)
      exact congrArg Subtype.val (hπ_inj hπ_α)
    have hge := odd_comm_full_coset_inv_impossible a₀ M hcomm_M hodd_m hm7 hα_inv
    dsimp only [M] at hge
    omega
  · by_cases hex4 : ∃ x y z : ↥M, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ 4 ≤ (cosetThreeSet a₀ x y z).card
    · rcases hex4 with ⟨x, y, z, hxy, hxz, hyz, h4⟩
      exact coset_pigeonhole_of_three a₀ hm7 hIH hX_le x y z hxy hxz hyz h4
    · push Not at hex4
      have hno4 : ∀ x y z : ↥M, x ≠ y → x ≠ z → y ≠ z → (cosetThreeSet a₀ x y z).card ≤ 3 :=
        fun x y z hxy hxz hyz => Nat.lt_succ_iff.mp (hex4 x y z hxy hxz hyz)
      have hcoll_ab : ∀ a b : ↥M, π a ≠ 1 → π b ≠ 1 → π a ≠ π b → α (α a) * b = α (α b) * a := by
        intro a b ha1 hb1 hab
        by_contra hne
        have ha_ne1 : a ≠ 1 := fun h => ha1 (by simp [h])
        have hb_ne1 : b ≠ 1 := fun h => hb1 (by simp [h])
        have hab_ne : a ≠ b := fun h => hab (by rw [h])
        have hπ_α : ∀ u : ↥M, π (α u) = (π u)⁻¹ := fun u => hαQ_inv (π u)
        have hp1 : π (α a * b) = (π a)⁻¹ * π b := by rw [map_mul, hπ_α]
        have hp2 : π (α b * a) = (π b)⁻¹ * π a := by rw [map_mul, hπ_α]
        have hp3 : π (α (α a) * b) = π a * π b := by rw [map_mul, hπ_α, hπ_α, inv_inv]
        have hp4 : π (α (α b) * a) = π a * π b := by rw [map_mul, hπ_α, hπ_α, inv_inv, hQ_comm (π b)]
        have n12 : (π a)⁻¹ * π b ≠ (π b)⁻¹ * π a := fun heq => hab (hsq_Q_inj (by
          calc (π a) ^ 2 = (π a * π b) * ((π b)⁻¹ * π a) := by
                rw [mul_assoc (π a) (π b), mul_inv_cancel_left, sq]
            _ = (π a * π b) * ((π a)⁻¹ * π b) := by rw [← heq]
            _ = (π b * π a) * ((π a)⁻¹ * π b) := by rw [hQ_comm (π a) (π b)]
            _ = (π b) ^ 2 := by rw [mul_assoc (π b) (π a), mul_inv_cancel_left, sq]))
        have n13 : (π a)⁻¹ * π b ≠ π a * π b := fun heq => ha1 (hsq_Q_one (π a) (by
          have h1 : (π a)⁻¹ = π a := mul_right_cancel (b := π b) heq
          rw [sq]; nth_rw 1 [← h1]; exact inv_mul_cancel _))
        have n23 : (π b)⁻¹ * π a ≠ π a * π b := fun heq => hb1 (hsq_Q_one (π b) (by
          rw [hQ_comm (π a) (π b)] at heq
          have h1 : (π b)⁻¹ = π b := mul_right_cancel (b := π a) heq
          rw [sq]; nth_rw 1 [← h1]; exact inv_mul_cancel _))
        have hsub : ({α a * b, α b * a, α (α a) * b, α (α b) * a} : Finset ↥M) ⊆ cosetThreeSet a₀ 1 a b := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> simp [cosetThreeSet, α]
        have m12 : α a * b ≠ α b * a := fun heq => n12 (by rw [← hp1, ← hp2, heq])
        have m13 : α a * b ≠ α (α a) * b := fun heq => n13 (by rw [← hp1, ← hp3, heq])
        have m14 : α a * b ≠ α (α b) * a := fun heq => n13 (by rw [← hp1, ← hp4, heq])
        have m23 : α b * a ≠ α (α a) * b := fun heq => n23 (by rw [← hp2, ← hp3, heq])
        have m24 : α b * a ≠ α (α b) * a := fun heq => n23 (by rw [← hp2, ← hp4, heq])
        have hcard4 : ({α a * b, α b * a, α (α a) * b, α (α b) * a} : Finset ↥M).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [m12, m13, m14]),
            Finset.card_insert_of_notMem (by simp [m23, m24]), Finset.card_pair hne]
        have := (hcard4 ▸ Finset.card_le_card hsub).trans (hno4 1 a b ha_ne1.symm hb_ne1.symm hab_ne)
        omega
      let H := commutator ↥M
      have hαH : ∀ z ∈ H, α (α z) ∈ H := fun z hz => by
        change z ∈ Subgroup.comap (α.trans α).toMonoidHom H
        exact comm_le_comap_aut (α.trans α) hz
      have haz_eq : ∀ a : ↥M, π a ≠ 1 → ∀ z ∈ H, a * z * a⁻¹ = α (α z) := fun a ha1 z hz => by
        have hex_b : ∃ qb : Q, qb ≠ 1 ∧ qb ≠ π a := by
          have hlt : ({1, π a} : Finset Q).card < q := (Finset.card_le_two).trans_lt (by omega)
          rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
            0 < (Finset.univ \ ({1, π a} : Finset Q)).card) with ⟨qb, hqb⟩
          rw [Finset.mem_sdiff] at hqb
          exact ⟨qb, fun h => hqb.2 (by simp [h]), fun h => hqb.2 (by simp [h])⟩
        rcases hex_b with ⟨qb, hqb1, hqba⟩
        obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ qb
        have hb1 : π b ≠ 1 := hb ▸ hqb1
        have hab : π a ≠ π b := fun h => hqba (h ▸ hb).symm
        have hπ1 : ∀ u ∈ H, π u = 1 := fun u hu => (QuotientGroup.eq_one_iff u).mpr hu
        have hbz : π (b * z) = qb := by rw [map_mul, hb, hπ1 z hz, mul_one]
        have h1 := hcoll_ab a b ha1 hb1 hab
        have h2 := hcoll_ab a (b * z) ha1 (hbz ▸ hqb1) (hbz ▸ hqba.symm)
        have h3 : α (α b) * (a * z) = α (α b) * (α (α z) * a) := by
          calc α (α b) * (a * z) = (α (α b) * a) * z := (mul_assoc _ _ _).symm
            _ = (α (α a) * b) * z := by rw [← h1]
            _ = α (α a) * (b * z) := mul_assoc _ _ _
            _ = α (α (b * z)) * a := h2
            _ = α (α b) * (α (α z) * a) := by rw [map_mul, map_mul, mul_assoc]
        have h4 := mul_left_cancel h3
        calc a * z * a⁻¹ = (α (α z) * a) * a⁻¹ := by rw [h4]
          _ = α (α z) := by group
      have hH_center : ∀ z ∈ H, ∀ x : ↥M, x * z = z * x := fun z hz x => by
        have hz_comm_not1 : ∀ a : ↥M, π a ≠ 1 → a * z = z * a ∧ α (α z) = z := fun a ha1 => by
          have ha2_ne1 : π (a ^ 2) ≠ 1 := fun h => ha1 (hsq_Q_one (π a) (by simpa using h))
          have h1 := haz_eq a ha1 z hz
          have h2 := haz_eq (a ^ 2) ha2_ne1 z hz
          have heq : a * z * a⁻¹ = a ^ 2 * z * (a ^ 2)⁻¹ := h1.trans h2.symm
          have h3 : a * (z * a⁻¹) = a * (a * z * a⁻¹ * a⁻¹) := by
            calc a * (z * a⁻¹) = a * z * a⁻¹ := (mul_assoc _ _ _).symm
              _ = a ^ 2 * z * (a ^ 2)⁻¹ := heq
              _ = a * (a * z * a⁻¹ * a⁻¹) := by rw [sq]; group
          have h4 := mul_left_cancel h3
          have h5 : z = a * z * a⁻¹ := mul_right_cancel h4
          have haz : a * z = z * a := by calc a * z = (a * z * a⁻¹) * a := by group
            _ = z * a := by rw [← h5]
          exact ⟨haz, h1.symm.trans h5.symm⟩
        by_cases hx1 : π x = 1
        · have hneq_ex : ∃ qa : Q, qa ≠ 1 := by
            have hlt : ({1} : Finset Q).card < q := by simp; omega
            rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
              0 < (Finset.univ \ ({1} : Finset Q)).card) with ⟨qa, hqa⟩
            exact ⟨qa, fun h => (Finset.mem_sdiff.mp hqa).2 (by simp [h])⟩
          rcases hneq_ex with ⟨qa, hqa1⟩
          obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ qa
          have ha1 : π a ≠ 1 := ha ▸ hqa1
          have hxa1 : π (x * a) ≠ 1 := by rw [map_mul, hx1, one_mul]; exact ha1
          have hc1 := (hz_comm_not1 a ha1).1
          have hc2 := (hz_comm_not1 (x * a) hxa1).1
          calc x * z = (x * a) * z * a⁻¹ := by
                rw [mul_assoc x a z, hc1, ← mul_assoc x z a, mul_assoc, mul_inv_cancel, mul_one]
            _ = z * (x * a) * a⁻¹ := by rw [hc2]
            _ = z * x := by group
        · exact (hz_comm_not1 x hx1).1
      let c : ↥M → ↥M := fun x => x⁻¹ * α (α x)
      have hcH : ∀ x : ↥M, c x ∈ H := fun x => (QuotientGroup.eq_one_iff _).mp (by
        change π (x⁻¹ * α (α x)) = 1
        rw [map_mul, map_inv]; change (π x)⁻¹ * αQ (αQ (π x)) = 1; rw [hαQ2, inv_mul_cancel])
      have hα2_eq : ∀ x : ↥M, α (α x) = x * c x := fun x => by dsimp [c]; group
      have hc_inv : ∀ x : ↥M, c x⁻¹ = (c x)⁻¹ := fun x => by
        have hc_comm : x⁻¹ * (c x)⁻¹ = (c x)⁻¹ * x⁻¹ := hH_center (c x)⁻¹ (H.inv_mem (hcH x)) x⁻¹
        have h3 : x⁻¹ * c x⁻¹ = x⁻¹ * (c x)⁻¹ := by
          calc x⁻¹ * c x⁻¹ = α (α x⁻¹) := (hα2_eq x⁻¹).symm
            _ = (c x)⁻¹ * x⁻¹ := by rw [map_inv, map_inv, hα2_eq x, mul_inv_rev]
            _ = x⁻¹ * (c x)⁻¹ := hc_comm.symm
        exact mul_left_cancel h3
      have hcomm_formula : ∀ x y : ↥M, π x ≠ 1 → π y ≠ 1 → π y ≠ π x →
          ⁅x, y⁆ = c y * (c x)⁻¹ := fun x y hx1 hy1 hyx => by
        have heq := hcoll_ab x y hx1 hy1 hyx.symm
        rw [hα2_eq x, hα2_eq y] at heq
        have hcx : y * c x = c x * y := hH_center (c x) (hcH x) y
        have heq' : x * y * c x = y * x * c y := by
          calc x * y * c x = x * (y * c x) := mul_assoc _ _ _
            _ = x * (c x * y) := by rw [hcx]
            _ = (x * c x) * y := (mul_assoc _ _ _).symm
            _ = (y * c y) * x := heq
            _ = y * (c y * x) := mul_assoc _ _ _
            _ = y * (x * c y) := by rw [hH_center (c y) (hcH y) x]
            _ = y * x * c y := (mul_assoc _ _ _).symm
        calc ⁅x, y⁆ = (x * y) * x⁻¹ * y⁻¹ := commutatorElement_def x y
          _ = (x * y * c x) * (c x)⁻¹ * x⁻¹ * y⁻¹ := by group
          _ = (y * x * c y) * (c x)⁻¹ * x⁻¹ * y⁻¹ := by rw [heq']
          _ = (y * x) * ((c y * (c x)⁻¹) * (x⁻¹ * y⁻¹)) := by group
          _ = (y * x) * ((x⁻¹ * y⁻¹) * (c y * (c x)⁻¹)) := by
              rw [hH_center (c y * (c x)⁻¹) (H.mul_mem (hcH y) (H.inv_mem (hcH x))) (x⁻¹ * y⁻¹)]
          _ = c y * (c x)⁻¹ := by group
      have hc_sq : ∀ x y : ↥M, π x ≠ 1 → π y ≠ 1 → π y ≠ π x → π y ≠ (π x)⁻¹ →
          c y * c y = 1 := fun x y hx1 hy1 hyx hyxi => by
        have hx_i1 : π x⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hx1
        have h1 := hcomm_formula x y hx1 hy1 hyx
        have h2 : ⁅x⁻¹, y⁆ = c y * c x := by
          have h' := hcomm_formula x⁻¹ y hx_i1 hy1 (by rw [map_inv]; exact hyxi)
          rwa [hc_inv x, inv_inv] at h'
        have hrel : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
          have hc1 : x * ⁅x⁻¹, y⁆ = ⁅x⁻¹, y⁆ * x := hH_center _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) x
          calc ⁅x⁻¹, y⁆ = (⁅x⁻¹, y⁆ * x) * x⁻¹ := by group
            _ = (x * ⁅x⁻¹, y⁆) * x⁻¹ := by rw [← hc1]
            _ = (x * (x⁻¹ * y * (x⁻¹)⁻¹ * y⁻¹)) * x⁻¹ := by rw [commutatorElement_def]
            _ = y * x * y⁻¹ * x⁻¹ := by group
            _ = ⁅x, y⁆⁻¹ := by rw [commutatorElement_def]; group
        have hcxy : c y * c x = c x * (c y)⁻¹ := by
          calc c y * c x = ⁅x⁻¹, y⁆ := h2.symm
            _ = ⁅x, y⁆⁻¹ := hrel
            _ = (c y * (c x)⁻¹)⁻¹ := by rw [h1]
            _ = c x * (c y)⁻¹ := by rw [mul_inv_rev, inv_inv]
        have hcx_cy : c x * c y = c y * c x := hH_center (c y) (hcH y) (c x)
        have hcy_inv : c y = (c y)⁻¹ := mul_left_cancel (a := c x) (hcx_cy.trans hcxy)
        calc c y * c y = c y * (c y)⁻¹ := by rw [← hcy_inv]
          _ = 1 := mul_inv_cancel _
      have hcomm_pairs : ∀ a b : ↥M, π a ≠ 1 → π b ≠ 1 → π b ≠ π a → π b ≠ (π a)⁻¹ →
          a * b = b * a := fun a b ha1 hb1 hba hbai => by
        have h1 := hcomm_formula a b ha1 hb1 hba
        have hcb_sq : c b * c b = 1 := hc_sq a b ha1 hb1 hba hbai
        have hca_sq : c a * c a = 1 := hc_sq b a hb1 ha1 hba.symm (fun h => hbai (by rw [h, inv_inv]))
        have hsq_comm : ⁅a, b⁆ ^ 2 = 1 := by
          calc ⁅a, b⁆ ^ 2 = (c b * (c a)⁻¹) * (c b * (c a)⁻¹) := by rw [h1, sq]
            _ = (c b * c b) * ((c a)⁻¹ * (c a)⁻¹) := by
                have hc_ab_comm : (c a)⁻¹ * c b = c b * (c a)⁻¹ := hH_center (c b) (hcH b) (c a)⁻¹
                rw [mul_assoc (c b) (c a)⁻¹ (c b * (c a)⁻¹), ← mul_assoc (c a)⁻¹ (c b) (c a)⁻¹, hc_ab_comm]; group
            _ = 1 := by
                rw [hcb_sq, one_mul, ← mul_inv_rev, hca_sq, inv_one]
        have hcomm_pow : ∀ n : ℕ, ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
          intro n
          induction n with
          | zero => simp [commutatorElement_def]
          | succ n ihn =>
            have hz_ab : a * ⁅a ^ n, b⁆ = ⁅a ^ n, b⁆ * a := hH_center _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) a
            calc ⁅a ^ (n + 1), b⁆ = a * a ^ n * b * (a * a ^ n)⁻¹ * b⁻¹ := by rw [pow_succ', commutatorElement_def]
              _ = a * (a ^ n * b * (a ^ n)⁻¹ * b⁻¹) * b * a⁻¹ * b⁻¹ := by group
              _ = a * ⁅a ^ n, b⁆ * b * a⁻¹ * b⁻¹ := by rw [commutatorElement_def]
              _ = (⁅a ^ n, b⁆ * a) * b * a⁻¹ * b⁻¹ := by rw [hz_ab]
              _ = ⁅a ^ n, b⁆ * (a * b * a⁻¹ * b⁻¹) := by group
              _ = ⁅a, b⁆ ^ (n + 1) := by rw [← commutatorElement_def, ihn, pow_succ]
        have haq_Z : a ^ q ∈ H := (QuotientGroup.eq_one_iff _).mp (by
          change π (a ^ q) = 1
          rw [map_pow]; change (π a) ^ Fintype.card Q = 1; exact pow_card_eq_one)
        have hq_one : ⁅a, b⁆ ^ q = 1 := by
          rw [← hcomm_pow q, commutatorElement_eq_one_iff_mul_comm]
          exact (hH_center (a ^ q) haq_Z b).symm
        have hord_dvd : orderOf ⁅a, b⁆ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq_comm
        have hord_q : orderOf ⁅a, b⁆ ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hq_one
        have hodd_ord : Odd (orderOf ⁅a, b⁆) := hodd_q.of_dvd_nat hord_q
        have hle2 := Nat.le_of_dvd (by norm_num) hord_dvd
        have h0 : orderOf ⁅a, b⁆ ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hord_dvd; omega
        have h2 : orderOf ⁅a, b⁆ ≠ 2 := fun h => by rw [h] at hodd_ord; exact absurd hodd_ord (by decide)
        have ho1 : orderOf ⁅a, b⁆ = 1 := by omega
        exact commutatorElement_eq_one_iff_mul_comm.mp (orderOf_eq_one_iff.mp ho1)
      have hex_uv : ∃ u v : ↥M, u * v ≠ v * u := by
        by_contra hno; push Not at hno
        apply hH_bot
        rw [eq_bot_iff]
        change ⁅(⊤ : Subgroup ↥M), ⊤⁆ ≤ ⊥
        rw [Subgroup.commutator_le]
        rintro a - b -
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hno a b
      rcases hex_uv with ⟨u, v, huv⟩
      have hu1 : π u ≠ 1 := fun h => huv (hH_center u ((QuotientGroup.eq_one_iff u).mp h) v).symm
      have hv1 : π v ≠ 1 := fun h => huv (hH_center v ((QuotientGroup.eq_one_iff v).mp h) u)
      by_cases huv_out : π u ≠ π v ∧ π u ≠ (π v)⁻¹
      · exact huv (hcomm_pairs u v hu1 hv1 huv_out.1.symm (fun h => huv_out.2 (by rw [h, inv_inv])))
      · let F : Finset Q := {1, π v, (π v)⁻¹, (π u)⁻¹, π v * (π u)⁻¹, (π v)⁻¹ * (π u)⁻¹}
        have hF_le4 : F.card ≤ 4 := by
          push Not at huv_out
          by_cases heq : π u = π v
          · have hsub : F ⊆ {1, π v, (π v)⁻¹, ((π v) ^ 2)⁻¹} := fun w hw => by
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · right; right; left; rfl
              · right; right; left; rw [heq]
              · left; rw [heq, mul_inv_cancel]
              · right; right; right; rw [heq, sq, mul_inv_rev]
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1)) 1))
          · have heqi : π u = (π v)⁻¹ := huv_out heq
            have hsub : F ⊆ {1, π v, (π v)⁻¹, (π v) ^ 2} := fun w hw => by
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · right; right; left; rfl
              · right; left; rw [heqi, inv_inv]
              · right; right; right; rw [heqi, inv_inv, sq]
              · left; rw [heqi, inv_inv, inv_mul_cancel]
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1)) 1))
        rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
          0 < (Finset.univ \ F).card) with ⟨qt, hqt⟩
        rw [Finset.mem_sdiff] at hqt
        have hqtF := hqt.2
        obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective _ qt
        have ht1 : π t ≠ 1 := fun h => hqtF (by rw [← ht, h]; simp [F])
        have htv1 : π t ≠ π v := fun h => hqtF (by rw [← ht, h]; simp [F])
        have htv2 : π t ≠ (π v)⁻¹ := fun h => hqtF (by rw [← ht, h]; simp [F])
        have hut1 : π (u * t) ≠ 1 := fun h => hqtF (by
          have h1 : qt = (π u)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← ht, ← map_mul]; exact h)
          simp [F, h1])
        have hut2 : π (u * t) ≠ π v := fun h => hqtF (by
          have h1 : qt = π v * (π u)⁻¹ := by
            calc qt = π t := ht.symm
              _ = (π u)⁻¹ * (π u * π t) := by group
              _ = (π u)⁻¹ * π v := by rw [← map_mul, h]
              _ = π v * (π u)⁻¹ := hQ_comm _ _
          simp [F, h1])
        have hut3 : π (u * t) ≠ (π v)⁻¹ := fun h => hqtF (by
          have h1 : qt = (π v)⁻¹ * (π u)⁻¹ := by
            calc qt = π t := ht.symm
              _ = (π u)⁻¹ * (π u * π t) := by group
              _ = (π u)⁻¹ * (π v)⁻¹ := by rw [← map_mul, h]
              _ = (π v)⁻¹ * (π u)⁻¹ := hQ_comm _ _
          simp [F, h1])
        have htv_c := hcomm_pairs t v ht1 hv1 htv1.symm (fun h => htv2 (by rw [h, inv_inv]))
        have hutv_c := hcomm_pairs (u * t) v hut1 hv1 hut2.symm (fun h => hut3 (by rw [h, inv_inv]))
        exact huv (mul_right_cancel (b := t) (by
          calc (u * v) * t = u * (v * t) := mul_assoc _ _ _
            _ = u * (t * v) := by rw [htv_c]
            _ = (u * t) * v := (mul_assoc _ _ _).symm
            _ = v * (u * t) := hutv_c
            _ = (v * u) * t := (mul_assoc _ _ _).symm))

/-- When `K = ⟨a₀⟩ [K, K]` with `M = commutator K` finite of cardinality `m ≥ 4`, and every
smaller subset `B` satisfies `¬ IsD3Triple B → B.card ≤ (distinctProdSet (B.card - 1) B).card`,
`(distinctProdSet (m - 1) (a₀ * M)).card` cannot be `≤ m - 1`. -/
lemma full_coset_impossible {K : Type u} [Group K] [DecidableEq K]
    (a₀ : K) (M : Subgroup K) [Fintype ↥M]
    (hM_comm : M = commutator K)
    (hK_gen : ∀ u : K, ∃ r : ℤ, ∃ m ∈ M, u = a₀ ^ r * m)
    (hm_ge : 4 ≤ Fintype.card ↥M)
    (hIH : ∀ (B : Finset K), 1 ≤ B.card → B.card < Fintype.card ↥M → ¬ IsD3Triple B →
      B.card ≤ (distinctProdSet (B.card - 1) B).card) :
    ¬ (distinctProdSet (Fintype.card ↥M - 1) ((Finset.univ : Finset ↥M).image (fun m => a₀ * m.1))).card ≤
        Fintype.card ↥M - 1 := by
  classical
  subst hM_comm
  intro hX_le
  let M : Subgroup K := commutator K
  let m : ℕ := Fintype.card ↥M
  let Q := ↥M ⧸ commutator ↥M
  have : Fintype Q := Fintype.ofFinite Q
  let π : ↥M →* Q := QuotientGroup.mk' (commutator ↥M)
  let αQ : Q ≃* Q := conjAutAb a₀
  have hQ_comm : ∀ x y : Q, x * y = y * x := commutatorQuotient_mul_comm
  have hsurjQ : Function.Surjective (fun q : Q => αQ q * q⁻¹) :=
    abelianization_conj_div_surjective a₀ hK_gen
  by_cases hm4 : m = 4
  · exact full_coset_m4 a₀ hm4 hsurjQ hX_le
  by_cases hm5 : m = 5
  · exact full_coset_m5 a₀ hm5 hsurjQ hX_le
  by_cases hm6 : m = 6
  · have h2 : 2 ∣ Nat.card Q := order_six_two_dvd_abelianization hm6
    have hdvdQ : Nat.card Q ∣ m := by
      have hmul := Subgroup.card_mul_index (commutator ↥M)
      rw [Subgroup.index, Nat.card_eq_fintype_card (α := ↥M)] at hmul
      exact ⟨Nat.card ↥(commutator ↥M), by dsimp only [m]; rw [← hmul, mul_comm]⟩
    have hnot4 : ¬ 4 ∣ Nat.card Q := fun h4 => by
      have : 4 ∣ 6 := hm6 ▸ (h4.trans hdvdQ)
      omega
    rw [Nat.card_eq_fintype_card] at h2 hnot4
    exact no_bijective_conj_div_of_unique_involution hQ_comm
      (unique_involution_of_two_dvd_not_four_dvd hQ_comm h2 hnot4) αQ hsurjQ
  have hm7 : 7 ≤ m := by dsimp only [m, M] at *; omega
  let q := Nat.card Q
  have hq_pos : 0 < q := Nat.card_pos
  have hdvdQ : q ∣ m := by
    have hmul := Subgroup.card_mul_index (commutator ↥M)
    rw [Subgroup.index, Nat.card_eq_fintype_card (α := ↥M)] at hmul
    exact ⟨Nat.card ↥(commutator ↥M), by dsimp only [m, q]; rw [← hmul, mul_comm]⟩
  by_cases h2n4 : 2 ∣ q ∧ ¬ 4 ∣ q
  · dsimp only [q] at h2n4
    rw [Nat.card_eq_fintype_card] at h2n4
    exact no_bijective_conj_div_of_unique_involution hQ_comm
      (unique_involution_of_two_dvd_not_four_dvd hQ_comm h2n4.1 h2n4.2) αQ hsurjQ
  by_cases hq1 : q = 1
  · have hperf : commutator ↥M = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by
        rw [← Nat.card_eq_fintype_card]; change q ≤ 1; omega)
      have heq1 : π u = π 1 := Subsingleton.elim _ _
      rw [map_one] at heq1
      exact (QuotientGroup.eq_one_iff u).mp heq1
    rcases full_coset_q1 a₀ hm7 hperf with ⟨x, y, z, hxy, hxz, hyz, h4⟩
    exact coset_pigeonhole_of_three a₀ hm7 hIH hX_le x y z hxy hxz hyz h4
  by_cases hq4 : q = 4
  · exact full_coset_q4 a₀ hm7 hIH hsurjQ hq4 hX_le
  by_cases hq3 : q = 3
  · exact full_coset_q3 a₀ hm7 hIH hsurjQ hq3 hX_le
  have hq5 : 5 ≤ q := by
    have hq2 : q ≠ 2 := fun h => h2n4 ⟨by rw [h], by rw [h]; norm_num⟩
    have hq6 : q ≠ 6 := fun h => h2n4 ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩
    omega
  by_cases hαQ2 : ∃ g₀ : Q, αQ (αQ g₀) ≠ g₀
  · rcases hαQ2 with ⟨g₀, hg₀2⟩
    exact full_coset_q5_not_inv a₀ hm7 hIH hsurjQ hq5 hX_le g₀ hg₀2
  · push Not at hαQ2
    exact full_coset_q5_inv a₀ hm7 hIH hsurjQ hq5 hX_le hαQ2

end FullCoset

end GaoNonabelian
