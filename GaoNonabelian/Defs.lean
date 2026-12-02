import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group

/-!
# Core Definitions and Basic Lower Bounds

Notation: `sConst G` (`= d(G) + 1`) and `sPrimeConst G` (`= E(G) = s'(G)`) follow DeVos's
Open Problem Garden (#337) convention; mainstream zero-sum literature reserves `s(G)` for the
Erdős–Ginzburg–Ziv constant (length `exp(G)`), writes `D(G)` for the large Davenport constant,
and denotes Zhuang–Gao's invariant by `E(G)`.
-/

namespace GaoNonabelian

def IsProductOne {G : Type*} [Monoid G] (S : Multiset G) : Prop :=
  ∃ L : List G, (L : Multiset G) = S ∧ L.prod = 1

section BasicLemmas

variable {G : Type*} [Monoid G]

theorem isProductOne_zero : IsProductOne (0 : Multiset G) :=
  ⟨[], rfl, List.prod_nil⟩

theorem isProductOne_singleton_one : IsProductOne ({1} : Multiset G) :=
  ⟨[1], rfl, List.prod_singleton⟩

theorem isProductOne_add {S T : Multiset G} (hS : IsProductOne S) (hT : IsProductOne T) :
    IsProductOne (S + T) := by
  rcases hS with ⟨L₁, rfl, hL₁⟩
  rcases hT with ⟨L₂, rfl, hL₂⟩
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · simp
  · simp [hL₁, hL₂]

theorem isProductOne_list_sum {Ts : List (Multiset G)} (hTs : ∀ T ∈ Ts, IsProductOne T) :
    IsProductOne Ts.sum := by
  induction Ts with
  | nil => exact isProductOne_zero
  | cons T rest ih =>
    simp only [List.sum_cons]
    exact isProductOne_add (hTs T List.mem_cons_self)
      (ih fun U hU => hTs U (List.mem_cons_of_mem T hU))

theorem isProductOne_replicate_one (k : ℕ) : IsProductOne (Multiset.replicate k (1 : G)) := by
  refine ⟨List.replicate k (1 : G), ?_, ?_⟩
  · simp only [Multiset.coe_replicate]
  · simp only [List.prod_replicate, one_pow]

theorem isProductOne_replicate_card {H : Type*} [Group H] [Fintype H] (g : H) :
    IsProductOne (Multiset.replicate (Fintype.card H) g) := by
  refine ⟨List.replicate (Fintype.card H) g, ?_, ?_⟩
  · simp only [Multiset.coe_replicate]
  · simp only [List.prod_replicate, pow_card_eq_one]

theorem isProductOne_replicate_of_pow_eq_one {g : G} {k : ℕ} (hk : g ^ k = 1) :
    IsProductOne (Multiset.replicate k g) := by
  refine ⟨List.replicate k g, ?_, ?_⟩
  · simp only [Multiset.coe_replicate]
  · simp only [List.prod_replicate, hk]

private theorem list_filter_ne_one_prod [DecidableEq G] (L : List G) :
    (L.filter (· ≠ 1)).prod = L.prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a = 1
    · subst ha
      simpa using ih
    · simpa [ha] using congrArg (a * ·) ih

theorem isProductOne_filter_ne_one [DecidableEq G] {S : Multiset G} :
    IsProductOne (S.filter (· ≠ 1)) ↔ IsProductOne S := by
  constructor
  · intro h
    have hS : S.filter (· ≠ 1) + Multiset.replicate (S.count 1) (1 : G) = S := by
      ext x
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases hx : x = 1
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [← hS]
    exact isProductOne_add h (isProductOne_replicate_one _)
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.filter (· ≠ 1), ?_, ?_⟩
    · simp [Multiset.filter_coe]
    · rw [list_filter_ne_one_prod, hL]

theorem isProductOne_map_monoidHom {H : Type*} [Monoid H] (f : G →* H) {S : Multiset G}
    (hS : IsProductOne S) : IsProductOne (S.map f) := by
  rcases hS with ⟨L, rfl, hL⟩
  refine ⟨L.map f, by simp, ?_⟩
  rw [← MonoidHom.map_list_prod f L, hL, map_one]

theorem isProductOne_map_center_mul {H : Type*} [Group H] [Fintype H] {z : H}
    (hz : z ∈ Subgroup.center H) {S : Multiset H} (hcard : S.card = Fintype.card H) :
    IsProductOne (S.map (z * ·)) ↔ IsProductOne S := by
  have prod_map_center : ∀ L : List H, (L.map (z * ·)).prod = z ^ L.length * L.prod := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
      have hcomm : a * z ^ rest.length = z ^ rest.length * a :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz rest.length) a
      rw [pow_succ']
      calc
        z * a * (z ^ rest.length * rest.prod)
            = z * (a * z ^ rest.length) * rest.prod := by group
        _ = z * (z ^ rest.length * a) * rest.prod := by rw [hcomm]
        _ = (z * z ^ rest.length) * (a * rest.prod) := by group
  constructor
  · rintro ⟨L', hL', hprod⟩
    let L : List H := L'.map (z⁻¹ * ·)
    have hL_coe : (L : Multiset H) = S := by
      dsimp [L]
      rw [← Multiset.map_coe, hL', Multiset.map_map]
      simp
    have hL'_eq : L' = L.map (z * ·) := by
      dsimp [L]
      rw [List.map_map]
      simp
    have hlen : L.length = Fintype.card H := by
      rw [← hcard, ← hL_coe, Multiset.coe_card]
    have card_pow : z ^ L.length = 1 := by
      rw [hlen]
      exact pow_card_eq_one
    refine ⟨L, hL_coe, ?_⟩
    have h1 : z ^ L.length * L.prod = 1 := by
      rw [← prod_map_center L, ← hL'_eq, hprod]
    rwa [card_pow, one_mul] at h1
  · rintro ⟨L, hL_coe, hprod⟩
    have hlen : L.length = Fintype.card H := by
      rw [← hcard, ← hL_coe, Multiset.coe_card]
    have card_pow : z ^ L.length = 1 := by
      rw [hlen]
      exact pow_card_eq_one
    refine ⟨L.map (z * ·), ?_, ?_⟩
    · rw [← hL_coe, Multiset.map_coe]
    · rw [prod_map_center L, card_pow, hprod, mul_one]

end BasicLemmas

section SubsequencePredicates

variable {G : Type*} [Group G]

theorem multiset_exists_le_of_le_card {α : Type*} (S : Multiset α) {k : ℕ}
    (hk : k ≤ S.card) : ∃ T ≤ S, T.card = k := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep S
  have hk' : k ≤ L.length := by simpa using hk
  refine ⟨((L.take k : List α) : Multiset α), (List.take_sublist k L).subperm, ?_⟩
  simp only [Multiset.coe_card, List.length_take]
  omega

def HasNonemptyProductOneSubseq (S : Multiset G) : Prop :=
  ∃ T ≤ S, T ≠ 0 ∧ IsProductOne T

def HasLenProductOneSubseq (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card = k ∧ IsProductOne T

theorem hasNonemptyProductOneSubseq_mono {S₁ S₂ : Multiset G} (hle : S₁ ≤ S₂)
    (h : HasNonemptyProductOneSubseq S₁) : HasNonemptyProductOneSubseq S₂ := by
  rcases h with ⟨T, hT, hne, hp⟩
  exact ⟨T, hT.trans hle, hne, hp⟩

theorem hasLenProductOneSubseq_mono {k : ℕ} {S₁ S₂ : Multiset G} (hle : S₁ ≤ S₂)
    (h : HasLenProductOneSubseq k S₁) : HasLenProductOneSubseq k S₂ := by
  rcases h with ⟨T, hT, hc, hp⟩
  exact ⟨T, hT.trans hle, hc, hp⟩

/-- Every multiset of size at least `|G|` has a nonempty product-one submultiset (pigeonhole on
prefix products). -/
theorem exists_nonempty_productOne_of_card_ge [Fintype G] {S : Multiset G}
    (hcard : Fintype.card G ≤ S.card) : HasNonemptyProductOneSubseq S := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep S
  have hlen : Fintype.card G ≤ L.length := by simpa using hcard
  let f : Fin (L.length + 1) → G := fun i => (L.take i.val).prod
  have hlt : Fintype.card G < Fintype.card (Fin (L.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hlt_ij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt_ij) hij.symm
    exact this j i hij.symm hfeq.symm hji
  let M : List G := (L.drop i.val).take (j.val - i.val)
  have hM_sub : (M : Multiset G) ≤ (L : Multiset G) := by
    have h1 : (M : Multiset G) ≤ ((L.drop i.val : List G) : Multiset G) :=
      (List.take_sublist (j.val - i.val) (L.drop i.val)).subperm
    have h2 : ((L.drop i.val : List G) : Multiset G) ≤ (L : Multiset G) :=
      (List.drop_sublist i.val L).subperm
    exact h1.trans h2
  have hM_len : 0 < M.length := by
    dsimp [M]
    rw [List.length_take, List.length_drop]
    have hj : j.val ≤ L.length := Nat.le_of_lt_succ j.isLt
    omega
  have hM_ne : (M : Multiset G) ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    simp only [Multiset.coe_card, Multiset.card_zero] at this
    omega
  have hsplit : L.take j.val = L.take i.val ++ M := by
    dsimp [M]
    have h1 := List.take_add (l := L) (i := i.val) (j := j.val - i.val)
    have h2 : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le (le_of_lt hlt_ij)
    rwa [h2] at h1
  have hprod : M.prod = 1 := by
    have h1 : f j = f i * M.prod := by
      dsimp [f]
      rw [hsplit, List.prod_append]
    rw [← hfeq] at h1
    exact mul_left_cancel (a := f i) (by simpa using h1.symm)
  exact ⟨(M : Multiset G), hM_sub, hM_ne, ⟨M, rfl, hprod⟩⟩

/-- Every multiset of size at least `|G| * (|G| - 1) + 1` has a product-one submultiset of size `|G|`
(by pigeonhole on element counts). -/
theorem exists_len_card_productOne_of_card_ge [Fintype G] [DecidableEq G] {S : Multiset G}
    (hcard : Fintype.card G * (Fintype.card G - 1) + 1 ≤ S.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  have hsum : ∑ g : G, S.count g = S.card := by
    clear hcard
    induction S using Multiset.induction with
    | empty => simp
    | @cons a s ih =>
      have hcnt : ∑ g : G, (a ::ₘ s).count g = ∑ g : G, (s.count g + if g = a then 1 else 0) :=
        Finset.sum_congr rfl fun g _ => by rw [Multiset.count_cons]
      rw [hcnt, Finset.sum_add_distrib, ih, Multiset.card_cons]
      have h1 : (∑ x : G, if x = a then 1 else 0) = 1 := by simp
      omega
  by_contra hnone
  have hlt : ∀ g : G, S.count g ≤ Fintype.card G - 1 := by
    intro g
    by_contra hg
    have hge : Fintype.card G ≤ S.count g := by omega
    have hrep : Multiset.replicate (Fintype.card G) g ≤ S := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = g
      · subst hx
        simpa using hge
      · simp [Multiset.count_replicate, Ne.symm hx]
    exact hnone ⟨Multiset.replicate (Fintype.card G) g, hrep, by simp,
      isProductOne_replicate_card g⟩
  have hle : ∑ g : G, S.count g ≤ ∑ _g : G, (Fintype.card G - 1) :=
    Finset.sum_le_sum fun g _ => hlt g
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-- Every multiset of size at least `|G| * (k - 1) + 1` has a product-one submultiset of size `k`
when `∀ g : G, g ^ k = 1`. -/
theorem exists_len_productOne_of_pow_eq_one [Fintype G] [DecidableEq G] {k : ℕ}
    (hk : ∀ g : G, g ^ k = 1) {S : Multiset G}
    (hcard : Fintype.card G * (k - 1) + 1 ≤ S.card) :
    HasLenProductOneSubseq k S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨0, Multiset.zero_le S, rfl, isProductOne_zero⟩
  have hsum : ∑ g : G, S.count g = S.card := by
    clear hcard
    induction S using Multiset.induction with
    | empty => simp
    | @cons a s ih =>
      have hcnt : ∑ g : G, (a ::ₘ s).count g = ∑ g : G, (s.count g + if g = a then 1 else 0) :=
        Finset.sum_congr rfl fun g _ => by rw [Multiset.count_cons]
      rw [hcnt, Finset.sum_add_distrib, ih, Multiset.card_cons]
      have h1 : (∑ x : G, if x = a then 1 else 0) = 1 := by simp
      omega
  by_contra hnone
  have hlt : ∀ g : G, S.count g ≤ k - 1 := by
    intro g
    by_contra hg
    have hge : k ≤ S.count g := by omega
    have hrep : Multiset.replicate k g ≤ S := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = g
      · subst hx
        simpa using hge
      · simp [Multiset.count_replicate, Ne.symm hx]
    exact hnone ⟨Multiset.replicate k g, hrep, by simp,
      isProductOne_replicate_of_pow_eq_one (hk g)⟩
  have hle : ∑ g : G, S.count g ≤ ∑ _g : G, (k - 1) :=
    Finset.sum_le_sum fun g _ => hlt g
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

theorem forall_pow_eq_one_of_exists_len_productOne {k : ℕ}
    (h : ∃ m : ℕ, ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S) :
    ∀ g : G, g ^ k = 1 := by
  intro g
  rcases h with ⟨m, hm⟩
  rcases hm (Multiset.replicate m g) (by simp) with ⟨U, hUle, hUcard, L, hLU, hLprod⟩
  have hLg : ∀ x ∈ L, x = g := fun x hx => by
    have hxU : x ∈ U := hLU ▸ Multiset.mem_coe.mpr hx
    exact (Multiset.mem_replicate.mp (Multiset.mem_of_le hUle hxU)).2
  have hLrep : L = List.replicate L.length g := List.eq_replicate_iff.mpr ⟨rfl, hLg⟩
  have hLlen : L.length = k := by
    rw [← Multiset.coe_card, hLU, hUcard]
  have hpow : L.prod = g ^ k := by
    conv_lhs => rw [hLrep]
    rw [List.prod_replicate, hLlen]
  rw [← hpow, hLprod]

theorem exists_len_productOne_iff_forall_pow_eq_one [Fintype G] {k : ℕ} :
    (∃ m : ℕ, ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S) ↔
      ∀ g : G, g ^ k = 1 := by
  classical
  refine ⟨forall_pow_eq_one_of_exists_len_productOne, fun hk =>
    ⟨Fintype.card G * (k - 1) + 1, fun S hS =>
      exists_len_productOne_of_pow_eq_one hk (le_of_eq hS.symm)⟩⟩

end SubsequencePredicates

section Invariants

variable (G : Type*) [Group G] [Fintype G]

/-- `s(G)`: the smallest `m` such that every multiset of `m` elements of `G` contains a nonempty
product-one submultiset. -/
noncomputable def sConst : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card G, fun S hS =>
    exists_nonempty_productOne_of_card_ge (le_of_eq hS.symm)⟩ :
    ∃ m, ∀ S : Multiset G, S.card = m → HasNonemptyProductOneSubseq S)

/-- `s'(G)` (also denoted `E(G)`): the smallest `m` such that every multiset of `m` elements of `G`
contains a product-one submultiset of size `|G|`. -/
noncomputable def sPrimeConst : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card G * (Fintype.card G - 1) + 1, fun S hS =>
    exists_len_card_productOne_of_card_ge (le_of_eq hS.symm)⟩ :
    ∃ m, ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq (Fintype.card G) S)

/-- The small Davenport constant `d(G) = s(G) - 1`: maximum size of a product-one-free multiset. -/
noncomputable def smallDavenport : ℕ := sConst G - 1

variable {G}

theorem sConst_spec_eq {S : Multiset G} (hcard : S.card = sConst G) :
    HasNonemptyProductOneSubseq S := by
  classical
  exact Nat.find_spec (⟨Fintype.card G, fun T hT =>
    exists_nonempty_productOne_of_card_ge (le_of_eq hT.symm)⟩ :
    ∃ m, ∀ T : Multiset G, T.card = m → HasNonemptyProductOneSubseq T) S hcard

theorem sConst_spec {S : Multiset G} (hcard : sConst G ≤ S.card) :
    HasNonemptyProductOneSubseq S := by
  obtain ⟨T, hT, hTc⟩ := multiset_exists_le_of_le_card S hcard
  exact hasNonemptyProductOneSubseq_mono hT (sConst_spec_eq hTc)

theorem sConst_min {m : ℕ} (hm : m < sConst G) :
    ∃ S : Multiset G, S.card = m ∧ ¬ HasNonemptyProductOneSubseq S := by
  classical
  have h := Nat.find_min (⟨Fintype.card G, fun T hT =>
    exists_nonempty_productOne_of_card_ge (le_of_eq hT.symm)⟩ :
    ∃ k, ∀ T : Multiset G, T.card = k → HasNonemptyProductOneSubseq T) hm
  push Not at h
  exact h

theorem sConst_pos : 0 < sConst G := by
  by_contra h0
  have hzero : sConst G = 0 := by omega
  have hex := sConst_spec_eq (S := (0 : Multiset G)) (by simp [hzero])
  rcases hex with ⟨T, hT, hne, _⟩
  exact hne (le_antisymm hT (Multiset.zero_le _))

theorem sConst_le_card : sConst G ≤ Fintype.card G := by
  classical
  exact Nat.find_min' _ fun S hS => exists_nonempty_productOne_of_card_ge (le_of_eq hS.symm)

theorem sConst_eq_smallDavenport_add_one : sConst G = smallDavenport G + 1 := by
  have hpos := sConst_pos (G := G)
  dsimp [smallDavenport]
  omega

theorem exists_productOneFree_of_card_smallDavenport :
    ∃ T : Multiset G, T.card = smallDavenport G ∧ ¬ HasNonemptyProductOneSubseq T := by
  have hlt : smallDavenport G < sConst G := by
    rw [sConst_eq_smallDavenport_add_one]
    omega
  exact sConst_min hlt

theorem smallDavenport_le_of_forall {d : ℕ}
    (hd : ∀ S : Multiset G, S.card = d + 1 → HasNonemptyProductOneSubseq S) :
    smallDavenport G ≤ d := by
  classical
  have hs : sConst G ≤ d + 1 := Nat.find_min' _ hd
  dsimp [smallDavenport]
  omega

theorem le_smallDavenport_of_exists {T : Multiset G} (hfree : ¬ HasNonemptyProductOneSubseq T) :
    T.card ≤ smallDavenport G := by
  by_contra hgt
  have hge : sConst G ≤ T.card := by
    rw [sConst_eq_smallDavenport_add_one]
    omega
  exact hfree (sConst_spec hge)

theorem sPrimeConst_spec_eq {S : Multiset G} (hcard : S.card = sPrimeConst G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  classical
  exact Nat.find_spec (⟨Fintype.card G * (Fintype.card G - 1) + 1, fun T hT =>
    exists_len_card_productOne_of_card_ge (le_of_eq hT.symm)⟩ :
    ∃ m, ∀ T : Multiset G, T.card = m → HasLenProductOneSubseq (Fintype.card G) T) S hcard

theorem sPrimeConst_spec {S : Multiset G} (hcard : sPrimeConst G ≤ S.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  obtain ⟨T, hT, hTc⟩ := multiset_exists_le_of_le_card S hcard
  exact hasLenProductOneSubseq_mono hT (sPrimeConst_spec_eq hTc)

theorem sPrimeConst_min {m : ℕ} (hm : m < sPrimeConst G) :
    ∃ S : Multiset G, S.card = m ∧ ¬ HasLenProductOneSubseq (Fintype.card G) S := by
  classical
  have h := Nat.find_min (⟨Fintype.card G * (Fintype.card G - 1) + 1, fun T hT =>
    exists_len_card_productOne_of_card_ge (le_of_eq hT.symm)⟩ :
    ∃ k, ∀ T : Multiset G, T.card = k → HasLenProductOneSubseq (Fintype.card G) T) hm
  push Not at h
  exact h

theorem sPrimeConst_le_of_forall {m : ℕ}
    (hm : ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq (Fintype.card G) S) :
    sPrimeConst G ≤ m := by
  classical
  exact Nat.find_min' _ hm

theorem card_le_sPrimeConst : Fintype.card G ≤ sPrimeConst G := by
  by_contra hlt
  have h := sPrimeConst_spec_eq (S := Multiset.replicate (sPrimeConst G) (1 : G)) (by simp)
  rcases h with ⟨T, hT, hTc, _⟩
  have := Multiset.card_le_card hT
  simp only [Multiset.card_replicate] at this
  omega

/-- `s_k(G)`: the smallest `m` such that every multiset of `m` elements of `G` contains a
product-one submultiset of size `k` (finite iff `∀ g : G, g ^ k = 1`). -/
noncomputable def harborthConst (k : ℕ) (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {m : ℕ | ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S}

theorem harborthConst_spec_eq {k : ℕ} (hk : ∀ g : G, g ^ k = 1) {S : Multiset G}
    (hcard : S.card = harborthConst k G) : HasLenProductOneSubseq k S := by
  have hne : {m : ℕ | ∀ T : Multiset G, T.card = m → HasLenProductOneSubseq k T}.Nonempty := by
    have ⟨m, hm⟩ := exists_len_productOne_iff_forall_pow_eq_one.mpr hk
    exact ⟨m, hm⟩
  exact Nat.sInf_mem hne S hcard

theorem harborthConst_spec {k : ℕ} (hk : ∀ g : G, g ^ k = 1) {S : Multiset G}
    (hcard : harborthConst k G ≤ S.card) : HasLenProductOneSubseq k S := by
  obtain ⟨T, hT, hTc⟩ := multiset_exists_le_of_le_card S hcard
  exact hasLenProductOneSubseq_mono hT (harborthConst_spec_eq hk hTc)

theorem harborthConst_le_of_forall {k m : ℕ}
    (hm : ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S) :
    harborthConst k G ≤ m :=
  Nat.sInf_le hm

theorem harborthConst_min {k m : ℕ} (hm : m < harborthConst k G) :
    ∃ S : Multiset G, S.card = m ∧ ¬ HasLenProductOneSubseq k S := by
  by_contra hnone
  push Not at hnone
  have hle : harborthConst k G ≤ m := harborthConst_le_of_forall hnone
  omega

@[simp] theorem harborthConst_zero (G : Type*) [Group G] [Fintype G] :
    harborthConst 0 G = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact harborthConst_le_of_forall fun S _ => ⟨0, Multiset.zero_le S, rfl, isProductOne_zero⟩

theorem le_harborthConst {k : ℕ} (hk : ∀ g : G, g ^ k = 1) :
    k ≤ harborthConst k G := by
  by_contra hlt
  have h := harborthConst_spec_eq hk (S := Multiset.replicate (harborthConst k G) (1 : G)) (by simp)
  rcases h with ⟨T, hT, hTc, _⟩
  have := Multiset.card_le_card hT
  simp only [Multiset.card_replicate] at this
  omega

theorem harborthConst_card_eq_sPrimeConst (G : Type*) [Group G] [Fintype G] :
    harborthConst (Fintype.card G) G = sPrimeConst G := by
  apply le_antisymm
  · exact harborthConst_le_of_forall fun _ hS => sPrimeConst_spec_eq hS
  · exact sPrimeConst_le_of_forall fun _ hS => harborthConst_spec_eq (fun _ => pow_card_eq_one) hS

end Invariants

section LowerBounds

theorem sPrimeConst_ge (G : Type*) [Group G] [Fintype G] :
    sConst G + Fintype.card G - 1 ≤ sPrimeConst G := by
  classical
  obtain ⟨T, hTcard, hTfree⟩ := exists_productOneFree_of_card_smallDavenport (G := G)
  have h1T : (1 : G) ∉ T := by
    intro hmem
    exact hTfree ⟨{1}, Multiset.singleton_le.mpr hmem, Multiset.singleton_ne_zero 1,
      isProductOne_singleton_one⟩
  let S : Multiset G := T + Multiset.replicate (Fintype.card G - 1) 1
  have hpos := sConst_pos (G := G)
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hScard : S.card = sConst G + Fintype.card G - 2 := by
    simp only [S, Multiset.card_add, Multiset.card_replicate, hTcard, smallDavenport]
    omega
  have hSnone : ¬ HasLenProductOneSubseq (Fintype.card G) S := by
    rintro ⟨U, hUle, hUcard, hUprod⟩
    let U' : Multiset G := U.filter (· ≠ 1)
    have hU'le : U' ≤ T := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = 1
      · subst hx
        simp [U']
      · have hxc := (Multiset.le_iff_count.mp hUle) x
        simp only [S, Multiset.count_add, Multiset.count_replicate] at hxc
        split_ifs at hxc with h1
        · exact absurd h1.symm hx
        · simpa [U', hx] using hxc
    have hU1 : U.count (1 : G) ≤ Fintype.card G - 1 := by
      have h1 := (Multiset.le_iff_count.mp hUle) 1
      have hT0 : T.count (1 : G) = 0 := Multiset.count_eq_zero.mpr h1T
      simpa [S, Multiset.count_add, hT0] using h1
    have hU'ne : U' ≠ 0 := by
      intro h0
      have hsub : ∀ x ∈ U, x = (1 : G) := by
        intro x hx
        by_contra hx1
        have : x ∈ U' := Multiset.mem_filter.mpr ⟨hx, hx1⟩
        simp [h0] at this
      have hsum : U.count (1 : G) = U.card := by
        clear hU'le hU1 h0 hUcard hUprod hScard h1T hTfree hTcard hUle
        induction U using Multiset.induction with
        | empty => simp
        | @cons a s ih =>
          have ha1 : a = 1 := hsub a (Multiset.mem_cons_self a s)
          subst ha1
          simp [ih fun y hy => hsub y (Multiset.mem_cons_of_mem hy)]
      omega
    have hU'prod : IsProductOne U' := isProductOne_filter_ne_one.mpr hUprod
    exact hTfree ⟨U', hU'le, hU'ne, hU'prod⟩
  by_contra hlt
  have hge : sPrimeConst G ≤ S.card := by omega
  exact hSnone (sPrimeConst_spec hge)

theorem not_hasLenProductOne_of_productOneFree_add_replicate_one
    {G : Type*} [Group G] {T : Multiset G} (hTfree : ¬ HasNonemptyProductOneSubseq T)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasLenProductOneSubseq k (T + Multiset.replicate (k - 1) 1) := by
  classical
  have h1T : (1 : G) ∉ T := fun hmem =>
    hTfree ⟨{1}, Multiset.singleton_le.mpr hmem, Multiset.singleton_ne_zero 1,
      isProductOne_singleton_one⟩
  rintro ⟨U, hUle, hUcard, hUprod⟩
  let U' : Multiset G := U.filter (· ≠ 1)
  have hU'le : U' ≤ T := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = 1
    · subst hx
      simp [U']
    · have hxc := (Multiset.le_iff_count.mp hUle) x
      simp only [Multiset.count_add, Multiset.count_replicate] at hxc
      split_ifs at hxc with h1
      · exact absurd h1.symm hx
      · simpa [U', hx] using hxc
  have hU1 : U.count (1 : G) ≤ k - 1 := by
    have h1 := (Multiset.le_iff_count.mp hUle) 1
    have hT0 : T.count (1 : G) = 0 := Multiset.count_eq_zero.mpr h1T
    simpa [Multiset.count_add, hT0] using h1
  have hU'ne : U' ≠ 0 := by
    intro h0
    have hsub : ∀ x ∈ U, x = (1 : G) := fun x hx => by
      by_contra hx1
      have : x ∈ U' := Multiset.mem_filter.mpr ⟨hx, hx1⟩
      simp [h0] at this
    have hsum : U.count (1 : G) = U.card := by
      clear hU'le hU1 h0 hUcard hUprod h1T hTfree hUle hk
      induction U using Multiset.induction with
      | empty => simp
      | @cons a s ih =>
        have ha1 : a = 1 := hsub a (Multiset.mem_cons_self a s)
        subst ha1
        simp [ih fun y hy => hsub y (Multiset.mem_cons_of_mem hy)]
    omega
  exact hTfree ⟨U', hU'le, hU'ne, isProductOne_filter_ne_one.mpr hUprod⟩

theorem harborthConst_ge (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : ∀ g : G, g ^ k = 1) :
    k + smallDavenport G ≤ harborthConst k G := by
  obtain ⟨T, hTcard, hTfree⟩ := exists_productOneFree_of_card_smallDavenport (G := G)
  let S : Multiset G := T + Multiset.replicate (k - 1) 1
  have hScard : S.card = k + smallDavenport G - 1 := by
    simp only [S, Multiset.card_add, Multiset.card_replicate, hTcard]
    omega
  have hSnone : ¬ HasLenProductOneSubseq k S :=
    not_hasLenProductOne_of_productOneFree_add_replicate_one hTfree hk_pos
  by_contra hlt
  exact hSnone (harborthConst_spec hk (by omega))

theorem harborthConst_eq_add_smallDavenport_of_le (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : ∀ g : G, g ^ k = 1)
    (hle : harborthConst k G ≤ k + smallDavenport G) :
    harborthConst k G = k + smallDavenport G :=
  le_antisymm hle (harborthConst_ge G hk_pos hk)

theorem multiset_le_add_elim {α : Type*} [DecidableEq α] {U A B : Multiset α}
    (h : U ≤ A + B) : ∃ U₁ U₂, U = U₁ + U₂ ∧ U₁ ≤ A ∧ U₂ ≤ B := by
  refine ⟨U ∩ A, U - (U ∩ A), ?_, Multiset.inter_le_right, ?_⟩
  · ext x
    rw [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  · rw [Multiset.le_iff_count]
    intro x
    have hx := Multiset.le_iff_count.mp h x
    rw [Multiset.count_add] at hx
    rw [Multiset.count_sub, Multiset.count_inter]
    omega

/-- **Normal Subgroup Superadditivity**: `d(N) + d(G ⧸ N) ≤ d(G)` for every normal subgroup `N`. -/
theorem smallDavenport_ge_normal {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] :
    letI := Classical.decPred (· ∈ N)
    letI : Fintype N := Subtype.fintype (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G := by
  classical
  let : Fintype N := Subtype.fintype (· ∈ N)
  let : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
  obtain ⟨T₁, hT₁card, hT₁free⟩ := exists_productOneFree_of_card_smallDavenport (G := N)
  obtain ⟨T₂, hT₂card, hT₂free⟩ := exists_productOneFree_of_card_smallDavenport (G := G ⧸ N)
  let T₁' : Multiset G := T₁.map Subtype.val
  let T₂' : Multiset G := T₂.map Quotient.out
  let S : Multiset G := T₁' + T₂'
  have hScard : S.card = smallDavenport N + smallDavenport (G ⧸ N) := by
    simp [S, T₁', T₂', hT₁card, hT₂card]
  rw [← hScard]
  apply le_smallDavenport_of_exists
  rintro ⟨U, hUle, hUne, hUprod⟩
  obtain ⟨U₁, U₂, hUeq, hU₁le, hU₂le⟩ := multiset_le_add_elim hUle
  have hproj : IsProductOne (U.map (QuotientGroup.mk' N)) :=
    isProductOne_map_monoidHom (QuotientGroup.mk' N) hUprod
  have hU₁proj : U₁.map (QuotientGroup.mk' N) = Multiset.replicate U₁.card (1 : G ⧸ N) := by
    clear hUeq hproj
    ext q
    induction U₁ using Multiset.induction with
    | empty => simp
    | @cons x s ih =>
      have hx_mem : x ∈ T₁' := Multiset.mem_of_le hU₁le (Multiset.mem_cons_self x s)
      obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx_mem
      have hmk : QuotientGroup.mk' N (n : G) = 1 :=
        (QuotientGroup.eq_one_iff (n : G)).mpr n.2
      simp only [Multiset.map_cons, Multiset.card_cons, Multiset.replicate_succ,
        Multiset.count_cons, hmk]
      congr 1
      exact ih ((Multiset.le_cons_self s _).trans hU₁le)
  have hUproj_eq : (U.map (QuotientGroup.mk' N)).filter (· ≠ 1) =
      (U₂.map (QuotientGroup.mk' N)).filter (· ≠ 1) := by
    rw [hUeq, Multiset.map_add, Multiset.filter_add, hU₁proj]
    have hfilt : (Multiset.replicate U₁.card (1 : G ⧸ N)).filter (· ≠ 1) = 0 := by
      ext x
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hx : x = 1
      · simp [hx]
      · simp [hx, Ne.symm hx]
    simp [hfilt]
  have hU₂proj_prod : IsProductOne (U₂.map (QuotientGroup.mk' N)) := by
    rw [← isProductOne_filter_ne_one, ← hUproj_eq, isProductOne_filter_ne_one]
    exact hproj
  have hU₂map_le : U₂.map (QuotientGroup.mk' N) ≤ T₂ := by
    have h1 := Multiset.map_le_map (f := QuotientGroup.mk' N) hU₂le
    have h2 : T₂'.map (QuotientGroup.mk' N) = T₂ := by
      dsimp [T₂']
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' T₂]
      apply Multiset.map_congr rfl
      intro q _
      exact QuotientGroup.out_eq' q
    rwa [h2] at h1
  have hU₂zero : U₂ = 0 := by
    by_contra hU₂ne
    have hmap_ne : U₂.map (QuotientGroup.mk' N) ≠ 0 := by
      intro h0
      have := congrArg Multiset.card h0
      simp only [Multiset.card_map, Multiset.card_zero] at this
      exact hU₂ne (Multiset.card_eq_zero.mp this)
    exact hT₂free ⟨U₂.map (QuotientGroup.mk' N), hU₂map_le, hmap_ne, hU₂proj_prod⟩
  rw [hU₂zero, add_zero] at hUeq
  rw [hUeq] at hUprod hUne
  have hU₁sub : ∀ x ∈ U₁, x ∈ N := by
    intro x hx
    have hx' : x ∈ T₁' := Multiset.mem_of_le hU₁le hx
    obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx'
    exact n.2
  have hV : ∃ V ≤ T₁, V.map Subtype.val = U₁ := by
    clear hUprod hUne hU₁sub hUproj_eq hU₂proj_prod hU₂map_le hU₂zero hUeq hT₁card hT₁free
      hUle hScard hU₂le hproj hU₁proj
    induction U₁ using Multiset.induction generalizing T₁ with
    | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
    | @cons x s ih =>
      have hxT₁' : x ∈ T₁.map Subtype.val := Multiset.mem_of_le hU₁le (Multiset.mem_cons_self x s)
      obtain ⟨n, hnT₁, rfl⟩ := Multiset.mem_map.mp hxT₁'
      have hsle : s ≤ (T₁.erase n).map Subtype.val := by
        have hcons_eq : (↑n : G) ::ₘ (T₁.erase n).map Subtype.val = T₁.map Subtype.val := by
          rw [← Multiset.map_cons, Multiset.cons_erase hnT₁]
        rw [Multiset.le_iff_count]
        intro y
        have hcnt := Multiset.le_iff_count.mp hU₁le y
        have hcnt2 := congrArg (Multiset.count y) hcons_eq
        simp only [Multiset.count_cons] at hcnt hcnt2
        change s.count y + (if y = ↑n then 1 else 0) ≤ T₁'.count y at hcnt
        have : T₁'.count y = ((T₁.erase n).map Subtype.val).count y + (if y = ↑n then 1 else 0) :=
          hcnt2.symm
        omega
      obtain ⟨V₀, hV₀le, hV₀map⟩ := ih (T₁.erase n) hsle
      refine ⟨n ::ₘ V₀, ?_, ?_⟩
      · rw [← Multiset.cons_erase hnT₁]
        exact Multiset.cons_le_cons n hV₀le
      · simp [hV₀map]
  obtain ⟨V, hVle, hVmap⟩ := hV
  have hVne : V ≠ 0 := by
    intro h0
    apply hUne
    rw [← hVmap, h0, Multiset.map_zero]
  have hVprod : IsProductOne V := by
    rcases hUprod with ⟨L, hLcoe, hLprod⟩
    have hLmem : ∀ x ∈ L, x ∈ N := by
      intro x hx
      apply hU₁sub
      rw [← hLcoe]
      exact hx
    let LN : List N := L.pmap (fun x hx => ⟨x, hx⟩) hLmem
    refine ⟨LN, ?_, ?_⟩
    · apply Multiset.map_injective Subtype.coe_injective
      rw [hVmap, ← hLcoe]
      simp [LN, List.map_pmap]
    · apply Subtype.ext
      have hcoe_prod : ∀ (M : List N), (M.map Subtype.val).prod = (M.prod : G) := by
        intro M
        induction M with
        | nil => simp
        | cons a rest ih =>
          rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
          rfl
      have hL_eq : LN.map Subtype.val = L := by
        dsimp [LN]
        rw [List.map_pmap]
        simp
      rw [← hcoe_prod LN, hL_eq, hLprod]
      rfl
  exact hT₁free ⟨V, hVle, hVne, hVprod⟩

end LowerBounds

/-- **Gao's Theorem for Nonabelian Groups (Zhuang-Gao Conjecture / Open Problem Garden #337)**:
For every finite group `G`, `s'(G) = s(G) + |G| - 1`. -/
def GaoNonabelianConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], sPrimeConst G = sConst G + Fintype.card G - 1

end GaoNonabelian
