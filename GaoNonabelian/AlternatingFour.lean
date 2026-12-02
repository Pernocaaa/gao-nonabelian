import GaoNonabelian.MultisetUtils
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.WLOG

/-!
# Davenport and Gao Constants for `A₄`

Decomposes `A₄ = V₄ ⊔ C₁ ⊔ C₂` modulo `ZMod 3` (`C₂ = C₁⁻¹`) to compute `d(A₄) = 4`,
`s₆(A₄) = 10`, and `s'(A₄) = 16`.
-/

namespace GaoNonabelian

open Equiv Equiv.Perm

abbrev A4 : Type := alternatingGroup (Fin 4)

theorem card_A4 : Fintype.card A4 = 12 := by decide

section GroupStructure

/-- The four elements of the Klein four-subgroup `V₄ ⊴ A₄`, with `v4Elem 0 = 1`. -/
def v4Elem : Fin 4 → A4
  | 0 => 1
  | 1 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 2 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 3 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def c0Elem : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The four elements of the nontrivial coset `C₁ = V₄ c₀`. -/
def c1Elem (i : Fin 4) : A4 := v4Elem i * c0Elem

/-- The four elements of the inverse coset `C₂ = C₁⁻¹`. -/
def c2Elem (i : Fin 4) : A4 := (c1Elem i)⁻¹

/-- Coset homomorphism `A₄ →* Multiplicative (ZMod 3)` via `{V₄ ↦ 0, C₁ ↦ 1, C₂ ↦ 2}`. -/
def a4Coset (g : A4) : ZMod 3 :=
  if ∃ i : Fin 4, g = v4Elem i then 0
  else if ∃ i : Fin 4, g = c1Elem i then 1
  else 2

@[simp] theorem v4Elem_zero : v4Elem 0 = 1 := rfl
@[simp] theorem v4_inv (i : Fin 4) : (v4Elem i)⁻¹ = v4Elem i := by revert i; decide
@[simp] theorem c1_inv (i : Fin 4) : (c1Elem i)⁻¹ = c2Elem i := rfl
@[simp] theorem c2_inv (i : Fin 4) : (c2Elem i)⁻¹ = c1Elem i := inv_inv (c1Elem i)

@[simp] theorem v4Elem_inj {i j : Fin 4} : v4Elem i = v4Elem j ↔ i = j := by
  revert i j; decide

@[simp] theorem c1Elem_inj {i j : Fin 4} : c1Elem i = c1Elem j ↔ i = j := by
  revert i j; decide

@[simp] theorem c2Elem_inj {i j : Fin 4} : c2Elem i = c2Elem j ↔ i = j := by
  revert i j; decide

@[simp] theorem v4_ne_c1 (i j : Fin 4) : v4Elem i ≠ c1Elem j := by revert i j; decide
@[simp] theorem v4_ne_c2 (i j : Fin 4) : v4Elem i ≠ c2Elem j := by revert i j; decide
@[simp] theorem c1_ne_c2 (i j : Fin 4) : c1Elem i ≠ c2Elem j := by revert i j; decide
@[simp] theorem c1_ne_v4 (i j : Fin 4) : c1Elem i ≠ v4Elem j := (v4_ne_c1 j i).symm
@[simp] theorem c2_ne_v4 (i j : Fin 4) : c2Elem i ≠ v4Elem j := (v4_ne_c2 j i).symm
@[simp] theorem c2_ne_c1 (i j : Fin 4) : c2Elem i ≠ c1Elem j := (c1_ne_c2 j i).symm

theorem a4_trichotomy (g : A4) :
    (∃ i : Fin 4, g = v4Elem i) ∨ (∃ i : Fin 4, g = c1Elem i) ∨ (∃ i : Fin 4, g = c2Elem i) := by
  revert g; decide

@[simp] theorem a4Coset_one : a4Coset 1 = 0 := by decide
@[simp] theorem a4Coset_v4 (i : Fin 4) : a4Coset (v4Elem i) = 0 := by revert i; decide
@[simp] theorem a4Coset_c1 (i : Fin 4) : a4Coset (c1Elem i) = 1 := by revert i; decide
@[simp] theorem a4Coset_c2 (i : Fin 4) : a4Coset (c2Elem i) = 2 := by revert i; decide

theorem a4Coset_mul (x y : A4) : a4Coset (x * y) = a4Coset x + a4Coset y := by
  revert x y; decide

theorem a4Coset_list_prod (L : List A4) : a4Coset L.prod = (L.map a4Coset).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [a4Coset_mul, ih]

theorem v4_mul_self (i : Fin 4) : v4Elem i * v4Elem i = 1 := by revert i; decide
theorem v4_mul_comm (i j : Fin 4) : v4Elem i * v4Elem j = v4Elem j * v4Elem i := by
  revert i j; decide
theorem v4_mul_closed (i j : Fin 4) : ∃ k : Fin 4, v4Elem i * v4Elem j = v4Elem k := by
  revert i j; decide
theorem v4Elem_prod_nonid_eq_one : v4Elem 1 * v4Elem 2 * v4Elem 3 = 1 := by decide
theorem v4_prod_all : v4Elem 0 * v4Elem 1 * v4Elem 2 * v4Elem 3 = 1 := by decide

theorem c1_cube (i : Fin 4) : c1Elem i * c1Elem i * c1Elem i = 1 := by revert i; decide
theorem c1_triple_closed (i j k : Fin 4) :
    ∃ v : Fin 4, c1Elem i * c1Elem j * c1Elem k = v4Elem v := by revert i j k; decide

private theorem c1_triple_distinct_disj (i j k v : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    c1Elem i * c1Elem j * c1Elem k = v4Elem v ∨
    c1Elem i * c1Elem k * c1Elem j = v4Elem v ∨
    c1Elem j * c1Elem i * c1Elem k = v4Elem v ∨
    c1Elem j * c1Elem k * c1Elem i = v4Elem v ∨
    c1Elem k * c1Elem i * c1Elem j = v4Elem v ∨
    c1Elem k * c1Elem j * c1Elem i = v4Elem v := by
  revert i j k v hij hik hjk; decide

private theorem c1_triple_two_one_disj (i j v : Fin 4) (hij : i ≠ j) (hv : v ≠ 0) :
    c1Elem i * c1Elem i * c1Elem j = v4Elem v ∨
    c1Elem i * c1Elem j * c1Elem i = v4Elem v ∨
    c1Elem j * c1Elem i * c1Elem i = v4Elem v := by
  revert i j v hij hv; decide

private theorem c1_triple_two_one_ne_one (i j : Fin 4) (hij : i ≠ j) :
    c1Elem i * c1Elem i * c1Elem j ≠ 1 ∧
    c1Elem i * c1Elem j * c1Elem i ≠ 1 ∧
    c1Elem j * c1Elem i * c1Elem i ≠ 1 := by
  revert i j hij; decide

theorem pair_inv (i : Fin 4) : c1Elem i * c2Elem i = 1 := by revert i; decide
theorem pair_closed (i j : Fin 4) : ∃ v : Fin 4, c1Elem i * c2Elem j = v4Elem v := by
  revert i j; decide

theorem pair_noninv_ne (i j : Fin 4) (hij : i ≠ j) :
    ∃ u w : Fin 4, u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w ∧
      c1Elem i * c2Elem j = v4Elem u ∧ c2Elem j * c1Elem i = v4Elem w := by
  revert i j hij; decide

private theorem pair_noninv_two_disj (i₁ j₁ i₂ j₂ : Fin 4) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    c1Elem i₁ * c2Elem j₁ * (c1Elem i₂ * c2Elem j₂) = 1 ∨
    c1Elem i₁ * c2Elem j₁ * (c2Elem j₂ * c1Elem i₂) = 1 ∨
    c2Elem j₁ * c1Elem i₁ * (c1Elem i₂ * c2Elem j₂) = 1 ∨
    c2Elem j₁ * c1Elem i₁ * (c2Elem j₂ * c1Elem i₂) = 1 := by
  revert i₁ j₁ i₂ j₂ h₁ h₂; decide

private theorem pair_distinct_xor_disj (i j₁ j₂ v : Fin 4) (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (h₁₂ : j₁ ≠ j₂) :
    c1Elem i * c2Elem j₁ * (c1Elem i * c2Elem j₂) = v4Elem v ∨
    c1Elem i * c2Elem j₁ * (c2Elem j₂ * c1Elem i) = v4Elem v ∨
    c2Elem j₁ * c1Elem i * (c1Elem i * c2Elem j₂) = v4Elem v ∨
    c2Elem j₁ * c1Elem i * (c2Elem j₂ * c1Elem i) = v4Elem v := by
  revert i j₁ j₂ v h₁ h₂ h₁₂; decide

theorem pair_same_sq (i j : Fin 4) :
    c1Elem i * c2Elem j * (c1Elem i * c2Elem j) = 1 := by
  revert i j; decide

theorem pair_hits_two_nonid (i j u w : Fin 4) (hij : i ≠ j) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u ≠ w) :
    v4Elem u * c1Elem i * c2Elem j = 1 ∨
    v4Elem u * c2Elem j * c1Elem i = 1 ∨
    v4Elem w * c1Elem i * c2Elem j = 1 ∨
    v4Elem w * c2Elem j * c1Elem i = 1 := by
  revert i j u w hij hu hw huw; decide

theorem pair_noninv_shift_ne_one (i j v : Fin 4) (hij : i ≠ j) :
    ∃ u : Fin 4, u ≠ 0 ∧
      (v4Elem v * c1Elem i * c2Elem j = v4Elem u ∨
       v4Elem v * c2Elem j * c1Elem i = v4Elem u) := by
  revert i j v hij; decide

theorem vx_interleave (v : Fin 4) (hv : v ≠ 0) (i : Fin 4) :
    v4Elem v * c1Elem i * v4Elem v * c1Elem i * v4Elem v * c1Elem i = 1 := by
  revert v hv i; decide

end GroupStructure

section InversionSymmetry

theorem count_map_inv_v4 (S : Multiset A4) (i : Fin 4) :
    (S.map Inv.inv).count (v4Elem i) = S.count (v4Elem i) := by
  simpa [v4_inv i] using multiset_count_map_of_inj (Inv.inv : A4 → A4) inv_injective S (v4Elem i)

theorem count_map_inv_c1 (S : Multiset A4) (i : Fin 4) :
    (S.map Inv.inv).count (c1Elem i) = S.count (c2Elem i) := by
  simpa [c2_inv i] using multiset_count_map_of_inj (Inv.inv : A4 → A4) inv_injective S (c2Elem i)

theorem count_map_inv_c2 (S : Multiset A4) (i : Fin 4) :
    (S.map Inv.inv).count (c2Elem i) = S.count (c1Elem i) := by
  simpa [c1_inv i] using multiset_count_map_of_inj (Inv.inv : A4 → A4) inv_injective S (c1Elem i)

end InversionSymmetry

section CountingAndOrderedSubseqs

def HasOrdSubseq (S : Multiset A4) (k : ℕ) (g : A4) : Prop :=
  ∃ L : List A4, (L : Multiset A4) ≤ S ∧ L.length = k ∧ L.prod = g

theorem hasOrdSubseq_to_len {S : Multiset A4} {k : ℕ} (h : HasOrdSubseq S k 1) :
    HasLenProductOneSubseq k S := by
  rcases h with ⟨L, hle, hlen, hprod⟩
  exact ⟨(L : Multiset A4), hle, by simpa using hlen, L, rfl, hprod⟩

theorem hasOrdSubseq_to_nonempty {S : Multiset A4} {k : ℕ} (hk : 0 < k) (h : HasOrdSubseq S k 1) :
    HasNonemptyProductOneSubseq S := by
  rcases h with ⟨L, hle, hlen, hprod⟩
  refine ⟨(L : Multiset A4), hle, ?_, L, rfl, hprod⟩
  intro h0
  have hc := congrArg Multiset.card h0
  simp only [Multiset.coe_card, Multiset.card_zero] at hc
  omega

theorem coe_le_of_counts {S : Multiset A4} {L : List A4}
    (hv : ∀ i : Fin 4, (L : Multiset A4).count (v4Elem i) ≤ S.count (v4Elem i))
    (hc1 : ∀ i : Fin 4, (L : Multiset A4).count (c1Elem i) ≤ S.count (c1Elem i))
    (hc2 : ∀ i : Fin 4, (L : Multiset A4).count (c2Elem i) ≤ S.count (c2Elem i)) :
    (L : Multiset A4) ≤ S := by
  rw [Multiset.le_iff_count]
  intro g
  rcases a4_trichotomy g with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hv i
  · exact hc1 i
  · exact hc2 i

theorem card_eq_sum_a4_counts (S : Multiset A4) :
    S.card =
      (∑ i : Fin 4, S.count (v4Elem i)) +
      (∑ i : Fin 4, S.count (c1Elem i)) +
      (∑ i : Fin 4, S.count (c2Elem i)) := by
  rw [← multiset_sum_count_univ S]
  have huniv : (Finset.univ : Finset A4) =
      Finset.univ.image v4Elem ∪ Finset.univ.image c1Elem ∪ Finset.univ.image c2Elem := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases a4_trichotomy g with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
  have hd01 : Disjoint (Finset.univ.image v4Elem) (Finset.univ.image c1Elem) :=
    Finset.disjoint_iff_ne.mpr fun _ ha _ hb => by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact v4_ne_c1 i j
  have hd012 : Disjoint (Finset.univ.image v4Elem ∪ Finset.univ.image c1Elem)
      (Finset.univ.image c2Elem) :=
    Finset.disjoint_iff_ne.mpr fun _ ha _ hb => by
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp ha with ha0 | ha1
      · rcases Finset.mem_image.mp ha0 with ⟨i, _, rfl⟩; exact v4_ne_c2 i j
      · rcases Finset.mem_image.mp ha1 with ⟨i, _, rfl⟩; exact c1_ne_c2 i j
  rw [huniv, Finset.sum_union hd012, Finset.sum_union hd01,
    Finset.sum_image (fun _ _ _ _ h => v4Elem_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h => c1Elem_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h => c2Elem_inj.mp h)]

private theorem list_sub_v4_c1_c2 {S : Multiset A4} {L₀ L₁ L₂ : List (Fin 4)}
    (h0 : ∀ i : Fin 4, L₀.count i ≤ S.count (v4Elem i))
    (h1 : ∀ i : Fin 4, L₁.count i ≤ S.count (c1Elem i))
    (h2 : ∀ i : Fin 4, L₂.count i ≤ S.count (c2Elem i)) :
    ((L₀.map v4Elem ++ L₁.map c1Elem ++ L₂.map c2Elem : List A4) : Multiset A4) ≤ S := by
  apply coe_le_of_counts <;> intro i <;>
    rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.count_add, Multiset.count_add]
  · rw [list_coe_count_map_of_inj v4Elem (fun _ _ h => v4Elem_inj.mp h),
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_v4 _ _),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_v4 _ _)]
    simpa using h0 i
  · rw [list_coe_count_map_disj v4Elem (fun _ => v4_ne_c1 _ _),
      list_coe_count_map_of_inj c1Elem (fun _ _ h => c1Elem_inj.mp h),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_c1 _ _)]
    simpa using h1 i
  · rw [list_coe_count_map_disj v4Elem (fun _ => v4_ne_c2 _ _),
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_c2 _ _),
      list_coe_count_map_of_inj c2Elem (fun _ _ h => c2Elem_inj.mp h)]
    simpa using h2 i

private theorem list_sub_v4 {S : Multiset A4} {L₀ : List (Fin 4)}
    (h0 : ∀ i : Fin 4, L₀.count i ≤ S.count (v4Elem i)) :
    ((L₀.map v4Elem : List A4) : Multiset A4) ≤ S := by
  simpa using list_sub_v4_c1_c2 (L₀ := L₀) (L₁ := []) (L₂ := []) h0 (fun _ => by simp) (fun _ => by simp)

private theorem list_sub_c1 {S : Multiset A4} {L₁ : List (Fin 4)}
    (h1 : ∀ i : Fin 4, L₁.count i ≤ S.count (c1Elem i)) :
    ((L₁.map c1Elem : List A4) : Multiset A4) ≤ S := by
  simpa using list_sub_v4_c1_c2 (L₀ := []) (L₁ := L₁) (L₂ := []) (fun _ => by simp) h1 (fun _ => by simp)

private theorem list_sub_v4_c1 {S : Multiset A4} {L₀ L₁ : List (Fin 4)}
    (h0 : ∀ i : Fin 4, L₀.count i ≤ S.count (v4Elem i))
    (h1 : ∀ i : Fin 4, L₁.count i ≤ S.count (c1Elem i)) :
    ((L₀.map v4Elem ++ L₁.map c1Elem : List A4) : Multiset A4) ≤ S := by
  simpa using list_sub_v4_c1_c2 (L₀ := L₀) (L₁ := L₁) (L₂ := []) h0 h1 (fun _ => by simp)

private theorem list_sub_c1_c2 {S : Multiset A4} {L₁ L₂ : List (Fin 4)}
    (h1 : ∀ i : Fin 4, L₁.count i ≤ S.count (c1Elem i))
    (h2 : ∀ i : Fin 4, L₂.count i ≤ S.count (c2Elem i)) :
    ((L₁.map c1Elem ++ L₂.map c2Elem : List A4) : Multiset A4) ≤ S := by
  simpa using list_sub_v4_c1_c2 (L₀ := []) (L₁ := L₁) (L₂ := L₂) (fun _ => by simp) h1 h2

private theorem v4_list_prod_closed : ∀ L : List (Fin 4), ∃ v : Fin 4, (L.map v4Elem).prod = v4Elem v
  | [] => ⟨0, by simp⟩
  | i :: rest => by
    obtain ⟨v, hv⟩ := v4_list_prod_closed rest
    obtain ⟨w, hw⟩ := v4_mul_closed i v
    exact ⟨w, by simp [hv, hw]⟩

private theorem list_v4_prod_eq_count_prod : ∀ L : List (Fin 4),
    (L.map v4Elem).prod =
      v4Elem 0 ^ (L.count 0 % 2) * v4Elem 1 ^ (L.count 1 % 2) *
      v4Elem 2 ^ (L.count 2 % 2) * v4Elem 3 ^ (L.count 3 % 2) := by
  have key : ∀ c₀ c₁ c₂ c₃ : ℕ,
      (v4Elem 0 * (v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) =
        v4Elem 0 ^ ((c₀ + 1) % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) ∧
      (v4Elem 1 * (v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) =
        v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ ((c₁ + 1) % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) ∧
      (v4Elem 2 * (v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) =
        v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ ((c₂ + 1) % 2) * v4Elem 3 ^ (c₃ % 2)) ∧
      (v4Elem 3 * (v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ (c₃ % 2)) =
        v4Elem 0 ^ (c₀ % 2) * v4Elem 1 ^ (c₁ % 2) * v4Elem 2 ^ (c₂ % 2) * v4Elem 3 ^ ((c₃ + 1) % 2)) := by
    intro c₀ c₁ c₂ c₃
    rcases Nat.mod_two_eq_zero_or_one c₀ with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one c₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c₂ with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one c₃ with h3 | h3 <;>
    simp [Nat.add_mod, h0, h1, h2, h3] <;> decide
  intro L
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.prod_cons, List.count_cons, beq_iff_eq, ih]
    fin_cases x
    · exact (key _ _ _ _).1
    · exact (key _ _ _ _).2.1
    · exact (key _ _ _ _).2.2.1
    · exact (key _ _ _ _).2.2.2

end CountingAndOrderedSubseqs

section V4AndC1Helpers

private theorem c1_six_prod (i : Fin 4) :
    ([c1Elem i, c1Elem i, c1Elem i, c1Elem i, c1Elem i, c1Elem i] : List A4).prod = 1 := by
  simp only [List.prod_cons, List.prod_nil, mul_one]
  calc
    c1Elem i * (c1Elem i * (c1Elem i * (c1Elem i * (c1Elem i * c1Elem i))))
        = (c1Elem i * c1Elem i * c1Elem i) * (c1Elem i * c1Elem i * c1Elem i) := by group
    _ = 1 := by rw [c1_cube, one_mul]

private theorem v4_len2_indices (a : Fin 4 → ℕ) (h : 5 ≤ a 0 + a 1 + a 2 + a 3) :
    ∃ L : List (Fin 4), L.length = 2 ∧ (∀ i, L.count i ≤ a i) ∧ (L.map v4Elem).prod = 1 := by
  obtain ⟨i, hi⟩ := fin4_exists_ge_two_of_sum_ge_five a h
  exact ⟨[i, i], rfl, list_count_2_same_le hi, by simp [v4_mul_self]⟩

private theorem v4_len4_indices (a : Fin 4 → ℕ) (h : 6 ≤ a 0 + a 1 + a 2 + a 3) :
    ∃ L : List (Fin 4), L.length = 4 ∧ (∀ i, L.count i ≤ a i) ∧ (L.map v4Elem).prod = 1 := by
  by_cases h4 : ∃ i : Fin 4, 4 ≤ a i
  · obtain ⟨i, hi⟩ := h4
    exact ⟨[i, i, i, i], rfl, list_count_4_same_le hi, by simp [v4_mul_self]⟩
  · by_cases h22 : ∃ i j : Fin 4, i ≠ j ∧ 2 ≤ a i ∧ 2 ≤ a j
    · obtain ⟨i, j, hij, hi, hj⟩ := h22
      exact ⟨[i, i, j, j], rfl, list_count_22_le hij hi hj, by simp [v4_mul_self]⟩
    · have hlt4 : ∀ i : Fin 4, a i ≤ 3 := fun i => by by_contra hc; exact h4 ⟨i, by omega⟩
      have h01 : ¬(2 ≤ a 0 ∧ 2 ≤ a 1) := fun ⟨x, y⟩ => h22 ⟨0, 1, by decide, x, y⟩
      have h02 : ¬(2 ≤ a 0 ∧ 2 ≤ a 2) := fun ⟨x, y⟩ => h22 ⟨0, 2, by decide, x, y⟩
      have h03 : ¬(2 ≤ a 0 ∧ 2 ≤ a 3) := fun ⟨x, y⟩ => h22 ⟨0, 3, by decide, x, y⟩
      have h12 : ¬(2 ≤ a 1 ∧ 2 ≤ a 2) := fun ⟨x, y⟩ => h22 ⟨1, 2, by decide, x, y⟩
      have h13 : ¬(2 ≤ a 1 ∧ 2 ≤ a 3) := fun ⟨x, y⟩ => h22 ⟨1, 3, by decide, x, y⟩
      have h23 : ¬(2 ≤ a 2 ∧ 2 ≤ a 3) := fun ⟨x, y⟩ => h22 ⟨2, 3, by decide, x, y⟩
      have ha0 := hlt4 0; have ha1 := hlt4 1; have ha2 := hlt4 2; have ha3 := hlt4 3
      refine ⟨[0, 1, 2, 3], rfl, fun k => ?_, by simp [← mul_assoc, v4Elem_prod_nonid_eq_one]⟩
      rw [fin4_list0123_count]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> omega

private theorem v4_len6_indices (a : Fin 4 → ℕ) (h : 8 ≤ a 0 + a 1 + a 2 + a 3) :
    ∃ L : List (Fin 4), L.length = 6 ∧ (∀ i, L.count i ≤ a i) ∧ (L.map v4Elem).prod = 1 := by
  obtain ⟨i, hi⟩ := fin4_exists_ge_two_of_sum_ge_five a (by omega)
  let a' : Fin 4 → ℕ := fun k => a k - if k = i then 2 else 0
  have hsum' : 6 ≤ a' 0 + a' 1 + a' 2 + a' 3 := by
    have := fin4_sub_single_sum a i hi
    dsimp [a'] at *; omega
  obtain ⟨L', hL'len, hL'cnt, hL'prod⟩ := v4_len4_indices a' hsum'
  refine ⟨i :: i :: L', by simp [hL'len], fun k => ?_, by simp [v4_mul_self, hL'prod]⟩
  have hk := hL'cnt k
  simp only [List.count_cons, beq_iff_eq]
  dsimp [a'] at hk
  by_cases hki : i = k
  · subst hki; simp at hk ⊢; omega
  · simp only [Ne.symm hki, ↓reduceIte, Nat.sub_zero] at hk; simp [hki, hk]

private theorem v4_size7_len6_or_all_len4 (a : Fin 4 → ℕ)
    (h : a 0 + a 1 + a 2 + a 3 = 7) :
    (∃ L : List (Fin 4), L.length = 6 ∧ (∀ i, L.count i ≤ a i) ∧ (L.map v4Elem).prod = 1) ∨
    (∀ v : Fin 4, ∃ L : List (Fin 4), L.length = 4 ∧ (∀ i, L.count i ≤ a i) ∧
      (L.map v4Elem).prod = v4Elem v) := by
  by_cases hpar : (a 0 / 2) + (a 1 / 2) + (a 2 / 2) + (a 3 / 2) ≥ 3
  · left
    let n0 := min (a 0 / 2) 3
    let n1 := min (a 1 / 2) (3 - n0)
    let n2 := min (a 2 / 2) (3 - n0 - n1)
    let n3 := 3 - n0 - n1 - n2
    let L : List (Fin 4) :=
      List.replicate (2 * n0) 0 ++ List.replicate (2 * n1) 1 ++
      List.replicate (2 * n2) 2 ++ List.replicate (2 * n3) 3
    refine ⟨L, ?_, fun k => ?_, ?_⟩
    · simp only [L, List.length_append, List.length_replicate]; dsimp [n0, n1, n2, n3]; omega
    · rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;>
        (simp [L, List.count_append, List.count_replicate]; dsimp [n0, n1, n2, n3]; omega)
    · rw [list_v4_prod_eq_count_prod]
      have hc0 : L.count 0 = 2 * n0 := by simp [L, List.count_append, List.count_replicate]
      have hc1 : L.count 1 = 2 * n1 := by simp [L, List.count_append, List.count_replicate]
      have hc2 : L.count 2 = 2 * n2 := by simp [L, List.count_append, List.count_replicate]
      have hc3 : L.count 3 = 2 * n3 := by simp [L, List.count_append, List.count_replicate]
      simp [hc0, hc1, hc2, hc3, Nat.mul_mod_right]
  · right
    obtain ⟨x₀, x₁, x₂, x₃, hdist, hx0, hx1, hx2, hcase⟩ := fin4_sum_seven_structure a h hpar
    intro v
    rcases hcase with ⟨hx0_3, hx3_0⟩ | hx3_2
    · have key3 : ∀ y₀ y₁ y₂ w : Fin 4, y₀ ≠ y₁ → y₀ ≠ y₂ → y₁ ≠ y₂ →
          (v4Elem y₀ * v4Elem y₀ * v4Elem y₀ * v4Elem y₁ = v4Elem w ∨
           v4Elem y₀ * v4Elem y₀ * v4Elem y₀ * v4Elem y₂ = v4Elem w ∨
           v4Elem y₀ * v4Elem y₀ * v4Elem y₁ * v4Elem y₂ = v4Elem w ∨
           w = 0) := by
        intro y₀ y₁ y₂ w d01 d02 d12; revert y₀ y₁ y₂ w d01 d02 d12; decide
      have hv0 : ∃ L : List (Fin 4), L.length = 4 ∧ (∀ i, L.count i ≤ a i) ∧
          (L.map v4Elem).prod = 1 := by
        have hsum4 := fin4_four_sum x₀ x₁ x₂ x₃ hdist a
        have hsum3 : a x₀ + a x₁ + a x₂ = 7 := by omega
        by_cases hx0_4 : 4 ≤ a x₀
        · exact ⟨[x₀, x₀, x₀, x₀], rfl, list_count_4_same_le hx0_4, by simp [v4_mul_self]⟩
        · have hx12 : 2 ≤ a x₁ ∨ 2 ≤ a x₂ := by omega
          rcases hx12 with hx1_2 | hx2_2
          · exact ⟨[x₀, x₀, x₁, x₁], rfl, list_count_22_le hdist.1 (by omega) hx1_2,
              by simp [v4_mul_self]⟩
          · exact ⟨[x₀, x₀, x₂, x₂], rfl, list_count_22_le hdist.2.1 (by omega) hx2_2,
              by simp [v4_mul_self]⟩
      rcases key3 x₀ x₁ x₂ v hdist.1 hdist.2.1 hdist.2.2.2.1 with hp | hp | hp | rfl
      · exact ⟨[x₀, x₀, x₀, x₁], rfl, list_count_31_le hdist.1 hx0_3 hx1, by simpa [← mul_assoc] using hp⟩
      · exact ⟨[x₀, x₀, x₀, x₂], rfl, list_count_31_le hdist.2.1 hx0_3 hx2, by simpa [← mul_assoc] using hp⟩
      · exact ⟨[x₀, x₀, x₁, x₂], rfl, list_count_211_le hdist.1 hdist.2.1 hdist.2.2.2.1 (by omega) hx1 hx2,
          by simpa [← mul_assoc] using hp⟩
      · exact hv0
    · have key4 : ∀ y₀ y₁ y₂ y₃ w : Fin 4,
          (y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) →
          (v4Elem y₃ * v4Elem y₃ * v4Elem y₀ * v4Elem y₁ = v4Elem w ∨
           v4Elem y₃ * v4Elem y₃ * v4Elem y₀ * v4Elem y₂ = v4Elem w ∨
           v4Elem y₃ * v4Elem y₃ * v4Elem y₁ * v4Elem y₂ = v4Elem w ∨
           w = 0) := by
        intro y₀ y₁ y₂ y₃ w hd; revert y₀ y₁ y₂ y₃ w hd; decide
      rcases key4 x₀ x₁ x₂ x₃ v hdist with hp | hp | hp | rfl
      · exact ⟨[x₃, x₃, x₀, x₁], rfl,
          list_count_211_le hdist.2.2.1.symm hdist.2.2.2.2.1.symm hdist.1 hx3_2 hx0 hx1,
          by simpa [← mul_assoc] using hp⟩
      · exact ⟨[x₃, x₃, x₀, x₂], rfl,
          list_count_211_le hdist.2.2.1.symm hdist.2.2.2.2.2.symm hdist.2.1 hx3_2 hx0 hx2,
          by simpa [← mul_assoc] using hp⟩
      · exact ⟨[x₃, x₃, x₁, x₂], rfl,
          list_count_211_le hdist.2.2.2.2.1.symm hdist.2.2.2.2.2.symm hdist.2.2.2.1 hx3_2 hx1 hx2,
          by simpa [← mul_assoc] using hp⟩
      · refine ⟨[0, 1, 2, 3], rfl, fun i => ?_, by simp [← mul_assoc, v4Elem_prod_nonid_eq_one]⟩
        rw [fin4_list0123_count i]
        rcases fin4_exhaust_distinct x₀ x₁ x₂ x₃ hdist i with rfl | rfl | rfl | rfl <;> omega

private theorem coe_list_eq_of_count {α : Type*} [BEq α] [LawfulBEq α] {L₁ L₂ : List α}
    (h : ∀ x, L₁.count x = L₂.count x) : (L₁ : Multiset α) = (L₂ : Multiset α) :=
  Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr h)

private theorem list_count_eq_of_coe_eq {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h : (L₁ : Multiset α) = (L₂ : Multiset α)) : ∀ m, L₁.count m = L₂.count m := fun m => by
  rw [← Multiset.coe_count, ← Multiset.coe_count, h]

private theorem c1_triple_distinct_list (i j k v : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    ∃ L : List (Fin 4), L.length = 3 ∧ (∀ m, L.count m ≤ [i, j, k].count m) ∧
      (L.map c1Elem).prod = v4Elem v := by
  have mk : ∀ L : List (Fin 4), (∀ m, L.count m = [i, j, k].count m) →
      (L.map c1Elem).prod = v4Elem v → L.length = 3 →
      ∃ L' : List (Fin 4), L'.length = 3 ∧ (∀ m, L'.count m ≤ [i, j, k].count m) ∧
        (L'.map c1Elem).prod = v4Elem v := fun L hcnt hprod hlen =>
    ⟨L, hlen, fun m => (hcnt m).le, hprod⟩
  rcases c1_triple_distinct_disj i j k v hij hik hjk with h | h | h | h | h | h
  · exact mk [i, j, k] (fun _ => rfl) (by simpa [← mul_assoc] using h) rfl
  · exact mk [i, k, j] (fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
      (by simpa [← mul_assoc] using h) rfl
  · exact mk [j, i, k] (fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
      (by simpa [← mul_assoc] using h) rfl
  · exact mk [j, k, i] (fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
      (by simpa [← mul_assoc] using h) rfl
  · exact mk [k, i, j] (fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
      (by simpa [← mul_assoc] using h) rfl
  · exact mk [k, j, i] (fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
      (by simpa [← mul_assoc] using h) rfl

private theorem c1_triple_two_one_list (i j v : Fin 4) (hij : i ≠ j) (hv : v ≠ 0) :
    ∃ L : List (Fin 4), L.length = 3 ∧ (∀ m, L.count m ≤ [i, i, j].count m) ∧
      (L.map c1Elem).prod = v4Elem v := by
  rcases c1_triple_two_one_disj i j v hij hv with h | h | h
  · exact ⟨[i, i, j], rfl, fun _ => le_rfl, by simpa [← mul_assoc] using h⟩
  · exact ⟨[i, j, i], rfl, fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega,
      by simpa [← mul_assoc] using h⟩
  · exact ⟨[j, i, i], rfl, fun m => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega,
      by simpa [← mul_assoc] using h⟩

private theorem fin4_two_one_le {f : Fin 4 → ℕ} {a b : Fin 4} (hab : a ≠ b)
    (ha : 2 ≤ f a) (hb : 1 ≤ f b) : ∀ m, [a, a, b].count m ≤ f m :=
  list_count_21_le hab ha hb

private theorem c1_triple_cases (b : Fin 4 → ℕ) (hb : 3 ≤ b 0 + b 1 + b 2 + b 3) :
    (∃ i : Fin 4, 3 ≤ b i ∧ ∀ j, j ≠ i → b j = 0) ∨
    (∃ i j : Fin 4, i ≠ j ∧ b i = 2 ∧ 1 ≤ b j ∧ b j ≤ 2 ∧ ∀ k, k ≠ i → k ≠ j → b k = 0) ∨
    (∀ v : Fin 4, ∃ L : List (Fin 4), L.length = 3 ∧ (∀ m, L.count m ≤ b m) ∧
      (L.map c1Elem).prod = v4Elem v) := by
  rcases fin4_support_trichotomy b (by omega) with
    ⟨i, hi⟩ | ⟨i, j, hij, hi, hj, hrest⟩ | ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  · left
    have := fin4_single_sum b hi
    exact ⟨i, by omega, hi⟩
  · have hbi_ge3 : 3 ≤ b i ∨ 3 ≤ b j ∨ (b i ≤ 2 ∧ b j ≤ 2) := by omega
    rcases hbi_ge3 with hi3 | hj3 | ⟨hi2, hj2⟩
    · right; right; intro v
      by_cases hv : v = 0
      · subst hv; exact ⟨[i, i, i], rfl, list_count_3_same_le hi3, by simp [← mul_assoc, c1_cube]⟩
      · obtain ⟨L, hlen, hcnt, hprod⟩ := c1_triple_two_one_list i j v hij hv
        exact ⟨L, hlen, fun m => (hcnt m).trans (list_count_21_le hij (by omega) hj m), hprod⟩
    · right; right; intro v
      by_cases hv : v = 0
      · subst hv; exact ⟨[j, j, j], rfl, list_count_3_same_le hj3, by simp [← mul_assoc, c1_cube]⟩
      · obtain ⟨L, hlen, hcnt, hprod⟩ := c1_triple_two_one_list j i v hij.symm hv
        exact ⟨L, hlen, fun m => (hcnt m).trans (list_count_21_le hij.symm (by omega) hi m), hprod⟩
    · right; left
      have hsum_ij := (fin4_two_sum hij b hrest).symm
      by_cases hbi2 : b i = 2
      · exact ⟨i, j, hij, hbi2, hj, hj2, hrest⟩
      · have hbj2 : b j = 2 := by omega
        exact ⟨j, i, hij.symm, hbj2, hi, by omega, fun k kj ki => hrest k ki kj⟩
  · right; right; intro v
    obtain ⟨L, hlen, hcnt, hprod⟩ := c1_triple_distinct_list i j k v hij hik hjk
    exact ⟨L, hlen, fun m => (hcnt m).trans (list_count_111_le hij hik hjk hi hj hk m), hprod⟩

private theorem c1_len3_indices (b : Fin 4 → ℕ) (hb : 5 ≤ b 0 + b 1 + b 2 + b 3) :
    ∃ L : List (Fin 4), L.length = 3 ∧ (∀ m, L.count m ≤ b m) ∧ (L.map c1Elem).prod = 1 := by
  rcases c1_triple_cases b (by omega) with ⟨i, hi, _⟩ | ⟨i, j, hij, hbi, _, hbj, hrest⟩ | hfull
  · exact ⟨[i, i, i], rfl, list_count_3_same_le hi, by simp [← mul_assoc, c1_cube]⟩
  · exfalso; have := fin4_two_sum hij b hrest; omega
  · exact hfull 0

/-- Any length-`6` multiset over `C₁` outside the `(5, 1)` multiplicity profile yields a
length-`6` product-one sequence by pairing equal `V₄`-valued triples or squaring `c₁(i)^3 = 1`. -/
private theorem exists_c1_len6_prod_one_of_not_five_one (b : Fin 4 → ℕ) (hb : b 0 + b 1 + b 2 + b 3 = 6)
    (hnot : ¬ ∃ i j : Fin 4, i ≠ j ∧ b i = 5 ∧ b j = 1) :
    ∃ L : List (Fin 4), L.length = 6 ∧ (∀ m, L.count m ≤ b m) ∧ (L.map c1Elem).prod = 1 := by
  by_cases h6 : ∃ i : Fin 4, b i = 6
  · obtain ⟨i, hi⟩ := h6
    exact ⟨[i, i, i, i, i, i], rfl, list_count_6_same_le hi.ge, by simpa using c1_six_prod i⟩
  · by_cases h5 : ∃ i : Fin 4, b i = 5
    · obtain ⟨i, hi⟩ := h5
      exfalso
      obtain ⟨j, hji, hj⟩ := fin4_exists_ne_pos b i (by omega)
      have hbj1 : b j = 1 := by
        rcases fin4_cases_eq i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases_eq j with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hji | omega
      exact hnot ⟨i, j, hji.symm, hi, hbj1⟩
    · by_cases h4 : ∃ i : Fin 4, b i = 4
      · obtain ⟨i, hi⟩ := h4
        by_cases h2 : ∃ j : Fin 4, j ≠ i ∧ b j = 2
        · obtain ⟨j, hji, hj⟩ := h2
          obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i j 1 hji.symm (by decide)
          refine ⟨L₁ ++ L₁, by simp [hL₁len], list_count_append_le fun m => ?_,
            by rw [List.map_append, List.prod_append, hL₁prod, v4_mul_self]⟩
          have hm := hL₁cnt m
          rw [fin4_count21] at hm
          by_cases mi : m = i <;> by_cases mj : m = j
          · exact absurd (mi.symm.trans mj) hji.symm
          · subst mi; simp [mj] at hm ⊢; omega
          · subst mj; simp [mi] at hm ⊢; omega
          · simp [mi, mj] at hm ⊢; omega
        · have hle1 : ∀ j : Fin 4, j ≠ i → b j ≤ 1 := fun j hji => by
            by_contra hh
            have hlt5 : b j ≤ 2 := by
              rcases fin4_cases_eq i with rfl | rfl | rfl | rfl <;>
              rcases fin4_cases_eq j with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hji | omega
            exact h2 ⟨j, hji, by omega⟩
          obtain ⟨j, k, hji, hki, hjk, hj, hk⟩ := fin4_exists_two_ne_pos_of_le_one b i hle1 (by omega)
          obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i j 1 hji.symm (by decide)
          obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := c1_triple_two_one_list i k 1 hki.symm (by decide)
          refine ⟨L₁ ++ L₂, by simp [hL₁len, hL₂len], list_count_append_le fun m => ?_,
            by rw [List.map_append, List.prod_append, hL₁prod, hL₂prod, v4_mul_self]⟩
          have hm1 := hL₁cnt m; have hm2 := hL₂cnt m
          rw [fin4_count21] at hm1 hm2
          by_cases mi : m = i
          · subst mi; simp [hji.symm, hki.symm] at hm1 hm2; omega
          · by_cases mj : m = j
            · subst mj; simp [mi, hjk] at hm1 hm2; omega
            · by_cases mk : m = k
              · subst mk; simp [mi, mj] at hm1 hm2; omega
              · simp [mi, mj, mk] at hm1 hm2; omega
      · by_cases h3 : ∃ i : Fin 4, b i = 3
        · obtain ⟨i, hi⟩ := h3
          let b' : Fin 4 → ℕ := fun k => if k = i then 0 else b k
          have hb' : 3 ≤ b' 0 + b' 1 + b' 2 + b' 3 := by
            rcases fin4_cases_eq i with rfl | rfl | rfl | rfl <;> simp [b'] <;> omega
          rcases c1_triple_cases b' hb' with ⟨j, hj, _⟩ | ⟨j, k, hjk, hbj, hbk1, _, _⟩ | hfull
          · have hji : j ≠ i := by rintro rfl; simp [b'] at hj
            have hbj3 : 3 ≤ b j := by simpa [b', hji] using hj
            exact ⟨[i, i, i, j, j, j], rfl,
              list_count_append_le (L₁ := [i, i, i]) (L₂ := [j, j, j]) fun m => by
                have hi3 := list_count_3_same_le hi.ge m
                have hj3 := list_count_3_same_le hbj3 m
                by_cases mi : m = i
                · subst mi
                  have h0 : [j, j, j].count m = 0 := by simp [hji]
                  rw [h0, add_zero]
                  exact hi3
                · have h0 : [i, i, i].count m = 0 := by simp [Ne.symm mi]
                  rw [h0, zero_add]
                  exact hj3,
              by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; calc
                c1Elem i * (c1Elem i * (c1Elem i * (c1Elem j * (c1Elem j * c1Elem j))))
                    = (c1Elem i * c1Elem i * c1Elem i) * (c1Elem j * c1Elem j * c1Elem j) := by group
                _ = 1 := by rw [c1_cube i, c1_cube j, one_mul]⟩
          · have hji : j ≠ i := by rintro rfl; simp [b'] at hbj
            have hki : k ≠ i := by rintro rfl; simp [b'] at hbk1
            obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i j 1 hji.symm (by decide)
            obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := c1_triple_distinct_list i j k 1 hji.symm hki.symm hjk
            refine ⟨L₁ ++ L₂, by simp [hL₁len, hL₂len], list_count_append_le fun m => ?_,
              by rw [List.map_append, List.prod_append, hL₁prod, hL₂prod, v4_mul_self]⟩
            have hm1 := hL₁cnt m; have hm2 := hL₂cnt m
            rw [fin4_count21] at hm1; rw [fin4_count111] at hm2
            have hbj' : b j = 2 := by simpa [b', hji] using hbj
            have hbk' : 1 ≤ b k := by simpa [b', hki] using hbk1
            by_cases mi : m = i
            · subst mi; simp [hji.symm, hki.symm] at hm1 hm2; omega
            · by_cases mj : m = j
              · subst mj; simp [mi, hjk] at hm1 hm2; omega
              · by_cases mk : m = k
                · subst mk; simp [mi, mj] at hm1 hm2; omega
                · simp [mi, mj, mk] at hm1 hm2; omega
          · obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := hfull 0
            refine ⟨[i, i, i] ++ L₂, by simp [hL₂len], list_count_append_le fun m => ?_, ?_⟩
            · have hm2 := hL₂cnt m
              have h3eq : [i, i, i].count m = if m = i then 3 else 0 := by
                by_cases hm : m = i
                · subst hm; simp
                · simp [Ne.symm hm, hm]
              rw [h3eq]
              dsimp [b'] at hm2
              by_cases hm : m = i
              · subst hm; simp at hm2 ⊢; omega
              · simp [hm] at hm2 ⊢; exact hm2
            · rw [List.map_append, List.prod_append, hL₂prod, v4Elem_zero, mul_one]
              simpa [← mul_assoc] using c1_cube i
        · have hle2 : ∀ x : Fin 4, b x ≤ 2 := fun x => by
            by_contra hh
            have hxle : b x ≤ 6 := by rcases fin4_cases_eq x with rfl | rfl | rfl | rfl <;> omega
            have hx : b x = 3 ∨ b x = 4 ∨ b x = 5 ∨ b x = 6 := by omega
            rcases hx with h | h | h | h
            · exact h3 ⟨x, h⟩
            · exact h4 ⟨x, h⟩
            · exact h5 ⟨x, h⟩
            · exact h6 ⟨x, h⟩
          obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ :=
            fin4_exists_three_distinct_pos_of_le_two b hle2 (by omega)
          let b' : Fin 4 → ℕ := fun m => b m - [i, j, k].count m
          have hle_ijk := list_count_111_le hij hik hjk hi hj hk
          have hb'sum : b' 0 + b' 1 + b' 2 + b' 3 = 3 := by
            have hcnt3 : ∀ a b c : Fin 4, [a, b, c].count 0 + [a, b, c].count 1 +
                [a, b, c].count 2 + [a, b, c].count 3 = 3 := by decide
            have := hcnt3 i j k
            have c0 := hle_ijk 0; have c1 := hle_ijk 1; have c2 := hle_ijk 2; have c3 := hle_ijk 3
            dsimp [b']; omega
          obtain ⟨L₂, hL₂len, hL₂cnt⟩ := fin4_arbitrary_list_of_sum_ge b' 3 hb'sum.ge
          have hL₂prod : ∃ v : Fin 4, (L₂.map c1Elem).prod = v4Elem v := by
            rcases hL2 : L₂ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩
            · simp [hL2] at hL₂len
            · simp [hL2] at hL₂len
            · simp [hL2] at hL₂len
            · exact c1_triple_closed x₁ x₂ x₃
            · simp [hL2] at hL₂len
          obtain ⟨v, hv⟩ := hL₂prod
          obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_distinct_list i j k v hij hik hjk
          refine ⟨L₁ ++ L₂, by simp [hL₁len, hL₂len], list_count_append_le fun m => ?_,
            by rw [List.map_append, List.prod_append, hL₁prod, hv, v4_mul_self]⟩
          have := hL₁cnt m; have := hL₂cnt m; have := hle_ijk m
          dsimp [b'] at *; omega

private theorem c1_len6_indices (b : Fin 4 → ℕ) (hb : 7 ≤ b 0 + b 1 + b 2 + b 3) :
    ∃ L : List (Fin 4), L.length = 6 ∧ (∀ m, L.count m ≤ b m) ∧ (L.map c1Elem).prod = 1 := by
  by_cases h6 : ∃ i : Fin 4, 6 ≤ b i
  · obtain ⟨i, hi⟩ := h6
    exact ⟨[i, i, i, i, i, i], rfl, list_count_6_same_le hi, by simpa using c1_six_prod i⟩
  · have hlt6 : ∀ i : Fin 4, b i ≤ 5 := fun i => by by_contra hh; exact h6 ⟨i, by omega⟩
    let d : Fin 4 → ℕ := fun i => min (b i) 4
    have hd_sum : 6 ≤ d 0 + d 1 + d 2 + d 3 := by
      have d0 := hlt6 0; have d1 := hlt6 1; have d2 := hlt6 2; have d3 := hlt6 3
      dsimp [d]; omega
    let c₀ := min (d 0) 6
    let c₁ := min (d 1) (6 - c₀)
    let c₂ := min (d 2) (6 - c₀ - c₁)
    let c₃ := 6 - c₀ - c₁ - c₂
    let c : Fin 4 → ℕ := fun m =>
      if m = 0 then c₀ else if m = 1 then c₁ else if m = 2 then c₂ else c₃
    have hc_sum : c 0 + c 1 + c 2 + c 3 = 6 := by simp [c, c₀, c₁, c₂, c₃]
    have hc_le_d : ∀ m : Fin 4, c m ≤ d m := by
      intro m
      rcases fin4_cases_eq m with rfl | rfl | rfl | rfl
      · simp [c, c₀]
      · simp [c, c₁]
      · simp [c, c₂]
      · simp [c, c₀, c₁, c₂, c₃]; omega
    have hnot51 : ¬ ∃ i j : Fin 4, i ≠ j ∧ c i = 5 ∧ c j = 1 := by
      rintro ⟨i, _, _, hci, _⟩
      have := hc_le_d i
      have : d i ≤ 4 := min_le_right _ _
      omega
    obtain ⟨L, hlen, hcnt, hprod⟩ := exists_c1_len6_prod_one_of_not_five_one c hc_sum hnot51
    refine ⟨L, hlen, fun m => (hcnt m).trans ((hc_le_d m).trans (min_le_left _ _)), hprod⟩

end V4AndC1Helpers

section PairHelpers

private theorem a4_four_perm_counts {i₁ i₂ j₁ j₂ : Fin 4} {L : List A4}
    (hL : (L : Multiset A4) = (([i₁, i₂].map c1Elem ++ [j₁, j₂].map c2Elem : List A4) : Multiset A4)) :
    (∀ m, (L : Multiset A4).count (v4Elem m) = 0) ∧
    (∀ m, (L : Multiset A4).count (c1Elem m) = [i₁, i₂].count m) ∧
    (∀ m, (L : Multiset A4).count (c2Elem m) = [j₁, j₂].count m) := by
  rw [hL]
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← Multiset.coe_add, Multiset.count_add,
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_v4 _ _),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_v4 _ _)]
  · rw [← Multiset.coe_add, Multiset.count_add,
      list_coe_count_map_of_inj c1Elem (fun _ _ h => c1Elem_inj.mp h),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_c1 _ _), add_zero]
  · rw [← Multiset.coe_add, Multiset.count_add,
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_c2 _ _),
      list_coe_count_map_of_inj c2Elem (fun _ _ h => c2Elem_inj.mp h), zero_add]

private theorem pair_noninv_two_list {i₁ j₁ i₂ j₂ : Fin 4}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ L : List A4, L.length = 4 ∧ L.prod = 1 ∧
      (∀ m, (L : Multiset A4).count (v4Elem m) = 0) ∧
      (∀ m, (L : Multiset A4).count (c1Elem m) = [i₁, i₂].count m) ∧
      (∀ m, (L : Multiset A4).count (c2Elem m) = [j₁, j₂].count m) := by
  have mk : ∀ L : List A4,
      (∀ x : A4, L.count x = ([c1Elem i₁, c1Elem i₂, c2Elem j₁, c2Elem j₂] : List A4).count x) →
      L.length = 4 → L.prod = 1 →
      ∃ L' : List A4, L'.length = 4 ∧ L'.prod = 1 ∧
        (∀ m, (L' : Multiset A4).count (v4Elem m) = 0) ∧
        (∀ m, (L' : Multiset A4).count (c1Elem m) = [i₁, i₂].count m) ∧
        (∀ m, (L' : Multiset A4).count (c2Elem m) = [j₁, j₂].count m) := fun L hcnt hlen hprod =>
    ⟨L, hlen, hprod, a4_four_perm_counts (coe_list_eq_of_count hcnt)⟩
  rcases pair_noninv_two_disj i₁ j₁ i₂ j₂ h₁ h₂ with h | h | h | h
  · exact mk [c1Elem i₁, c2Elem j₁, c1Elem i₂, c2Elem j₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c1Elem i₁, c2Elem j₁, c2Elem j₂, c1Elem i₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c2Elem j₁, c1Elem i₁, c1Elem i₂, c2Elem j₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c2Elem j₁, c1Elem i₁, c2Elem j₂, c1Elem i₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)

private theorem pair_noninv_two_subseq {S : Multiset A4} {i₁ j₁ i₂ j₂ : Fin 4}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hb : ∀ m, [i₁, i₂].count m ≤ S.count (c1Elem m))
    (hc : ∀ m, [j₁, j₂].count m ≤ S.count (c2Elem m)) :
    HasOrdSubseq S 4 1 := by
  obtain ⟨L, hlen, hprod, hv, hc1, hc2⟩ := pair_noninv_two_list h₁ h₂
  exact ⟨L, coe_le_of_counts (fun m => by simp [hv m])
    (fun m => by simpa [hc1 m] using hb m) (fun m => by simpa [hc2 m] using hc m), hlen, hprod⟩

private theorem pair_distinct_xor_list {i j₁ j₂ v : Fin 4}
    (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i) (h₁₂ : j₁ ≠ j₂) :
    ∃ L : List A4, L.length = 4 ∧ L.prod = v4Elem v ∧
      (∀ m, (L : Multiset A4).count (v4Elem m) = 0) ∧
      (∀ m, (L : Multiset A4).count (c1Elem m) = [i, i].count m) ∧
      (∀ m, (L : Multiset A4).count (c2Elem m) = [j₁, j₂].count m) := by
  have mk : ∀ L : List A4,
      (∀ x : A4, L.count x = ([c1Elem i, c1Elem i, c2Elem j₁, c2Elem j₂] : List A4).count x) →
      L.length = 4 → L.prod = v4Elem v →
      ∃ L' : List A4, L'.length = 4 ∧ L'.prod = v4Elem v ∧
        (∀ m, (L' : Multiset A4).count (v4Elem m) = 0) ∧
        (∀ m, (L' : Multiset A4).count (c1Elem m) = [i, i].count m) ∧
        (∀ m, (L' : Multiset A4).count (c2Elem m) = [j₁, j₂].count m) := fun L hcnt hlen hprod =>
    ⟨L, hlen, hprod, a4_four_perm_counts (coe_list_eq_of_count hcnt)⟩
  rcases pair_distinct_xor_disj i j₁ j₂ v h₁ h₂ h₁₂ with h | h | h | h
  · exact mk [c1Elem i, c2Elem j₁, c1Elem i, c2Elem j₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c1Elem i, c2Elem j₁, c2Elem j₂, c1Elem i]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c2Elem j₁, c1Elem i, c1Elem i, c2Elem j₂]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)
  · exact mk [c2Elem j₁, c1Elem i, c2Elem j₂, c1Elem i]
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega) rfl (by simpa [mul_assoc] using h)

private theorem a4_triple_v_c1_c2_counts {v i j : Fin 4} {L : List A4}
    (hL : (L : Multiset A4) = (([v].map v4Elem ++ [i].map c1Elem ++ [j].map c2Elem : List A4) : Multiset A4)) :
    (∀ m, (L : Multiset A4).count (v4Elem m) = if m = v then 1 else 0) ∧
    (∀ m, (L : Multiset A4).count (c1Elem m) = if m = i then 1 else 0) ∧
    (∀ m, (L : Multiset A4).count (c2Elem m) = if m = j then 1 else 0) := by
  rw [hL]
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.count_add, Multiset.count_add,
      list_coe_count_map_of_inj v4Elem (fun _ _ h => v4Elem_inj.mp h),
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_v4 _ _),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_v4 _ _)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, add_zero]
    by_cases hm : m = v
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  · rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.count_add, Multiset.count_add,
      list_coe_count_map_disj v4Elem (fun _ => v4_ne_c1 _ _),
      list_coe_count_map_of_inj c1Elem (fun _ _ h => c1Elem_inj.mp h),
      list_coe_count_map_disj c2Elem (fun _ => c2_ne_c1 _ _)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, zero_add, add_zero]
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  · rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.count_add, Multiset.count_add,
      list_coe_count_map_disj v4Elem (fun _ => v4_ne_c2 _ _),
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_c2 _ _),
      list_coe_count_map_of_inj c2Elem (fun _ _ h => c2Elem_inj.mp h)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, zero_add]
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm, Ne.symm hm]

private theorem pair_hits_two_nonid_list {S : Multiset A4} {i j u w : Fin 4}
    (hij : i ≠ j) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w)
    (hcu : 1 ≤ S.count (v4Elem u)) (hcw : 1 ≤ S.count (v4Elem w))
    (hci : 1 ≤ S.count (c1Elem i)) (hcj : 1 ≤ S.count (c2Elem j)) :
    ∃ L : List A4, L.length = 3 ∧ L.prod = 1 ∧
      (∀ m, (L : Multiset A4).count (v4Elem m) ≤ if m = u ∨ m = w then 1 else 0) ∧
      (∀ m, (L : Multiset A4).count (c1Elem m) = if m = i then 1 else 0) ∧
      (∀ m, (L : Multiset A4).count (c2Elem m) = if m = j then 1 else 0) ∧
      (L : Multiset A4) ≤ S := by
  have build : ∀ {v : Fin 4} (hvS : 1 ≤ S.count (v4Elem v)) (hvw : v = u ∨ v = w)
      (L : List A4), L.length = 3 → L.prod = 1 →
      (∀ x : A4, L.count x = ([v4Elem v, c1Elem i, c2Elem j] : List A4).count x) →
      ∃ L' : List A4, L'.length = 3 ∧ L'.prod = 1 ∧
        (∀ m, (L' : Multiset A4).count (v4Elem m) ≤ if m = u ∨ m = w then 1 else 0) ∧
        (∀ m, (L' : Multiset A4).count (c1Elem m) = if m = i then 1 else 0) ∧
        (∀ m, (L' : Multiset A4).count (c2Elem m) = if m = j then 1 else 0) ∧
        (L' : Multiset A4) ≤ S := by
    intro v hvS hvw L hlen hprod hcnt
    obtain ⟨hv, hc1, hc2⟩ := a4_triple_v_c1_c2_counts (v := v) (i := i) (j := j) (coe_list_eq_of_count hcnt)
    refine ⟨L, hlen, hprod, fun m => ?_, hc1, hc2, coe_le_of_counts
      (fun m => by rw [hv m]; split_ifs with hm <;> [(subst hm; exact hvS); exact Nat.zero_le _])
      (fun m => by rw [hc1 m]; split_ifs with hm <;> [(subst hm; exact hci); exact Nat.zero_le _])
      (fun m => by rw [hc2 m]; split_ifs with hm <;> [(subst hm; exact hcj); exact Nat.zero_le _])⟩
    rw [hv m]
    by_cases hmv : m = v
    · subst hmv
      simp [hvw]
    · simp [hmv]
  rcases pair_hits_two_nonid i j u w hij hu hw huw with h | h | h | h
  · exact build hcu (Or.inl rfl) [v4Elem u, c1Elem i, c2Elem j] rfl (by simpa [← mul_assoc] using h) (fun _ => rfl)
  · exact build hcu (Or.inl rfl) [v4Elem u, c2Elem j, c1Elem i] rfl (by simpa [← mul_assoc] using h)
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)
  · exact build hcw (Or.inr rfl) [v4Elem w, c1Elem i, c2Elem j] rfl (by simpa [← mul_assoc] using h) (fun _ => rfl)
  · exact build hcw (Or.inr rfl) [v4Elem w, c2Elem j, c1Elem i] rfl (by simpa [← mul_assoc] using h)
      (fun x => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)

private theorem pair_noninv_shift_ne_one_list (i j v : Fin 4) (hij : i ≠ j) :
    ∃ u : Fin 4, u ≠ 0 ∧ ∃ L : List A4, L.length = 3 ∧ L.prod = v4Elem u ∧
      (∀ m, (L : Multiset A4).count (v4Elem m) = if m = v then 1 else 0) ∧
      (∀ m, (L : Multiset A4).count (c1Elem m) = if m = i then 1 else 0) ∧
      (∀ m, (L : Multiset A4).count (c2Elem m) = if m = j then 1 else 0) := by
  obtain ⟨u, hu, h | h⟩ := pair_noninv_shift_ne_one i j v hij
  · exact ⟨u, hu, [v4Elem v, c1Elem i, c2Elem j], rfl, by simpa [← mul_assoc] using h,
      a4_triple_v_c1_c2_counts rfl⟩
  · exact ⟨u, hu, [v4Elem v, c2Elem j, c1Elem i], rfl, by simpa [← mul_assoc] using h,
      a4_triple_v_c1_c2_counts (coe_list_eq_of_count fun x => by
        simp [List.count_cons, List.count_nil, beq_iff_eq]; omega)⟩

end PairHelpers

section SmallDavenport

private theorem smallDavenport_A4_lower : 4 ≤ smallDavenport A4 := by
  let S : Multiset A4 := {c1Elem 0, c1Elem 0, c1Elem 1, c1Elem 1}
  have hScard : S.card = 4 := by simp [S]
  refine le_trans (le_of_eq hScard.symm) (le_smallDavenport_of_exists ?_)
  rintro ⟨T, hTle, hTne, L, rfl, hLprod⟩
  have hLlen_pos : 1 ≤ L.length := by
    by_contra h0
    have hLnil : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst hLnil; exact hTne rfl
  have hLlen_le : L.length ≤ 4 := by
    have := Multiset.card_le_card hTle; simpa [hScard] using this
  have hcoset : (L.length : ZMod 3) = 0 := by
    have hmem : ∀ x ∈ L, a4Coset x = 1 := fun x hx => by
      have hxS : x ∈ S := Multiset.mem_of_le hTle hx
      simp [S] at hxS; rcases hxS with rfl | rfl <;> simp
    have hsum_aux : ∀ L' : List A4, (∀ x ∈ L', a4Coset x = 1) →
        (L'.map a4Coset).sum = (L'.length : ZMod 3) := by
      intro L' hmem'
      induction L' with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hmem' a (by simp), ih fun y hy => hmem' y (by simp [hy]), add_comm]
    rw [← hsum_aux L hmem, ← a4Coset_list_prod, hLprod, a4Coset_one]
  have hlen3 : L.length = 3 := by
    have hdvd : (3 : ℕ) ∣ L.length := by rwa [← ZMod.natCast_eq_zero_iff]
    omega
  have hc0 : (L : Multiset A4).count (c1Elem 0) ≤ 2 := by
    simpa [S, Multiset.count_cons] using Multiset.le_iff_count.mp hTle (c1Elem 0)
  have hc1 : (L : Multiset A4).count (c1Elem 1) ≤ 2 := by
    simpa [S, Multiset.count_cons] using Multiset.le_iff_count.mp hTle (c1Elem 1)
  have hmem01 : ∀ x ∈ L, x = c1Elem 0 ∨ x = c1Elem 1 := fun x hx => by
    have hxS := Multiset.mem_of_le hTle hx; simp [S] at hxS; rcases hxS with rfl | rfl <;> simp
  rcases hL3 : L with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩
  · rw [hL3] at hlen3; simp at hlen3
  · rw [hL3] at hlen3; simp at hlen3
  · rw [hL3] at hlen3; simp at hlen3
  · rw [hL3] at hLprod hc0 hc1 hmem01
    have h01 := c1_triple_two_one_ne_one 0 1 (by decide)
    have h10 := c1_triple_two_one_ne_one 1 0 (by decide)
    rcases hmem01 x₁ (by simp) with rfl | rfl <;>
    rcases hmem01 x₂ (by simp) with rfl | rfl <;>
    rcases hmem01 x₃ (by simp) with rfl | rfl
    · simp at hc0
    · exact absurd hLprod (by simpa [← mul_assoc] using h01.1)
    · exact absurd hLprod (by simpa [← mul_assoc] using h01.2.1)
    · exact absurd hLprod (by simpa [← mul_assoc] using h10.2.2)
    · exact absurd hLprod (by simpa [← mul_assoc] using h01.2.2)
    · exact absurd hLprod (by simpa [← mul_assoc] using h10.2.1)
    · exact absurd hLprod (by simpa [← mul_assoc] using h10.1)
    · simp at hc1
  · rw [hL3] at hlen3; simp at hlen3

/-- Normalize to `n₁ ≥ n₂` via inversion; after excluding `1 ∈ S`, repeated `V₄` elements,
`v₁v₂v₃ = 1`, `n₁ ≥ 5`, and inverse pairs `(c₁(i), c₂(i))`, only four `(n₀, n₁, n₂)` profiles
remain (`n₂ ≥ 2`, `(2,2,1)`, `(1,3,1)/(1,4,0)/(2,3,0)`, and `(0,4,1)`). -/
private theorem smallDavenport_A4_upper :
    ∀ S : Multiset A4, S.card = 5 → HasNonemptyProductOneSubseq S := by
  intro S hcard
  let n0 := ∑ i : Fin 4, S.count (v4Elem i)
  let n1 := ∑ i : Fin 4, S.count (c1Elem i)
  let n2 := ∑ i : Fin 4, S.count (c2Elem i)
  wlog hn12 : n1 ≥ n2 generalizing S
  · rw [← hasNonemptyProductOneSubseq_map_inv]
    apply this (S.map Inv.inv) (by simpa using hcard)
    simp only [count_map_inv_c1, count_map_inv_c2]
    dsimp [n1, n2] at hn12; omega
  have hsum : n0 + n1 + n2 = 5 := by
    simpa [n0, n1, n2, Fin.sum_univ_four] using (card_eq_sum_a4_counts S).symm.trans hcard
  have hn0_eq : S.count (v4Elem 0) + S.count (v4Elem 1) + S.count (v4Elem 2) +
      S.count (v4Elem 3) = n0 := by simp [n0, Fin.sum_univ_four]
  have hn1_eq : S.count (c1Elem 0) + S.count (c1Elem 1) + S.count (c1Elem 2) +
      S.count (c1Elem 3) = n1 := by simp [n1, Fin.sum_univ_four]
  have hn2_eq : S.count (c2Elem 0) + S.count (c2Elem 1) + S.count (c2Elem 2) +
      S.count (c2Elem 3) = n2 := by simp [n2, Fin.sum_univ_four]
  by_cases ha0 : 1 ≤ S.count (v4Elem 0)
  · exact ⟨{1}, Multiset.singleton_le.mpr (Multiset.count_pos.mp ha0),
      Multiset.singleton_ne_zero 1, isProductOne_singleton_one⟩
  · by_cases hdup : ∃ i : Fin 4, 2 ≤ S.count (v4Elem i)
    · obtain ⟨i, hi⟩ := hdup
      exact hasOrdSubseq_to_nonempty (k := 2) (by omega)
        ⟨[v4Elem i, v4Elem i], list_sub_v4 (list_count_2_same_le hi), rfl, by simp [v4_mul_self]⟩
    · have hlt2 : ∀ i : Fin 4, S.count (v4Elem i) ≤ 1 := fun i => by
        by_contra hh; exact hdup ⟨i, by omega⟩
      by_cases hn0_3 : 3 ≤ n0
      · have h123 : 1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 2) ∧ 1 ≤ S.count (v4Elem 3) := by
          have c0 : S.count (v4Elem 0) = 0 := by omega
          have c1 := hlt2 1; have c2 := hlt2 2; have c3 := hlt2 3; omega
        exact hasOrdSubseq_to_nonempty (k := 3) (by omega)
          ⟨[v4Elem 1, v4Elem 2, v4Elem 3],
           list_sub_v4 (list_count_111_le (by decide) (by decide) (by decide) h123.1 h123.2.1 h123.2.2),
           rfl, by simpa [← mul_assoc] using v4Elem_prod_nonid_eq_one⟩
      · by_cases hn1_5 : 5 ≤ n1
        · obtain ⟨L, hlen, hcnt, hprod⟩ := c1_len3_indices (fun i => S.count (c1Elem i)) (by omega)
          exact hasOrdSubseq_to_nonempty (k := 3) (by omega)
            ⟨L.map c1Elem, list_sub_c1 hcnt, by simp [hlen], hprod⟩
        · by_cases hinv : ∃ i : Fin 4, 1 ≤ S.count (c1Elem i) ∧ 1 ≤ S.count (c2Elem i)
          · obtain ⟨i, hi1, hi2⟩ := hinv
            exact hasOrdSubseq_to_nonempty (k := 2) (by omega)
              ⟨[c1Elem i, c2Elem i], list_sub_c1_c2 (list_count_1_le hi1) (list_count_1_le hi2),
               rfl, by simp [pair_inv]⟩
          · have c1_cancel_u : ∀ u : Fin 4, u ≠ 0 → 1 ≤ S.count (v4Elem u) → 3 ≤ n1 →
                HasNonemptyProductOneSubseq S := by
              intro u hu0 hcu hn1_3
              rcases c1_triple_cases (fun m => S.count (c1Elem m)) (by omega) with
                ⟨i, hi, _⟩ | ⟨i, k, hik, hbi, hbk_lo, _, _⟩ | hfull
              · exact hasOrdSubseq_to_nonempty (k := 3) (by omega)
                  ⟨[c1Elem i, c1Elem i, c1Elem i], list_sub_c1 (list_count_3_same_le hi),
                   rfl, by simp [← mul_assoc, c1_cube]⟩
              · obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i k u hik hu0
                refine hasOrdSubseq_to_nonempty (k := 4) (by omega)
                  ⟨[v4Elem u] ++ L₁.map c1Elem, ?_, by simp [hL₁len], by simp [hL₁prod, v4_mul_self]⟩
                exact list_sub_v4_c1 (list_count_1_le hcu) (fun m => by
                  have hm := hL₁cnt m; rw [fin4_count21] at hm
                  by_cases mi : m = i
                  · subst mi; simp [hik] at hm; exact hm.trans hbi.ge
                  · by_cases mk : m = k
                    · subst mk; simp [mi] at hm; omega
                    · simp [mi, mk] at hm; omega)
              · obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := hfull 0
                exact hasOrdSubseq_to_nonempty (k := 3) (by omega)
                  ⟨L₁.map c1Elem, list_sub_c1 hL₁cnt, by simp [hL₁len], hL₁prod⟩
            by_cases hn2_2 : 2 ≤ n2
            · obtain ⟨i₁, i₂, hi₁, hi₂, hbi⟩ := fin4_pick_two_of_sum_ge_two (fun i => S.count (c1Elem i)) (by omega)
              obtain ⟨j₁, j₂, hj₁, hj₂, hcj⟩ := fin4_pick_two_of_sum_ge_two (fun i => S.count (c2Elem i)) (by omega)
              exact hasOrdSubseq_to_nonempty (k := 4) (by omega)
                (pair_noninv_two_subseq (fun h : i₁ = j₁ => hinv ⟨i₁, hi₁, h ▸ hj₁⟩)
                  (fun h : i₂ = j₂ => hinv ⟨i₂, hi₂, h ▸ hj₂⟩) hbi hcj)
            · by_cases hn2_1 : n2 = 1
              · obtain ⟨j, hj⟩ := fin4_exists_pos_of_sum_ge (fun i => S.count (c2Elem i)) (by omega)
                by_cases hn0_2 : n0 = 2
                · have hc0 : S.count (v4Elem 0) = 0 := by omega
                  obtain ⟨u, w, hu, hw, huw, hcu, hcw⟩ := fin4_exists_two_ne_pos_of_le_one
                    (fun i => S.count (v4Elem i)) 0 (fun y _ => hlt2 y) (by omega)
                  obtain ⟨i, hi⟩ := fin4_exists_pos_of_sum_ge (fun m => S.count (c1Elem m)) (by omega)
                  obtain ⟨L, hlen, hprod, _, _, _, hLle⟩ :=
                    pair_hits_two_nonid_list (fun h : i = j => hinv ⟨i, hi, h ▸ hj⟩) hu hw huw hcu hcw hi hj
                  exact hasOrdSubseq_to_nonempty (k := 3) (by omega) ⟨L, hLle, hlen, hprod⟩
                · by_cases hn0_1 : n0 = 1
                  · have hc0 : S.count (v4Elem 0) = 0 := by omega
                    obtain ⟨u, hu0, hcu⟩ := fin4_exists_ne_pos (fun i => S.count (v4Elem i)) 0 (by omega)
                    exact c1_cancel_u u hu0 hcu (by omega)
                  · have hn1_4 : n1 = 4 := by omega
                    obtain ⟨i, hi⟩ := fin4_exists_pos_of_sum_ge (fun m => S.count (c1Elem m)) (by omega)
                    have hij : i ≠ j := fun h => hinv ⟨i, hi, h ▸ hj⟩
                    obtain ⟨u, hpair⟩ := pair_closed i j
                    have hu_ne : u ≠ 0 := fun hu0' => by
                      subst hu0'
                      exact hij (c1Elem_inj.mp (by rw [← c2_inv j]; exact mul_eq_one_iff_eq_inv.mp hpair))
                    let b' : Fin 4 → ℕ := fun m => S.count (c1Elem m) - if m = i then 1 else 0
                    have hb' : 3 ≤ b' 0 + b' 1 + b' 2 + b' 3 := by
                      have := fin4_sub_single_sum (fun m => S.count (c1Elem m)) i hi
                      dsimp [b'] at *; omega
                    have extract_b' : ∀ L₁ : List (Fin 4), (∀ m, L₁.count m ≤ b' m) →
                        L₁.length = 3 → (L₁.map c1Elem).prod = v4Elem u →
                        HasNonemptyProductOneSubseq S := by
                      intro L₁ hL₁cnt hL₁len hL₁prod
                      apply hasOrdSubseq_to_nonempty (k := 5) (by omega)
                      refine ⟨[c1Elem i, c2Elem j] ++ L₁.map c1Elem, ?_, by simp [hL₁len],
                        by simp [← mul_assoc, hpair, hL₁prod, v4_mul_self]⟩
                      have hperm : (([c1Elem i, c2Elem j] ++ L₁.map c1Elem : List A4) : Multiset A4) =
                          (((i :: L₁).map c1Elem ++ [j].map c2Elem : List A4) : Multiset A4) :=
                        coe_list_eq_of_count fun x => by
                          simp [List.count_cons, List.count_append, beq_iff_eq]
                      rw [hperm]
                      refine list_sub_c1_c2 (L₁ := i :: L₁) (L₂ := [j]) (fun m => ?_) (list_count_1_le hj)
                      have hm := hL₁cnt m; dsimp [b'] at hm
                      simp only [List.count_cons, beq_iff_eq]
                      by_cases hm_i : i = m
                      · subst hm_i; simp at hm ⊢; omega
                      · simp [hm_i]; omega
                    rcases c1_triple_cases b' hb' with
                      ⟨k, hk, _⟩ | ⟨k, l, hkl, hbk, hbl_lo, _, _⟩ | hfull
                    · exact hasOrdSubseq_to_nonempty (k := 3) (by omega)
                        ⟨[c1Elem k, c1Elem k, c1Elem k],
                         list_sub_c1 (list_count_3_same_le (by dsimp [b'] at hk; omega)),
                         rfl, by simp [← mul_assoc, c1_cube]⟩
                    · obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list k l u hkl hu_ne
                      exact extract_b' L₁ (fun m => by
                        have hm := hL₁cnt m; rw [fin4_count21] at hm
                        by_cases mk : m = k
                        · subst mk; simp [hkl] at hm; omega
                        · by_cases ml : m = l
                          · subst ml; simp [mk] at hm; omega
                          · simp [mk, ml] at hm; omega) hL₁len hL₁prod
                    · exact extract_b' (hfull u).choose (hfull u).choose_spec.2.1
                        (hfull u).choose_spec.1 (hfull u).choose_spec.2.2
              · have hc0 : S.count (v4Elem 0) = 0 := by omega
                obtain ⟨u, hu0, hcu⟩ := fin4_exists_ne_pos (fun i => S.count (v4Elem i)) 0 (by omega)
                exact c1_cancel_u u hu0 hcu (by omega)

theorem smallDavenport_A4 : smallDavenport A4 = 4 :=
  le_antisymm (smallDavenport_le_of_forall smallDavenport_A4_upper) smallDavenport_A4_lower

theorem sConst_A4 : sConst A4 = 5 := by
  rw [sConst_eq_smallDavenport_add_one, smallDavenport_A4]

end SmallDavenport

section HarborthConstant

private theorem c2_list_prod_of_c1 {L : List (Fin 4)} {v : Fin 4}
    (h : (L.map c1Elem).prod = v4Elem v) :
    ((L.reverse.map c2Elem).prod = v4Elem v) := by
  have heq : L.reverse.map c2Elem = (L.map c1Elem).reverse.map Inv.inv := by
    simp only [List.map_reverse, List.map_map]; rfl
  rw [heq, list_prod_map_inv_reverse, h, v4_inv]

private theorem c2_six_prod (i : Fin 4) :
    ([c2Elem i, c2Elem i, c2Elem i, c2Elem i, c2Elem i, c2Elem i] : List A4).prod = 1 := by
  have h := c2_list_prod_of_c1 (L := [i, i, i, i, i, i]) (v := 0) (by simpa using c1_six_prod i)
  simpa using h

private theorem s6_one_x_xinv_x3 {S : Multiset A4} (x : Fin 4)
    (ha0 : 1 ≤ S.count (v4Elem 0))
    (hx : 4 ≤ S.count (c1Elem x))
    (hcx : 1 ≤ S.count (c2Elem x)) :
    HasLenProductOneSubseq 6 S := by
  refine hasOrdSubseq_to_len ⟨[1, c1Elem x, c2Elem x, c1Elem x, c1Elem x, c1Elem x], ?_, rfl, ?_⟩
  · have hperm : (([1, c1Elem x, c2Elem x, c1Elem x, c1Elem x, c1Elem x] : List A4) : Multiset A4) =
        (([0].map v4Elem ++ [x, x, x, x].map c1Elem ++ [x].map c2Elem : List A4) : Multiset A4) :=
      coe_list_eq_of_count fun y => by
        simp [List.count_cons, beq_iff_eq]; omega
    rw [hperm]
    exact list_sub_v4_c1_c2 (L₀ := [0]) (L₁ := [x, x, x, x]) (L₂ := [x])
      (list_count_1_le ha0) (list_count_4_same_le hx) (list_count_1_le hcx)
  · simp only [List.prod_cons, List.prod_nil, mul_one, one_mul]
    calc
      c1Elem x * (c2Elem x * (c1Elem x * (c1Elem x * c1Elem x)))
          = (c1Elem x * c2Elem x) * (c1Elem x * c1Elem x * c1Elem x) := by group
      _ = 1 := by rw [pair_inv, c1_cube, one_mul]

private theorem s6_vv_xy_xy {S : Multiset A4} {v : Fin 4} (x y : Fin 4)
    (hv : 2 ≤ S.count (v4Elem v))
    (hx : 2 ≤ S.count (c1Elem x))
    (hy : 2 ≤ S.count (c2Elem y)) :
    HasLenProductOneSubseq 6 S := by
  refine hasOrdSubseq_to_len
    ⟨[v4Elem v, v4Elem v, c1Elem x, c2Elem y, c1Elem x, c2Elem y], ?_, rfl, ?_⟩
  · have hperm : (([v4Elem v, v4Elem v, c1Elem x, c2Elem y, c1Elem x, c2Elem y] : List A4) : Multiset A4) =
        (([v, v].map v4Elem ++ [x, x].map c1Elem ++ [y, y].map c2Elem : List A4) : Multiset A4) :=
      coe_list_eq_of_count fun z => by
        simp [List.count_cons, beq_iff_eq]; omega
    rw [hperm]
    exact list_sub_v4_c1_c2 (L₀ := [v, v]) (L₁ := [x, x]) (L₂ := [y, y])
      (list_count_2_same_le hv) (list_count_2_same_le hx) (list_count_2_same_le hy)
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    calc
      v4Elem v * (v4Elem v * (c1Elem x * (c2Elem y * (c1Elem x * c2Elem y))))
          = (v4Elem v * v4Elem v) * ((c1Elem x * c2Elem y) * (c1Elem x * c2Elem y)) := by group
      _ = 1 := by rw [v4_mul_self, pair_same_sq, one_mul]

private theorem v4_triple_ne_one_of_ge4_ne_const0 (a : Fin 4 → ℕ)
    (hsum : 4 ≤ a 0 + a 1 + a 2 + a 3) (hne : ∃ u : Fin 4, u ≠ 0 ∧ 1 ≤ a u) :
    ∃ v : Fin 4, v ≠ 0 ∧ ∃ L : List (Fin 4), L.length = 3 ∧ (∀ i, L.count i ≤ a i) ∧
      (L.map v4Elem).prod = v4Elem v := by
  by_cases h3 : ∃ i : Fin 4, i ≠ 0 ∧ 3 ≤ a i
  · obtain ⟨i, hi0, hi3⟩ := h3
    exact ⟨i, hi0, [i, i, i], rfl, list_count_3_same_le hi3, by simp [v4_mul_self]⟩
  · by_cases h2 : ∃ i : Fin 4, i ≠ 0 ∧ 2 ≤ a i
    · obtain ⟨i, hi0, hi2⟩ := h2
      have hlt3 : a i ≤ 2 := by by_contra hh; exact h3 ⟨i, hi0, by omega⟩
      by_cases ha0_2 : 2 ≤ a 0
      · exact ⟨i, hi0, [0, 0, i], rfl, list_count_21_le hi0.symm ha0_2 (by omega), by simp⟩
      · have hk : ∃ k : Fin 4, k ≠ 0 ∧ k ≠ i ∧ 1 ≤ a k := by
          rcases fin4_cases_eq i with rfl | rfl | rfl | rfl
          · exact absurd rfl hi0
          · have : 1 ≤ a 2 ∨ 1 ≤ a 3 := by omega
            rcases this with h | h <;> [exact ⟨2, by decide, by decide, h⟩; exact ⟨3, by decide, by decide, h⟩]
          · have : 1 ≤ a 1 ∨ 1 ≤ a 3 := by omega
            rcases this with h | h <;> [exact ⟨1, by decide, by decide, h⟩; exact ⟨3, by decide, by decide, h⟩]
          · have : 1 ≤ a 1 ∨ 1 ≤ a 2 := by omega
            rcases this with h | h <;> [exact ⟨1, by decide, by decide, h⟩; exact ⟨2, by decide, by decide, h⟩]
        obtain ⟨k, hk0, hki, hak⟩ := hk
        exact ⟨k, hk0, [i, i, k], rfl, list_count_21_le hki.symm hi2 hak, by simp [← mul_assoc, v4_mul_self]⟩
    · have hle1 : ∀ i : Fin 4, i ≠ 0 → a i ≤ 1 := fun i hi => by
        by_contra hh; exact h2 ⟨i, hi, by omega⟩
      have ha1 := hle1 1 (by decide); have ha2 := hle1 2 (by decide); have ha3 := hle1 3 (by decide)
      by_cases ha0_2 : 2 ≤ a 0
      · obtain ⟨u, hu0, hau⟩ := hne
        exact ⟨u, hu0, [0, 0, u], rfl, list_count_21_le hu0.symm ha0_2 hau, by simp⟩
      · exact ⟨3, by decide, [0, 1, 2], rfl,
          list_count_111_le (by decide) (by decide) (by decide) (by omega) (by omega) (by omega),
          by simpa [← mul_assoc] using (by decide : v4Elem 0 * v4Elem 1 * v4Elem 2 = v4Elem 3)⟩

private theorem pair_nonid_plus_x3 {S : Multiset A4} {i j x u w : Fin 4}
    (hij : i ≠ j) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w)
    (hcu : 1 ≤ S.count (v4Elem u)) (hcw : 1 ≤ S.count (v4Elem w))
    (hci : 1 ≤ S.count (c1Elem i)) (hcj : 1 ≤ S.count (c2Elem j))
    (hcx : 3 + (if x = i then 1 else 0) ≤ S.count (c1Elem x)) :
    HasLenProductOneSubseq 6 S := by
  obtain ⟨Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2, _⟩ :=
    pair_hits_two_nonid_list hij hu hw huw hcu hcw hci hcj
  refine hasOrdSubseq_to_len ⟨Lp ++ [c1Elem x, c1Elem x, c1Elem x], ?_,
    by simp [hLplen], by simp [hLpprod, ← mul_assoc, c1_cube]⟩
  apply coe_le_of_counts <;> intro m
  · rw [← Multiset.coe_add, Multiset.count_add,
      show ([c1Elem x, c1Elem x, c1Elem x] : List A4) = ([x, x, x] : List (Fin 4)).map c1Elem from rfl,
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_v4 _ _) [x, x, x], add_zero]
    have hm := hLpv m; split_ifs at hm with huw'
    · rcases huw' with rfl | rfl <;> omega
    · omega
  · rw [← Multiset.coe_add, Multiset.count_add]
    have hL := hLpc1 m
    have h3 : (([c1Elem x, c1Elem x, c1Elem x] : List A4) : Multiset A4).count (c1Elem m) =
        if m = x then 3 else 0 := by
      simp only [coe_cons_count, coe_nil_count, c1Elem_inj]; by_cases hm : m = x <;> simp [hm]
    rw [h3]
    by_cases mx : m = x
    · subst mx
      by_cases mxi : m = i
      · subst mxi; simp at hL hcx ⊢; omega
      · simp [mxi] at hL hcx ⊢; omega
    · by_cases mi : m = i
      · subst mi; simp [mx] at hL ⊢; omega
      · simp [mx, mi] at hL ⊢; omega
  · rw [← Multiset.coe_add, Multiset.count_add, hLpc2 m,
      show ([c1Elem x, c1Elem x, c1Elem x] : List A4) = ([x, x, x] : List (Fin 4)).map c1Elem from rfl,
      list_coe_count_map_disj c1Elem (fun _ => c1_ne_c2 _ _) [x, x, x], add_zero]
    split_ifs with mj
    · subst mj; exact hcj
    · omega

private theorem two_ones_plus_pair2 {S : Multiset A4}
    (ha0 : 2 ≤ S.count (v4Elem 0)) {i₁ i₂ j₁ j₂ : Fin 4}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hc1 : ∀ m, [i₁, i₂].count m ≤ S.count (c1Elem m))
    (hc2 : ∀ m, [j₁, j₂].count m ≤ S.count (c2Elem m)) :
    HasLenProductOneSubseq 6 S := by
  obtain ⟨Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2⟩ := pair_noninv_two_list h₁ h₂
  refine hasOrdSubseq_to_len ⟨[1, 1] ++ Lp, ?_, by simp [hLplen], by simp [hLpprod]⟩
  apply coe_le_of_counts <;> intro m
  · rw [← Multiset.coe_add, Multiset.count_add, hLpv m, add_zero,
      show ([1, 1] : List A4) = ([0, 0] : List (Fin 4)).map v4Elem by simp [v4Elem_zero],
      list_coe_count_map_of_inj v4Elem (fun _ _ h => v4Elem_inj.mp h)]
    exact list_count_2_same_le (f := fun i => S.count (v4Elem i)) ha0 m
  · rw [← Multiset.coe_add, Multiset.count_add, hLpc1 m,
      show ([1, 1] : List A4) = ([0, 0] : List (Fin 4)).map v4Elem by simp [v4Elem_zero],
      list_coe_count_map_disj v4Elem (fun _ => v4_ne_c1 _ _), zero_add]
    exact hc1 m
  · rw [← Multiset.coe_add, Multiset.count_add, hLpc2 m,
      show ([1, 1] : List A4) = ([0, 0] : List (Fin 4)).map v4Elem by simp [v4Elem_zero],
      list_coe_count_map_disj v4Elem (fun _ => v4_ne_c2 _ _), zero_add]
    exact hc2 m

private theorem exists_len_six_prod_one_of_v4_eq_one_and_balanced_c1_c2 {S : Multiset A4}
    (hn0 : ∑ i : Fin 4, S.count (v4Elem i) = 2)
    (hn1 : ∑ i : Fin 4, S.count (c1Elem i) = 6)
    (hn2 : ∑ i : Fin 4, S.count (c2Elem i) = 2) :
    HasLenProductOneSubseq 6 S := by
  by_cases h51 : ∃ i j : Fin 4, i ≠ j ∧ S.count (c1Elem i) = 5 ∧ S.count (c1Elem j) = 1
  · obtain ⟨x, y, hxy, hbx5, hby1⟩ := h51
    by_cases hz : ∃ z : Fin 4, z ≠ x ∧ 1 ≤ S.count (c2Elem z)
    · obtain ⟨z, hzx, hcz⟩ := hz
      obtain ⟨v, hv⟩ := fin4_exists_pos_of_sum_ge (fun i => S.count (v4Elem i))
        (by rw [Fin.sum_univ_four] at hn0; omega)
      obtain ⟨u, hu0, Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2⟩ :=
        pair_noninv_shift_ne_one_list x z v hzx.symm
      obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list x y u hxy hu0
      refine hasOrdSubseq_to_len ⟨Lp ++ L₁.map c1Elem, ?_, by simp [hLplen, hL₁len],
        by simp [hLpprod, hL₁prod, v4_mul_self]⟩
      apply coe_le_of_counts <;> intro m <;> rw [← Multiset.coe_add, Multiset.count_add]
      · rw [hLpv m, list_coe_count_map_disj c1Elem (fun _ => c1_ne_v4 _ _), add_zero]
        split_ifs with hm <;> [(subst hm; exact hv); exact Nat.zero_le _]
      · rw [hLpc1 m, list_coe_count_map_of_inj c1Elem (fun _ _ h => c1Elem_inj.mp h)]
        have hm := hL₁cnt m; rw [fin4_count21] at hm
        by_cases mx : m = x
        · subst mx; simp [hxy] at hm ⊢; omega
        · by_cases my : m = y
          · subst my; simp [mx] at hm ⊢; omega
          · simp [mx, my] at hm ⊢; omega
      · rw [hLpc2 m, list_coe_count_map_disj c1Elem (fun _ => c1_ne_c2 _ _), add_zero]
        split_ifs with hm <;> [(subst hm; exact hcz); exact Nat.zero_le _]
    · have hcx2 : S.count (c2Elem x) = 2 := by
        have hlt : ∀ z : Fin 4, z ≠ x → S.count (c2Elem z) = 0 := fun z hzx => by
          by_contra hh; exact hz ⟨z, hzx, by omega⟩
        have := fin4_single_sum (fun i => S.count (c2Elem i)) hlt
        rw [Fin.sum_univ_four] at hn2; omega
      by_cases ha0 : 1 ≤ S.count (v4Elem 0)
      · exact s6_one_x_xinv_x3 x ha0 (by omega) (by omega)
      · by_cases hdup : ∃ v : Fin 4, 2 ≤ S.count (v4Elem v)
        · obtain ⟨v, hv⟩ := hdup; exact s6_vv_xy_xy x x hv (by omega) (by omega)
        · have hlt2 : ∀ v : Fin 4, S.count (v4Elem v) ≤ 1 := fun v => by
            by_contra hh; exact hdup ⟨v, by omega⟩
          rw [Fin.sum_univ_four] at hn0
          have hc0 : S.count (v4Elem 0) = 0 := by omega
          obtain ⟨u, w, hu, hw, huw, hcu, hcw⟩ := fin4_exists_two_ne_pos_of_le_one
            (fun v => S.count (v4Elem v)) 0 (fun y _ => hlt2 y) (by omega)
          exact pair_nonid_plus_x3 (x := x) hxy.symm hu hw huw hcu hcw (by omega) (by omega) (by split_ifs <;> omega)
  · obtain ⟨L, hlen, hcnt, hprod⟩ := exists_c1_len6_prod_one_of_not_five_one (fun i => S.count (c1Elem i))
      (by simpa [Fin.sum_univ_four] using hn1) h51
    exact hasOrdSubseq_to_len ⟨L.map c1Elem, list_sub_c1 hcnt, by simp [hlen], hprod⟩

private theorem exists_len_six_prod_one_of_c1_all_and_c2_pair {S : Multiset A4}
    (hcard : S.card = 10)
    {x y₁ y₂ : Fin 4} (hy₁₂ : y₁ ≠ y₂)
    (hx_all : ∀ m, m ≠ x → S.count (c1Elem m) = 0)
    (hx_ge : 3 ≤ S.count (c1Elem x)) (hx_le : S.count (c1Elem x) ≤ 5)
    (hy₁ : S.count (c2Elem y₁) = 2)
    (hy₂_lo : 1 ≤ S.count (c2Elem y₂)) (hy₂_hi : S.count (c2Elem y₂) ≤ 2)
    (hy_rest : ∀ m, m ≠ y₁ → m ≠ y₂ → S.count (c2Elem m) = 0) :
    HasLenProductOneSubseq 6 S := by
  let n0 := ∑ i : Fin 4, S.count (v4Elem i)
  let n1 := ∑ i : Fin 4, S.count (c1Elem i)
  let n2 := ∑ i : Fin 4, S.count (c2Elem i)
  have hsum : n0 + n1 + n2 = 10 := by
    simpa [n0, n1, n2, Fin.sum_univ_four] using (card_eq_sum_a4_counts S).symm.trans hcard
  have hn1_eq : n1 = S.count (c1Elem x) := by
    dsimp [n1]; rw [Fin.sum_univ_four]; exact fin4_single_sum (fun i => S.count (c1Elem i)) hx_all
  have hn2_eq : n2 = S.count (c2Elem y₁) + S.count (c2Elem y₂) := by
    dsimp [n2]; rw [Fin.sum_univ_four]; exact fin4_two_sum hy₁₂ (fun i => S.count (c2Elem i)) hy_rest
  by_cases hn0_3 : 3 ≤ n0
  · obtain ⟨L₀, hL₀len, hL₀cnt⟩ := fin4_arbitrary_list_of_sum_ge (fun i => S.count (v4Elem i)) 3
      (by simpa [n0, Fin.sum_univ_four] using hn0_3)
    obtain ⟨v, hv⟩ := v4_list_prod_closed L₀
    by_cases hv0 : v = 0
    · subst hv0
      exact hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ [c1Elem x, c1Elem x, c1Elem x],
        list_sub_v4_c1 hL₀cnt (list_count_3_same_le hx_ge), by simp [hL₀len],
        by simp [hv, ← mul_assoc, c1_cube]⟩
    · obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := c1_triple_two_one_list y₁ y₂ v hy₁₂ hv0
      refine hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ L₂.reverse.map c2Elem, ?_,
        by simp [hL₀len, hL₂len], by rw [List.prod_append, hv, c2_list_prod_of_c1 hL₂prod, v4_mul_self]⟩
      simpa using list_sub_v4_c1_c2 (L₀ := L₀) (L₁ := []) (L₂ := L₂.reverse) hL₀cnt (fun _ => by simp)
        (fun m => by
          rw [List.count_reverse]
          exact (hL₂cnt m).trans (list_count_21_le (f := fun i => S.count (c2Elem i)) hy₁₂ (by omega) hy₂_lo m))
  · by_cases hn2_4 : n2 = 4
    · have hy₂_eq : S.count (c2Elem y₂) = 2 := by omega
      obtain ⟨v, hv⟩ := fin4_exists_pos_of_sum_ge (fun i => S.count (v4Elem i))
        (by simpa [n0, Fin.sum_univ_four] using (by omega : 1 ≤ n0))
      have hy_pick : ∃ y y' : Fin 4, y ≠ x ∧ y ≠ y' ∧ 2 ≤ S.count (c2Elem y') ∧ 2 ≤ S.count (c2Elem y) := by
        by_cases h1x : y₁ = x
        · exact ⟨y₂, y₁, fun h => hy₁₂ (h1x.trans h.symm), hy₁₂.symm, by omega, by omega⟩
        · exact ⟨y₁, y₂, h1x, hy₁₂, by omega, by omega⟩
      obtain ⟨y, y', hyx, hyy', hy'2, hy2⟩ := hy_pick
      obtain ⟨u, hu0, Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2⟩ :=
        pair_noninv_shift_ne_one_list x y v hyx.symm
      obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := c1_triple_two_one_list y' y u hyy'.symm hu0
      refine hasOrdSubseq_to_len ⟨Lp ++ L₂.reverse.map c2Elem, ?_, by simp [hLplen, hL₂len],
        by rw [List.prod_append, hLpprod, c2_list_prod_of_c1 hL₂prod, v4_mul_self]⟩
      apply coe_le_of_counts <;> intro m <;> rw [← Multiset.coe_add, Multiset.count_add]
      · rw [hLpv m, list_coe_count_map_disj c2Elem (fun _ => c2_ne_v4 _ _), add_zero]
        split_ifs with hm <;> [(subst hm; exact hv); exact Nat.zero_le _]
      · rw [hLpc1 m, list_coe_count_map_disj c2Elem (fun _ => c2_ne_c1 _ _), add_zero]
        split_ifs with hm <;> [(subst hm; omega); exact Nat.zero_le _]
      · rw [hLpc2 m, list_coe_count_map_of_inj c2Elem (fun _ _ h => c2Elem_inj.mp h), List.count_reverse]
        have hm := hL₂cnt m; rw [fin4_count21] at hm
        by_cases my' : m = y'
        · subst my'; simp [hyy'.symm] at hm ⊢; omega
        · by_cases my : m = y
          · subst my; simp [my'] at hm ⊢; omega
          · simp [my', my] at hm ⊢; omega
    · have hn0_2 : n0 = 2 := by omega
      have hn1_5 : n1 = 5 := by omega
      have hn2_3 : n2 = 3 := by omega
      by_cases hdup : ∃ v : Fin 4, 2 ≤ S.count (v4Elem v)
      · obtain ⟨v, hv⟩ := hdup; exact s6_vv_xy_xy x y₁ hv (by omega) (by omega)
      · have hlt2 : ∀ v : Fin 4, S.count (v4Elem v) ≤ 1 := fun v => by
          by_contra hh; exact hdup ⟨v, by omega⟩
        obtain ⟨v₁, v₂, hv₁₂, hv₁, hv₂⟩ := fin4_exists_two_distinct_pos_of_le_one
          (fun v => S.count (v4Elem v)) hlt2 (by simpa [n0, Fin.sum_univ_four] using hn0_2.ge)
        by_cases hynx : y₁ ≠ x ∧ y₂ ≠ x
        · obtain ⟨w, hw⟩ := v4_mul_closed v₁ v₂
          obtain ⟨Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2⟩ :=
            pair_distinct_xor_list (i := x) hynx.1 hynx.2 hy₁₂ (v := w)
          refine hasOrdSubseq_to_len ⟨[v4Elem v₁, v4Elem v₂] ++ Lp, ?_,
            by simp [hLplen], by simp [← mul_assoc, hw, hLpprod, v4_mul_self]⟩
          apply coe_le_of_counts <;> intro m <;> rw [← Multiset.coe_add, Multiset.count_add]
          · rw [hLpv m, add_zero,
              show ([v4Elem v₁, v4Elem v₂] : List A4) = ([v₁, v₂] : List (Fin 4)).map v4Elem by rfl,
              list_coe_count_map_of_inj v4Elem (fun _ _ h => v4Elem_inj.mp h)]
            exact list_count_11_le (f := fun i => S.count (v4Elem i)) hv₁₂ hv₁ hv₂ m
          · rw [hLpc1 m, show ([v4Elem v₁, v4Elem v₂] : List A4) = ([v₁, v₂] : List (Fin 4)).map v4Elem by rfl,
              list_coe_count_map_disj v4Elem (fun _ => v4_ne_c1 _ _), zero_add]
            exact list_count_2_same_le (f := fun i => S.count (c1Elem i)) (by omega) m
          · rw [hLpc2 m, show ([v4Elem v₁, v4Elem v₂] : List A4) = ([v₁, v₂] : List (Fin 4)).map v4Elem by rfl,
              list_coe_count_map_disj v4Elem (fun _ => v4_ne_c2 _ _), zero_add]
            exact list_count_11_le (f := fun i => S.count (c2Elem i)) hy₁₂ (by omega) hy₂_lo m
        · have hyx_mem : y₁ = x ∨ y₂ = x := by
            by_contra hh; exact hynx ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
          let y' := if y₁ = x then y₂ else y₁
          have hy'x : y' ≠ x := by
            dsimp [y']; split_ifs with h1 <;> [exact fun h => hy₁₂ (h1.trans h.symm); exact h1]
          have hcx : 1 ≤ S.count (c2Elem x) := by rcases hyx_mem with rfl | rfl <;> omega
          have hcy' : 1 ≤ S.count (c2Elem y') := by dsimp [y']; split_ifs <;> omega
          by_cases ha0 : 1 ≤ S.count (v4Elem 0)
          · exact s6_one_x_xinv_x3 x ha0 (by omega) hcx
          · exact pair_nonid_plus_x3 (x := x) hy'x.symm (fun h => ha0 (h ▸ hv₁))
              (fun h => ha0 (h ▸ hv₂)) hv₁₂ hv₁ hv₂ (by omega) hcy' (by split_ifs <;> omega)

private theorem exists_len_six_prod_one_of_v4_eq_zero_and_c2_ge_three {S : Multiset A4}
    (hcard : S.card = 10)
    (hn1 : 3 ≤ ∑ i : Fin 4, S.count (c1Elem i))
    (hn2 : 3 ≤ ∑ i : Fin 4, S.count (c2Elem i)) :
    HasLenProductOneSubseq 6 S := by
  have hb3 : 3 ≤ S.count (c1Elem 0) + S.count (c1Elem 1) + S.count (c1Elem 2) +
      S.count (c1Elem 3) := by simpa [Fin.sum_univ_four] using hn1
  have hc3 : 3 ≤ S.count (c2Elem 0) + S.count (c2Elem 1) + S.count (c2Elem 2) +
      S.count (c2Elem 3) := by simpa [Fin.sum_univ_four] using hn2
  rcases c1_triple_cases (fun i => S.count (c1Elem i)) hb3 with
    ⟨x, hx_ge, hx_all⟩ | ⟨i₁, j₁, hij₁, hi₁, hj₁_lo, hj₁_hi, hrest₁⟩ | hfull₁
  · rcases c1_triple_cases (fun i => S.count (c2Elem i)) hc3 with
      ⟨y, hy_ge, _⟩ | ⟨y₁, y₂, hy₁₂, hy₁, hy₂_lo, hy₂_hi, hy_rest⟩ | hfull₂
    · refine hasOrdSubseq_to_len
        ⟨[c1Elem x, c1Elem x, c1Elem x, c2Elem y, c2Elem y, c2Elem y],
         list_sub_c1_c2 (list_count_3_same_le hx_ge) (list_count_3_same_le hy_ge), rfl, ?_⟩
      have hc2_3 : c2Elem y * (c2Elem y * c2Elem y) = 1 := by
        simpa using c2_list_prod_of_c1 (L := [y, y, y]) (v := 0) (by simp [← mul_assoc, c1_cube])
      calc
        c1Elem x * (c1Elem x * (c1Elem x * (c2Elem y * (c2Elem y * c2Elem y))))
            = (c1Elem x * c1Elem x * c1Elem x) * (c2Elem y * (c2Elem y * c2Elem y)) := by group
        _ = 1 := by rw [c1_cube, hc2_3, one_mul]
    · by_cases hx6 : 6 ≤ S.count (c1Elem x)
      · exact hasOrdSubseq_to_len ⟨[c1Elem x, c1Elem x, c1Elem x, c1Elem x, c1Elem x, c1Elem x],
          list_sub_c1 (list_count_6_same_le hx6), rfl, c1_six_prod x⟩
      · exact exists_len_six_prod_one_of_c1_all_and_c2_pair hcard hy₁₂ hx_all hx_ge (by omega) hy₁ hy₂_lo hy₂_hi hy_rest
    · obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := hfull₂ 0
      exact hasOrdSubseq_to_len ⟨[c1Elem x, c1Elem x, c1Elem x] ++ L₂.reverse.map c2Elem,
        list_sub_c1_c2 (list_count_3_same_le hx_ge) (fun m => by rw [List.count_reverse]; exact hL₂cnt m),
        by simp [hL₂len], by rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_cons,
          List.prod_nil, mul_one, ← mul_assoc, c1_cube, one_mul, c2_list_prod_of_c1 hL₂prod, v4Elem_zero]⟩
  · rcases c1_triple_cases (fun i => S.count (c2Elem i)) hc3 with
      ⟨x, hx_ge, hx_all⟩ | ⟨y₁, y₂, hy₁₂, hy₁, hy₂_lo, hy₂_hi, hy_rest⟩ | hfull₂
    · by_cases hx6 : 6 ≤ S.count (c2Elem x)
      · exact hasOrdSubseq_to_len ⟨[c2Elem x, c2Elem x, c2Elem x, c2Elem x, c2Elem x, c2Elem x],
          list_sub_c1_c2 (L₁ := []) (fun _ => by simp) (list_count_6_same_le hx6), rfl, c2_six_prod x⟩
      · rw [← hasLenProductOneSubseq_map_inv]
        apply exists_len_six_prod_one_of_c1_all_and_c2_pair (by simpa using hcard) hij₁
        · intro m hm; rw [count_map_inv_c1]; exact hx_all m hm
        · rw [count_map_inv_c1]; exact hx_ge
        · rw [count_map_inv_c1]; omega
        · rw [count_map_inv_c2]; exact hi₁
        · rw [count_map_inv_c2]; exact hj₁_lo
        · rw [count_map_inv_c2]; exact hj₁_hi
        · intro m hm1 hm2; rw [count_map_inv_c2]; exact hrest₁ m hm1 hm2
    · obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i₁ j₁ 1 hij₁ (by decide)
      obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := c1_triple_two_one_list y₁ y₂ 1 hy₁₂ (by decide)
      refine hasOrdSubseq_to_len ⟨L₁.map c1Elem ++ L₂.reverse.map c2Elem,
        list_sub_c1_c2 (fun m => (hL₁cnt m).trans (list_count_21_le (f := fun i => S.count (c1Elem i)) hij₁ (by omega) hj₁_lo m))
          (fun m => by rw [List.count_reverse]; exact (hL₂cnt m).trans (list_count_21_le (f := fun i => S.count (c2Elem i)) hy₁₂ (by omega) hy₂_lo m)),
        by simp [hL₁len, hL₂len],
        by rw [List.prod_append, hL₁prod, c2_list_prod_of_c1 hL₂prod, v4_mul_self]⟩
    · obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i₁ j₁ 1 hij₁ (by decide)
      obtain ⟨L₂, hL₂len, hL₂cnt, hL₂prod⟩ := hfull₂ 1
      refine hasOrdSubseq_to_len ⟨L₁.map c1Elem ++ L₂.reverse.map c2Elem,
        list_sub_c1_c2 (fun m => (hL₁cnt m).trans (list_count_21_le (f := fun i => S.count (c1Elem i)) hij₁ (by omega) hj₁_lo m))
          (fun m => by rw [List.count_reverse]; exact hL₂cnt m),
        by simp [hL₁len, hL₂len],
        by rw [List.prod_append, hL₁prod, c2_list_prod_of_c1 hL₂prod, v4_mul_self]⟩
  · obtain ⟨L₂, hL₂len, hL₂cnt⟩ := fin4_arbitrary_list_of_sum_ge (fun i => S.count (c2Elem i)) 3 hc3
    obtain ⟨v, hv⟩ : ∃ v : Fin 4, (L₂.reverse.map c2Elem).prod = v4Elem v := by
      have hr : L₂.reverse.length = 3 := by simp [hL₂len]
      rcases hL2eq : L₂.reverse with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
      · simp [hL2eq] at hr
      · simp [hL2eq] at hr
      · simp [hL2eq] at hr
      · obtain ⟨v, hv⟩ := c1_triple_closed c b a
        exact ⟨v, c2_list_prod_of_c1 (L := [c, b, a]) (by simpa [← mul_assoc] using hv)⟩
      · simp [hL2eq] at hr
    obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := hfull₁ v
    exact hasOrdSubseq_to_len ⟨L₁.map c1Elem ++ L₂.reverse.map c2Elem,
      list_sub_c1_c2 hL₁cnt (fun m => by rw [List.count_reverse]; exact hL₂cnt m),
      by simp [hL₁len, hL₂len], by rw [List.prod_append, hL₁prod, hv, v4_mul_self]⟩

/-- Handles the low-`C₂` mixed profiles (`3 ≤ n₀`, `3 ≤ n₁ ≤ 6`, `n₂ ≤ 2`) by combining the
`C₁` triple `V₄`-surjectivity dichotomy with `V₄` pairs and `(v * c₁(i))^3 = 1` interleaving. -/
private theorem exists_len_six_prod_one_of_v4_eq_zero_and_c2_le_two {S : Multiset A4}
    (hcard : S.card = 10)
    (hn0 : 3 ≤ ∑ i : Fin 4, S.count (v4Elem i))
    (hn1 : 3 ≤ ∑ i : Fin 4, S.count (c1Elem i))
    (hn1_le : ∑ i : Fin 4, S.count (c1Elem i) ≤ 6)
    (hn2_le : ∑ i : Fin 4, S.count (c2Elem i) ≤ 2) :
    HasLenProductOneSubseq 6 S := by
  let n0 := ∑ i : Fin 4, S.count (v4Elem i)
  let n1 := ∑ i : Fin 4, S.count (c1Elem i)
  let n2 := ∑ i : Fin 4, S.count (c2Elem i)
  have hsum : n0 + n1 + n2 = 10 := by
    simpa [n0, n1, n2, Fin.sum_univ_four] using (card_eq_sum_a4_counts S).symm.trans hcard
  by_cases h6not : n1 = 6 ∧ ¬ ∃ i j : Fin 4, i ≠ j ∧ S.count (c1Elem i) = 5 ∧ S.count (c1Elem j) = 1
  · obtain ⟨L, hlen, hcnt, hprod⟩ := exists_c1_len6_prod_one_of_not_five_one (fun i => S.count (c1Elem i))
      (by simpa [n1, Fin.sum_univ_four] using h6not.1) h6not.2
    exact hasOrdSubseq_to_len ⟨L.map c1Elem, list_sub_c1 hcnt, by simp [hlen], hprod⟩
  · have hb3 : 3 ≤ S.count (c1Elem 0) + S.count (c1Elem 1) + S.count (c1Elem 2) +
        S.count (c1Elem 3) := by simpa [n1, Fin.sum_univ_four] using hn1
    rcases c1_triple_cases (fun i => S.count (c1Elem i)) hb3 with
      ⟨x, hx_ge, hx_all⟩ | ⟨i, j, hij, hbi, hbj_lo, hbj_hi, hrest⟩ | hfull
    · have hn1_le5 : n1 ≤ 5 := by
        by_contra hh
        have hn1_6 : n1 = 6 := by omega
        exact h6not ⟨hn1_6, fun ⟨a, b, hab, ha5, hb1⟩ => by
          by_cases ha : a = x
          · subst ha; have := hx_all b hab.symm; omega
          · have := hx_all a ha; omega⟩
      have hn1_eq : n1 = S.count (c1Elem x) := by
        dsimp [n1]; rw [Fin.sum_univ_four]; exact fin4_single_sum (fun i => S.count (c1Elem i)) hx_all
      by_cases ha0_3 : 3 ≤ S.count (v4Elem 0)
      · exact hasOrdSubseq_to_len ⟨[1, 1, 1, c1Elem x, c1Elem x, c1Elem x],
          by simpa [v4Elem_zero] using list_sub_v4_c1 (list_count_3_same_le ha0_3) (list_count_3_same_le hx_ge),
          rfl, by simp [← mul_assoc, c1_cube]⟩
      · by_cases hvx : ∃ v : Fin 4, v ≠ 0 ∧ 3 ≤ S.count (v4Elem v)
        · obtain ⟨v, hv0, hv3⟩ := hvx
          refine hasOrdSubseq_to_len
            ⟨[v4Elem v, c1Elem x, v4Elem v, c1Elem x, v4Elem v, c1Elem x], ?_, rfl,
              by simpa [← mul_assoc] using vx_interleave v hv0 x⟩
          have hperm : (([v4Elem v, c1Elem x, v4Elem v, c1Elem x, v4Elem v, c1Elem x] : List A4) :
              Multiset A4) =
              ((([v, v, v] : List (Fin 4)).map v4Elem ++ ([x, x, x] : List (Fin 4)).map c1Elem :
                List A4) : Multiset A4) :=
            coe_list_eq_of_count fun z => by simp [List.count_cons, List.count_nil, beq_iff_eq]; omega
          rw [hperm]
          exact list_sub_v4_c1 (L₀ := [v, v, v]) (L₁ := [x, x, x])
            (list_count_3_same_le hv3) (list_count_3_same_le hx_ge)
        · by_cases h123 : 1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 2) ∧ 1 ≤ S.count (v4Elem 3)
          · exact hasOrdSubseq_to_len ⟨[v4Elem 1, v4Elem 2, v4Elem 3, c1Elem x, c1Elem x, c1Elem x],
              list_sub_v4_c1 (list_count_111_le (by decide) (by decide) (by decide) h123.1 h123.2.1 h123.2.2)
                (list_count_3_same_le hx_ge),
              rfl, by simp [← mul_assoc, v4Elem_prod_nonid_eq_one, c1_cube]⟩
          · by_cases ha0_pair : 1 ≤ S.count (v4Elem 0) ∧ ∃ v : Fin 4, v ≠ 0 ∧ 2 ≤ S.count (v4Elem v)
            · obtain ⟨ha0_1, v, hv0, hv2⟩ := ha0_pair
              exact hasOrdSubseq_to_len ⟨[1, v4Elem v, v4Elem v, c1Elem x, c1Elem x, c1Elem x],
                by
                  simpa [v4Elem_zero] using list_sub_v4_c1 (L₀ := [0, v, v]) (L₁ := [x, x, x])
                    (fun m => by
                      rw [list_count_eq_of_coe_eq (coe_list_eq_of_count fun z => by
                        simp [List.count_cons, List.count_nil, beq_iff_eq]; omega :
                        (([0, v, v] : List (Fin 4)) : Multiset (Fin 4)) = ([v, v, 0] : List (Fin 4)))]
                      exact list_count_21_le (f := fun i => S.count (v4Elem i)) hv0 hv2 ha0_1 m)
                    (list_count_3_same_le hx_ge),
                rfl, by simp [← mul_assoc, v4_mul_self, c1_cube]⟩
            · have ha0_le2 : S.count (v4Elem 0) ≤ 2 := by omega
              have hvi_le2 : ∀ v : Fin 4, v ≠ 0 → S.count (v4Elem v) ≤ 2 := fun v hv0 => by
                by_contra hh; exact hvx ⟨v, hv0, by omega⟩
              have hn0_le4 : n0 ≤ 4 := by
                dsimp [n0]; rw [Fin.sum_univ_four]
                have h1 := hvi_le2 1 (by decide); have h2 := hvi_le2 2 (by decide); have h3 := hvi_le2 3 (by decide)
                by_cases ha0_pos : 1 ≤ S.count (v4Elem 0)
                · have hle1 : S.count (v4Elem 1) ≤ 1 ∧ S.count (v4Elem 2) ≤ 1 ∧ S.count (v4Elem 3) ≤ 1 :=
                    ⟨by by_contra hh; exact ha0_pair ⟨ha0_pos, 1, by decide, by omega⟩,
                     by by_contra hh; exact ha0_pair ⟨ha0_pos, 2, by decide, by omega⟩,
                     by by_contra hh; exact ha0_pair ⟨ha0_pos, 3, by decide, by omega⟩⟩
                  omega
                · omega
              have hn2_pos : 1 ≤ n2 := by omega
              have hn1_ge4 : 4 ≤ S.count (c1Elem x) := by omega
              by_cases hcx : 1 ≤ S.count (c2Elem x)
              · by_cases ha0_pos : 1 ≤ S.count (v4Elem 0)
                · exact s6_one_x_xinv_x3 x ha0_pos (by omega) hcx
                · have ha0_zero : S.count (v4Elem 0) = 0 := by omega
                  by_cases hn0_4 : n0 = 4
                  · obtain ⟨u, w, huw, hu2, hw2⟩ := fin4_exists_pair_ge_two_ne_zero
                      (fun v => S.count (v4Elem v)) ha0_zero hvi_le2 h123
                      (by simpa [n0, Fin.sum_univ_four] using hn0_4.ge)
                    refine hasOrdSubseq_to_len
                      ⟨[v4Elem u, v4Elem u, v4Elem w, v4Elem w, c1Elem x, c2Elem x], ?_,
                       rfl, by simp [v4_mul_self, pair_inv]⟩
                    simpa [List.append_assoc] using list_sub_v4_c1_c2 (L₀ := [u, u, w, w]) (L₁ := [x]) (L₂ := [x])
                      (list_count_22_le huw hu2 hw2) (list_count_1_le (by omega)) (list_count_1_le hcx)
                  · have hn0_3 : n0 = 3 := by omega
                    have hn1_5 : S.count (c1Elem x) = 5 := by omega
                    have hn2_2 : n2 = 2 := by omega
                    by_cases hcx2 : 2 ≤ S.count (c2Elem x)
                    · have hdup : ∃ v : Fin 4, 2 ≤ S.count (v4Elem v) := by
                        dsimp [n0] at hn0_3; rw [Fin.sum_univ_four] at hn0_3
                        have : 2 ≤ S.count (v4Elem 1) ∨ 2 ≤ S.count (v4Elem 2) ∨ 2 ≤ S.count (v4Elem 3) := by omega
                        rcases this with h | h | h <;> [exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩]
                      obtain ⟨v, hv2⟩ := hdup; exact s6_vv_xy_xy x x hv2 (by omega) hcx2
                    · obtain ⟨y, hyx, hcy⟩ := fin4_exists_ne_pos (fun i => S.count (c2Elem i)) x
                        (by dsimp [n2] at hn2_2; rw [Fin.sum_univ_four] at hn2_2; omega)
                      have huw : ∃ u w : Fin 4, u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w ∧
                          1 ≤ S.count (v4Elem u) ∧ 1 ≤ S.count (v4Elem w) := by
                        dsimp [n0] at hn0_3; rw [Fin.sum_univ_four] at hn0_3
                        have h1 := hvi_le2 1 (by decide); have h2 := hvi_le2 2 (by decide); have h3 := hvi_le2 3 (by decide)
                        have : (1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 2)) ∨
                            (1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 3)) ∨
                            (1 ≤ S.count (v4Elem 2) ∧ 1 ≤ S.count (v4Elem 3)) := by omega
                        rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
                        · exact ⟨1, 2, by decide, by decide, by decide, a, b⟩
                        · exact ⟨1, 3, by decide, by decide, by decide, a, b⟩
                        · exact ⟨2, 3, by decide, by decide, by decide, a, b⟩
                      obtain ⟨u, w, hu0, hw0, huw, hcu, hcw⟩ := huw
                      exact pair_nonid_plus_x3 (x := x) hyx.symm hu0 hw0 huw hcu hcw (by omega) hcy (by split_ifs <;> omega)
              · have hcx0 : S.count (c2Elem x) = 0 := by omega
                by_cases huw : ∃ u w : Fin 4, u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w ∧
                    1 ≤ S.count (v4Elem u) ∧ 1 ≤ S.count (v4Elem w)
                · obtain ⟨u, w, hu0, hw0, huw, hcu, hcw⟩ := huw
                  obtain ⟨y, hy⟩ := fin4_exists_pos_of_sum_ge (fun m => S.count (c2Elem m))
                    (by simpa [n2, Fin.sum_univ_four] using hn2_pos)
                  exact pair_nonid_plus_x3 (x := x) (fun h : x = y => by subst h; omega)
                    hu0 hw0 huw hcu hcw (by omega) hy (by split_ifs <;> omega)
                · have hn0_exact : 2 ≤ S.count (v4Elem 0) ∧ n0 = 3 ∧ n1 = 5 ∧ n2 = 2 := by
                    have hn0_sum : n0 = S.count 1 + S.count (v4Elem 1) +
                        S.count (v4Elem 2) + S.count (v4Elem 3) := by
                      dsimp [n0]; rw [Fin.sum_univ_four]; simp
                    have h1 := hvi_le2 1 (by decide); have h2 := hvi_le2 2 (by decide); have h3 := hvi_le2 3 (by decide)
                    have h12 : ¬(1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 2)) := fun ⟨a, b⟩ => huw ⟨1, 2, by decide, by decide, by decide, a, b⟩
                    have h13 : ¬(1 ≤ S.count (v4Elem 1) ∧ 1 ≤ S.count (v4Elem 3)) := fun ⟨a, b⟩ => huw ⟨1, 3, by decide, by decide, by decide, a, b⟩
                    have h23 : ¬(1 ≤ S.count (v4Elem 2) ∧ 1 ≤ S.count (v4Elem 3)) := fun ⟨a, b⟩ => huw ⟨2, 3, by decide, by decide, by decide, a, b⟩
                    by_cases ha0_pos : 1 ≤ S.count (v4Elem 0)
                    · have hle1 : S.count (v4Elem 1) ≤ 1 ∧ S.count (v4Elem 2) ≤ 1 ∧ S.count (v4Elem 3) ≤ 1 :=
                        ⟨by by_contra hh; exact ha0_pair ⟨ha0_pos, 1, by decide, by omega⟩,
                         by by_contra hh; exact ha0_pair ⟨ha0_pos, 2, by decide, by omega⟩,
                         by by_contra hh; exact ha0_pair ⟨ha0_pos, 3, by decide, by omega⟩⟩
                      rw [v4Elem_zero] at ha0_pos ha0_le2 ⊢; omega
                    · rw [v4Elem_zero] at ha0_pos ⊢; omega
                  obtain ⟨ha0_2, _, _, hn2_2⟩ := hn0_exact
                  obtain ⟨j₁, j₂, hj₁, hj₂, hcj⟩ := fin4_pick_two_of_sum_ge_two (fun m => S.count (c2Elem m))
                    (by dsimp [n2] at hn2_2; rw [Fin.sum_univ_four] at hn2_2; omega)
                  exact two_ones_plus_pair2 ha0_2 (fun h : x = j₁ => by subst h; omega)
                    (fun h : x = j₂ => by subst h; omega)
                    (list_count_2_same_le (f := fun m => S.count (c1Elem m)) (a := x) (by omega)) hcj
    · have hn1_eq : n1 = S.count (c1Elem i) + S.count (c1Elem j) := by
        dsimp [n1]; rw [Fin.sum_univ_four]; exact fin4_two_sum hij (fun m => S.count (c1Elem m)) hrest
      have hn1_le4 : n1 ≤ 4 := by omega
      have hn0_4 : 4 ≤ n0 := by omega
      by_cases hne0 : ∃ u : Fin 4, u ≠ 0 ∧ 1 ≤ S.count (v4Elem u)
      · obtain ⟨v, hv0, L₀, hL₀len, hL₀cnt, hL₀prod⟩ :=
          v4_triple_ne_one_of_ge4_ne_const0 (fun m => S.count (v4Elem m))
            (by simpa [n0, Fin.sum_univ_four] using hn0_4) hne0
        obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list i j v hij hv0
        exact hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ L₁.map c1Elem,
          list_sub_v4_c1 hL₀cnt (fun m => (hL₁cnt m).trans (list_count_21_le (f := fun m => S.count (c1Elem m)) hij (by omega) hbj_lo m)),
          by simp [hL₀len, hL₁len], by simp [hL₀prod, hL₁prod, v4_mul_self]⟩
      · have ha0_eq : S.count (v4Elem 0) = n0 := by
          have hn0_sum : n0 = S.count 1 + S.count (v4Elem 1) +
              S.count (v4Elem 2) + S.count (v4Elem 3) := by dsimp [n0]; rw [Fin.sum_univ_four]; simp
          have h1 : S.count (v4Elem 1) = 0 := by by_contra hh; exact hne0 ⟨1, by decide, by omega⟩
          have h2 : S.count (v4Elem 2) = 0 := by by_contra hh; exact hne0 ⟨2, by decide, by omega⟩
          have h3 : S.count (v4Elem 3) = 0 := by by_contra hh; exact hne0 ⟨3, by decide, by omega⟩
          rw [v4Elem_zero]; omega
        have ha0_ge4 : 4 ≤ S.count (v4Elem 0) := by omega
        by_cases ha0_6 : 6 ≤ S.count (v4Elem 0)
        · exact hasOrdSubseq_to_len ⟨[1, 1, 1, 1, 1, 1],
            by simpa [v4Elem_zero] using list_sub_v4 (list_count_6_same_le ha0_6), rfl, by simp⟩
        · have hn0_le5 : n0 ≤ 5 := by omega
          have hn2_pos : 1 ≤ n2 := by omega
          by_cases hinv : ∃ k : Fin 4, 1 ≤ S.count (c1Elem k) ∧ 1 ≤ S.count (c2Elem k)
          · obtain ⟨k, hk1, hk2⟩ := hinv
            refine hasOrdSubseq_to_len ⟨[1, 1, 1, 1, c1Elem k, c2Elem k], ?_,
              rfl, by simp [pair_inv]⟩
            simpa [List.append_assoc, v4Elem_zero] using list_sub_v4_c1_c2
              (L₀ := [0, 0, 0, 0]) (L₁ := [k]) (L₂ := [k])
              (list_count_4_same_le ha0_ge4) (list_count_1_le hk1) (list_count_1_le hk2)
          · by_cases hn1_4 : n1 = 4
            · have hbj_2 : S.count (c1Elem j) = 2 := by omega
              obtain ⟨y, hy⟩ := fin4_exists_pos_of_sum_ge (fun m => S.count (c2Elem m))
                (by simpa [n2, Fin.sum_univ_four] using hn2_pos)
              have hix : i ≠ y := fun h => hinv ⟨i, by omega, h ▸ hy⟩
              obtain ⟨u, hpair⟩ := pair_closed i y
              have hu0 : u ≠ 0 := fun h => hix (c1Elem_inj.mp (by
                rw [← c2_inv y]
                exact mul_eq_one_iff_eq_inv.mp (by rw [h, v4Elem_zero] at hpair; exact hpair)))
              obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := c1_triple_two_one_list j i u hij.symm hu0
              have hp : ([1, c1Elem i, c2Elem y] ++ L₁.map c1Elem).prod =
                  (c1Elem i * c2Elem y) * (L₁.map c1Elem).prod := by simp [← mul_assoc]
              refine hasOrdSubseq_to_len ⟨[1, c1Elem i, c2Elem y] ++ L₁.map c1Elem, ?_,
                by simp [hL₁len], by rw [hp, hpair, hL₁prod, v4_mul_self]⟩
              have hperm : (([1, c1Elem i, c2Elem y] ++ L₁.map c1Elem : List A4) : Multiset A4) =
                  (((([0] : List (Fin 4)).map v4Elem ++ (i :: L₁).map c1Elem) ++ ([y] : List (Fin 4)).map c2Elem :
                    List A4) : Multiset A4) :=
                coe_list_eq_of_count fun z => by simp [List.count_cons, List.count_append, beq_iff_eq]
              rw [hperm]
              refine list_sub_v4_c1_c2 (L₀ := [0]) (L₁ := i :: L₁) (L₂ := [y])
                (list_count_1_le (by omega)) (fun m => ?_) (list_count_1_le hy)
              have hm := hL₁cnt m; rw [fin4_count21] at hm
              simp only [List.count_cons, beq_iff_eq]
              by_cases mi : m = i
              · subst mi; simp [hij] at hm ⊢; omega
              · by_cases mj : m = j
                · subst mj; simp [mi, Ne.symm mi] at hm ⊢; omega
                · simp [mi, mj, Ne.symm mi] at hm ⊢; omega
            · have hn1_3 : n1 = 3 := by omega
              have hn2_2 : n2 = 2 := by omega
              obtain ⟨j₁, j₂, hj₁, hj₂, hcj⟩ := fin4_pick_two_of_sum_ge_two (fun m => S.count (c2Elem m))
                (by dsimp [n2] at hn2_2; rw [Fin.sum_univ_four] at hn2_2; omega)
              exact two_ones_plus_pair2 (by omega) (fun h : i = j₁ => hinv ⟨i, by omega, h ▸ hj₁⟩)
                (fun h : j = j₂ => hinv ⟨j, by omega, h ▸ hj₂⟩)
                (list_count_11_le (f := fun m => S.count (c1Elem m)) hij (by omega) hbj_lo) hcj
    · obtain ⟨L₀, hL₀len, hL₀cnt⟩ := fin4_arbitrary_list_of_sum_ge (fun i => S.count (v4Elem i)) 3
        (by simpa [n0, Fin.sum_univ_four] using hn0)
      obtain ⟨v, hv⟩ := v4_list_prod_closed L₀
      obtain ⟨L₁, hL₁len, hL₁cnt, hL₁prod⟩ := hfull v
      exact hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ L₁.map c1Elem, list_sub_v4_c1 hL₀cnt hL₁cnt,
        by simp [hL₀len, hL₁len], by simp [hv, hL₁prod, v4_mul_self]⟩

/-- Every `10`-element multiset over `A₄` contains a length-`6` product-one submultiset. -/
theorem s6_A4 : ∀ S : Multiset A4, S.card = 10 → HasLenProductOneSubseq 6 S := by
  intro S hcard
  let n0 := ∑ i : Fin 4, S.count (v4Elem i)
  let n1 := ∑ i : Fin 4, S.count (c1Elem i)
  let n2 := ∑ i : Fin 4, S.count (c2Elem i)
  wlog hn12 : n1 ≥ n2 generalizing S
  · rw [← hasLenProductOneSubseq_map_inv]
    apply this (S.map Inv.inv) (by simpa using hcard)
    simp only [count_map_inv_c1, count_map_inv_c2]
    dsimp [n1, n2] at hn12; omega
  have hsum : n0 + n1 + n2 = 10 := by
    simpa [n0, n1, n2, Fin.sum_univ_four] using (card_eq_sum_a4_counts S).symm.trans hcard
  by_cases hn0_8 : 8 ≤ n0
  · obtain ⟨L, hlen, hcnt, hprod⟩ := v4_len6_indices (fun i => S.count (v4Elem i))
      (by simpa [n0, Fin.sum_univ_four] using hn0_8)
    exact hasOrdSubseq_to_len ⟨L.map v4Elem, list_sub_v4 hcnt, by simp [hlen], hprod⟩
  · by_cases hn1_7 : 7 ≤ n1
    · obtain ⟨L, hlen, hcnt, hprod⟩ := c1_len6_indices (fun i => S.count (c1Elem i))
        (by simpa [n1, Fin.sum_univ_four] using hn1_7)
      exact hasOrdSubseq_to_len ⟨L.map c1Elem, list_sub_c1 hcnt, by simp [hlen], hprod⟩
    · by_cases hn0_7 : n0 = 7 ∧ n1 = 2
      · rcases v4_size7_len6_or_all_len4 (fun i => S.count (v4Elem i))
            (by simpa [n0, Fin.sum_univ_four] using hn0_7.1) with
          ⟨L, hlen, hcnt, hprod⟩ | hall4
        · exact hasOrdSubseq_to_len ⟨L.map v4Elem, list_sub_v4 hcnt, by simp [hlen], hprod⟩
        · have hn1_2 : n1 = 2 := hn0_7.2
          have hn2_1 : n2 = 1 := by omega
          obtain ⟨x, hx⟩ := fin4_exists_pos_of_sum_ge (fun i => S.count (c1Elem i))
            (by dsimp [n1] at hn1_2; rw [Fin.sum_univ_four] at hn1_2; omega)
          obtain ⟨y, hy⟩ := fin4_exists_pos_of_sum_ge (fun i => S.count (c2Elem i))
            (by dsimp [n2] at hn2_1; rw [Fin.sum_univ_four] at hn2_1; omega)
          obtain ⟨v, hv⟩ := pair_closed x y
          obtain ⟨L₀, hL₀len, hL₀cnt, hL₀prod⟩ := hall4 v
          refine hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ [c1Elem x, c2Elem y], ?_,
            by simp [hL₀len], by simp [hL₀prod, hv, v4_mul_self]⟩
          simpa [List.append_assoc] using list_sub_v4_c1_c2 (L₀ := L₀) (L₁ := [x]) (L₂ := [y]) hL₀cnt
            (list_count_1_le hx) (list_count_1_le hy)
      · by_cases hn0_6_n1_2 : n0 = 6 ∧ n1 = 2
        · have hn2_2 : n2 = 2 := by omega
          by_cases hinv : ∃ i : Fin 4, 1 ≤ S.count (c1Elem i) ∧ 1 ≤ S.count (c2Elem i)
          · obtain ⟨i, hi1, hi2⟩ := hinv
            obtain ⟨L₀, hL₀len, hL₀cnt, hL₀prod⟩ := v4_len4_indices (fun i => S.count (v4Elem i))
              (by simpa [n0, Fin.sum_univ_four] using hn0_6_n1_2.1.ge)
            refine hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ [c1Elem i, c2Elem i], ?_,
              by simp [hL₀len], by simp [hL₀prod, pair_inv]⟩
            simpa [List.append_assoc] using list_sub_v4_c1_c2 (L₀ := L₀) (L₁ := [i]) (L₂ := [i]) hL₀cnt
              (list_count_1_le hi1) (list_count_1_le hi2)
          · obtain ⟨i₁, i₂, hi₁, hi₂, hbi⟩ := fin4_pick_two_of_sum_ge_two (fun i => S.count (c1Elem i))
              (by dsimp [n1] at hn0_6_n1_2; rw [Fin.sum_univ_four] at hn0_6_n1_2; omega)
            obtain ⟨j₁, j₂, hj₁, hj₂, hcj⟩ := fin4_pick_two_of_sum_ge_two (fun i => S.count (c2Elem i))
              (by dsimp [n2] at hn2_2; rw [Fin.sum_univ_four] at hn2_2; omega)
            obtain ⟨Lp, hLplen, hLpprod, hLpv, hLpc1, hLpc2⟩ := pair_noninv_two_list
              (fun h : i₁ = j₁ => hinv ⟨i₁, hi₁, h ▸ hj₁⟩)
              (fun h : i₂ = j₂ => hinv ⟨i₂, hi₂, h ▸ hj₂⟩)
            obtain ⟨L₀, hL₀len, hL₀cnt, hL₀prod⟩ := v4_len2_indices (fun i => S.count (v4Elem i))
              (by dsimp [n0] at hn0_6_n1_2; rw [Fin.sum_univ_four] at hn0_6_n1_2; omega)
            refine hasOrdSubseq_to_len ⟨L₀.map v4Elem ++ Lp, ?_, by simp [hL₀len, hLplen],
              by simp [hL₀prod, hLpprod]⟩
            apply coe_le_of_counts <;> intro m <;> rw [← Multiset.coe_add, Multiset.count_add]
            · rw [hLpv m, add_zero, list_coe_count_map_of_inj v4Elem (fun _ _ h => v4Elem_inj.mp h)]
              exact hL₀cnt m
            · rw [hLpc1 m, list_coe_count_map_disj v4Elem (fun _ => v4_ne_c1 _ _), zero_add]
              exact hbi m
            · rw [hLpc2 m, list_coe_count_map_disj v4Elem (fun _ => v4_ne_c2 _ _), zero_add]
              exact hcj m
        · by_cases hn2_3 : 3 ≤ n2
          · exact exists_len_six_prod_one_of_v4_eq_zero_and_c2_ge_three hcard (by omega) hn2_3
          · have hn2_le2 : n2 ≤ 2 := by omega
            by_cases hcase5 : n0 = 2 ∧ n1 = 6 ∧ n2 = 2
            · exact exists_len_six_prod_one_of_v4_eq_one_and_balanced_c1_c2 hcase5.1 hcase5.2.1 hcase5.2.2
            · exact exists_len_six_prod_one_of_v4_eq_zero_and_c2_le_two hcard (by omega) (by omega) (by omega) hn2_le2

end HarborthConstant

section ZhuangGaoA4

/-- By `s6_A4`, two disjoint length-`6` product-one blocks leave `16 - 6 = 10` elements for the
second extraction, yielding a length-`12` product-one submultiset. -/
private theorem gao_upper_A4 (S : Multiset A4) (hcard : S.card = 16) :
    HasLenProductOneSubseq 12 S := by
  obtain ⟨S₁, hS₁le, hS₁card⟩ := multiset_exists_le_of_le_card S (k := 10) (by omega)
  obtain ⟨T₁, hT₁le, hT₁card, hT₁prod⟩ := s6_A4 S₁ hS₁card
  have hT₁S : T₁ ≤ S := hT₁le.trans hS₁le
  let R : Multiset A4 := S - T₁
  have hRcard : R.card = 10 := by rw [Multiset.card_sub hT₁S, hcard, hT₁card]
  obtain ⟨T₂, hT₂le, hT₂card, hT₂prod⟩ := s6_A4 R hRcard
  refine ⟨T₁ + T₂, ?_, by simp [hT₁card, hT₂card], isProductOne_add hT₁prod hT₂prod⟩
  have hadd : T₁ + R = S := by rw [add_comm]; exact Multiset.sub_add_cancel hT₁S
  exact (add_le_add le_rfl hT₂le).trans_eq hadd

theorem sPrimeConst_A4 : sPrimeConst A4 = 16 := by
  apply le_antisymm
  · exact sPrimeConst_le_of_forall fun S hS => by simpa [card_A4] using gao_upper_A4 S hS
  · have hge := sPrimeConst_ge A4
    rw [sConst_A4, card_A4] at hge
    exact hge

theorem a4_pow_six (g : A4) : g ^ 6 = 1 := by
  rcases a4_trichotomy g with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq, v4_mul_self, one_pow]
  · have h3 : c1Elem i ^ 3 = 1 := by simpa [pow_three, mul_assoc] using c1_cube i
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  · have h3 : c2Elem i ^ 3 = 1 := by
      have hc : (c1Elem i) ^ 3 = 1 := by simpa [pow_three, mul_assoc] using c1_cube i
      calc c2Elem i ^ 3 = ((c1Elem i)⁻¹) ^ 3 := rfl
        _ = (c1Elem i ^ 3)⁻¹ := by rw [inv_pow]
        _ = 1 := by rw [hc, inv_one]
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]

theorem harborthConst_six_A4 : harborthConst 6 A4 = 10 := by
  apply le_antisymm
  · exact harborthConst_le_of_forall s6_A4
  · have hge := harborthConst_ge A4 (k := 6) (by decide) a4_pow_six
    rw [smallDavenport_A4] at hge
    exact hge

theorem gao_theorem_A4 : sPrimeConst A4 = sConst A4 + Fintype.card A4 - 1 := by
  rw [sPrimeConst_A4, sConst_A4, card_A4]

end ZhuangGaoA4

end GaoNonabelian
