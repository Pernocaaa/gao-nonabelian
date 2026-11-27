import GaoNonabelian.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Distinct-Element Product Sets, `D₃`-Triples, and Boundary-1 Generation

Defines `distinctProdSet r A`, classifies the `k = 3` equality configuration (`IsD3Triple`) and
eliminates `D₃`-triple subsets at `k ∈ {4, 5}`, and proves perfect-group triviality into `S₄`
and the boundary-`1` generation dichotomy (`normal_boundary_one_generation`).
-/

namespace GaoNonabelian

open Finset

/-! ## Section 1: Distinct-Element Product Set `distinctProdSet` -/

section DistinctProdSet

/-- The set of all products of `r` distinct elements of `A` in any order. -/
noncomputable def distinctProdSet {G : Type*} [Monoid G] [DecidableEq G] (r : ℕ) (A : Finset G) : Finset G :=
  (A.powersetCard r).biUnion fun B => (B.toList.permutations.map List.prod).toFinset

theorem mem_distinctProdSet {G : Type*} [Monoid G] [DecidableEq G] {r : ℕ} {A : Finset G}
    {x : G} :
    x ∈ distinctProdSet r A ↔
      ∃ L : List G, L.Nodup ∧ (∀ a ∈ L, a ∈ A) ∧ L.length = r ∧ L.prod = x := by
  simp only [distinctProdSet, Finset.mem_biUnion, Finset.mem_powersetCard, List.mem_toFinset,
    List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨B, ⟨hBA, hBr⟩, L, hLperm, hLx⟩
    refine ⟨L, ?_, ?_, ?_, hLx⟩
    · exact hLperm.nodup_iff.mpr (Finset.nodup_toList B)
    · intro a ha
      exact hBA (Finset.mem_toList.mp (hLperm.mem_iff.mp ha))
    · rw [hLperm.length_eq, Finset.length_toList, hBr]
  · rintro ⟨L, hLnodup, hLA, hLr, hLx⟩
    refine ⟨L.toFinset, ⟨?_, ?_⟩, L, ?_, hLx⟩
    · intro a ha
      exact hLA a (List.mem_toFinset.mp ha)
    · rw [List.toFinset_card_of_nodup hLnodup, hLr]
    · exact (List.perm_ext_iff_of_nodup hLnodup (Finset.nodup_toList _)).mpr fun a => by
        simp [Finset.mem_toList, List.mem_toFinset]

@[simp]
theorem distinctProdSet_zero {G : Type*} [Monoid G] [DecidableEq G] (A : Finset G) :
    distinctProdSet 0 A = {1} := by
  ext x
  simp only [mem_distinctProdSet, Finset.mem_singleton]
  constructor
  · rintro ⟨L, _, _, h0, rfl⟩
    rw [List.length_eq_zero_iff.mp h0, List.prod_nil]
  · rintro rfl
    exact ⟨[], List.nodup_nil, fun _ h => by simp at h, rfl, rfl⟩

theorem distinctProdSet_one {G : Type*} [Monoid G] [DecidableEq G] (A : Finset G) :
    distinctProdSet 1 A = A := by
  ext x
  simp only [mem_distinctProdSet]
  constructor
  · rintro ⟨L, _, hLA, h1, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    simpa using hLA a List.mem_cons_self
  · intro hx
    exact ⟨[x], List.nodup_singleton x, fun a ha => by simpa [List.mem_singleton.mp ha] using hx,
      rfl, List.prod_singleton⟩

theorem distinctProdSet_mono {G : Type*} [Monoid G] [DecidableEq G] {r : ℕ} {A B : Finset G}
    (hAB : A ⊆ B) : distinctProdSet r A ⊆ distinctProdSet r B := by
  intro x hx
  rcases mem_distinctProdSet.mp hx with ⟨L, hnd, hLA, hlen, hprod⟩
  exact mem_distinctProdSet.mpr ⟨L, hnd, fun a ha => hAB (hLA a ha), hlen, hprod⟩

theorem mul_right_mem_distinctProdSet_succ {G : Type*} [Monoid G] [DecidableEq G] {r : ℕ}
    {A : Finset G} {a x : G} (hx : x ∈ distinctProdSet r (A.erase a)) (ha : a ∈ A) :
    x * a ∈ distinctProdSet (r + 1) A := by
  rcases mem_distinctProdSet.mp hx with ⟨L, hnd, hLsub, hlen, rfl⟩
  refine mem_distinctProdSet.mpr ⟨L ++ [a], ?_, ?_, ?_, by simp⟩
  · exact hnd.append (List.nodup_singleton a) fun b hb1 hb2 => by
      simp only [List.mem_singleton] at hb2
      subst hb2
      exact (Finset.mem_erase.mp (hLsub b hb1)).1 rfl
  · intro b hb
    rcases List.mem_append.mp hb with hbL | hba
    · exact Finset.mem_of_mem_erase (hLsub b hbL)
    · simpa [List.mem_singleton.mp hba] using ha
  · simp [hlen]

theorem mul_left_mem_distinctProdSet_succ {G : Type*} [Monoid G] [DecidableEq G] {r : ℕ}
    {A : Finset G} {a x : G} (hx : x ∈ distinctProdSet r (A.erase a)) (ha : a ∈ A) :
    a * x ∈ distinctProdSet (r + 1) A := by
  rcases mem_distinctProdSet.mp hx with ⟨L, hnd, hLsub, hlen, rfl⟩
  refine mem_distinctProdSet.mpr ⟨a :: L, ?_, ?_, ?_, by simp⟩
  · exact List.nodup_cons.mpr ⟨fun haL => (Finset.mem_erase.mp (hLsub a haL)).1 rfl, hnd⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hbL
    · exact ha
    · exact Finset.mem_of_mem_erase (hLsub b hbL)
  · simp [hlen]

theorem distinctProdSet_add_mul {G : Type*} [Monoid G] [DecidableEq G] {r s : ℕ}
    {A B : Finset G} (hdisj : Disjoint A B) {x y : G}
    (hx : x ∈ distinctProdSet r A) (hy : y ∈ distinctProdSet s B) :
    x * y ∈ distinctProdSet (r + s) (A ∪ B) := by
  rcases mem_distinctProdSet.mp hx with ⟨L₁, hnd₁, hsub₁, hlen₁, rfl⟩
  rcases mem_distinctProdSet.mp hy with ⟨L₂, hnd₂, hsub₂, hlen₂, rfl⟩
  refine mem_distinctProdSet.mpr ⟨L₁ ++ L₂, ?_, ?_, ?_, by simp⟩
  · exact hnd₁.append hnd₂ fun b hb₁ hb₂ =>
      Finset.disjoint_left.mp hdisj (hsub₁ b hb₁) (hsub₂ b hb₂)
  · intro b hb
    rcases List.mem_append.mp hb with hb₁ | hb₂
    · exact Finset.mem_union_left B (hsub₁ b hb₁)
    · exact Finset.mem_union_right A (hsub₂ b hb₂)
  · simp [hlen₁, hlen₂]

theorem distinctProdSet_map_inj {G H : Type*} [Monoid G] [Monoid H]
    [DecidableEq G] [DecidableEq H] (f : G →* H) (hf : Function.Injective f) {r : ℕ}
    {A : Finset G} {x : G} (hx : x ∈ distinctProdSet r A) :
    f x ∈ distinctProdSet r (A.image f) := by
  rcases mem_distinctProdSet.mp hx with ⟨L, hnd, hLA, hlen, rfl⟩
  refine mem_distinctProdSet.mpr ⟨L.map f, hnd.map hf, ?_, by simp [hlen], ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem f (hLA a ha)
  · simp [MonoidHom.map_list_prod]

theorem distinctProdSet_full_nonempty {G : Type*} [Monoid G] [DecidableEq G] (A : Finset G) :
    (distinctProdSet A.card A).Nonempty := by
  refine ⟨A.toList.prod, mem_distinctProdSet.mpr ⟨A.toList, A.nodup_toList, fun a ha =>
    Finset.mem_toList.mp ha, Finset.length_toList A, rfl⟩⟩

theorem card_distinctProdSet_full_ge_two_of_drop {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (hpos : 1 ≤ A.card)
    (hlt : (distinctProdSet (A.card - 1) A).card < A.card) :
    2 ≤ (distinctProdSet A.card A).card := by
  by_contra hlt2
  have hle1 : (distinctProdSet A.card A).card ≤ 1 := by omega
  obtain ⟨P, hP⟩ := distinctProdSet_full_nonempty A
  have hsingleton : distinctProdSet A.card A = {P} := by
    apply Finset.card_le_one.mp at hle1
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun hq => hle1 q hq P hP, fun hq => hq ▸ hP⟩
  have hinj : A.card ≤ (distinctProdSet (A.card - 1) A).card := by
    have hmap : A.image (fun a => P * a⁻¹) ⊆ distinctProdSet (A.card - 1) A := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have hcard_erase : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem ha
      have hprod_mem : ((A.erase a).toList.prod * a) ∈ distinctProdSet A.card A := by
        have h1 : (A.erase a).toList.prod ∈ distinctProdSet (A.card - 1) (A.erase a) := by
          refine mem_distinctProdSet.mpr ⟨(A.erase a).toList, Finset.nodup_toList _,
            fun b hb => Finset.mem_toList.mp hb, by rw [Finset.length_toList, hcard_erase], rfl⟩
        have h2 := mul_right_mem_distinctProdSet_succ h1 ha
        rwa [Nat.sub_add_cancel hpos] at h2
      rw [hsingleton, Finset.mem_singleton] at hprod_mem
      have hPa : P * a⁻¹ = (A.erase a).toList.prod := by
        rw [← hprod_mem, mul_inv_cancel_right]
      rw [hPa]
      exact distinctProdSet_mono (Finset.erase_subset a A)
        (mem_distinctProdSet.mpr ⟨(A.erase a).toList, Finset.nodup_toList _,
          fun b hb => Finset.mem_toList.mp hb, by rw [Finset.length_toList, hcard_erase], rfl⟩)
    calc A.card = (A.image (fun a => P * a⁻¹)).card := by
          rw [Finset.card_image_of_injective _ fun a₁ a₂ h => by
            have := mul_left_cancel h
            exact inv_injective this]
      _ ≤ (distinctProdSet (A.card - 1) A).card := Finset.card_le_card hmap
  omega

end DistinctProdSet

/-! ## Section 2: Exact `k = 3` Classification (`IsD3Triple`) and Elimination for `k = 4, 5` -/

section SizeThree

/-- Characterization of the unique `k = 3` equality configuration `|Σ₂(A)| = 2`:
`A = {a, a * h, a * h ^ 2}` with `h ≠ 1`, `h ^ 3 = 1`, and `a⁻¹ * h * a = h⁻¹`. -/
def IsD3Triple {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ a h : G, h ≠ 1 ∧ h ^ 3 = 1 ∧ a⁻¹ * h * a = h⁻¹ ∧ A = {a, a * h, a * h ^ 2}

theorem card_distinctProdSet_two_ge {G : Type*} [Group G] [DecidableEq G] {A : Finset G}
    (hcard : A.card = 3) : 2 ≤ (distinctProdSet 2 A).card := by
  have h1 : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases h1 with ⟨a₁, ha₁⟩
  have h2 : (A.erase a₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁, hcard]; omega)
  rcases h2 with ⟨a₂, ha₂'⟩
  have ha₂ : a₂ ∈ A := Finset.mem_of_mem_erase ha₂'
  have hne12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂').1.symm
  have h3 : ((A.erase a₁).erase a₂).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁, hcard]; omega)
  rcases h3 with ⟨a₃, ha₃'⟩
  have ha₃ : a₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃')
  have hne23 : a₂ ≠ a₃ := (Finset.mem_erase.mp ha₃').1.symm
  have m12 : a₁ * a₂ ∈ distinctProdSet 2 A := mem_distinctProdSet.mpr
    ⟨[a₁, a₂], by simp [hne12], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, rfl, by simp⟩
  have m13 : a₁ * a₃ ∈ distinctProdSet 2 A := mem_distinctProdSet.mpr
    ⟨[a₁, a₃], by simp [(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₃')).1.symm],
      fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, rfl, by simp⟩
  have hne : a₁ * a₂ ≠ a₁ * a₃ := fun h => hne23 (mul_left_cancel h)
  have hsub : ({a₁ * a₂, a₁ * a₃} : Finset G) ⊆ distinctProdSet 2 A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  calc 2 = ({a₁ * a₂, a₁ * a₃} : Finset G).card := (Finset.card_pair hne).symm
    _ ≤ (distinctProdSet 2 A).card := Finset.card_le_card hsub

/-- If `|A| = 3` and `|Π₂(A)| = 2`, testing the six ordered products against `{a₁a₂, a₁a₃}` forces
`a₂a₃ = a₁a₂`, `a₃a₂ = a₁a₃`, `a₂a₁ = a₁a₃`, and `a₃a₁ = a₁a₂`, yielding `h = a₁⁻¹a₂` with
`h^3 = 1` and `a₁⁻¹ * h * a₁ = h⁻¹`. -/
theorem isD3Triple_of_card_distinctProdSet_two_eq_two {G : Type*} [Group G] [DecidableEq G]
    {A : Finset G} (hcard : A.card = 3) (h2 : (distinctProdSet 2 A).card = 2) :
    IsD3Triple A := by
  have h1 : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases h1 with ⟨a₁, ha₁⟩
  have h2e : (A.erase a₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁, hcard]; omega)
  rcases h2e with ⟨a₂, ha₂'⟩
  have ha₂ : a₂ ∈ A := Finset.mem_of_mem_erase ha₂'
  have hne12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂').1.symm
  have h3e : ((A.erase a₁).erase a₂).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁, hcard]; omega)
  rcases h3e with ⟨a₃, ha₃'⟩
  have ha₃ : a₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃')
  have hne23 : a₂ ≠ a₃ := (Finset.mem_erase.mp ha₃').1.symm
  have hne13 : a₁ ≠ a₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₃')).1.symm
  have hAeq : A = {a₁, a₂, a₃} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have mem2 : ∀ x y, x ∈ A → y ∈ A → x ≠ y → x * y ∈ distinctProdSet 2 A := fun x y hx hy hxy =>
    mem_distinctProdSet.mpr ⟨[x, y], by simp [hxy], fun z hz => by
      simp at hz; rcases hz with rfl | rfl <;> assumption, rfl, by simp⟩
  have m12 := mem2 a₁ a₂ ha₁ ha₂ hne12
  have m13 := mem2 a₁ a₃ ha₁ ha₃ hne13
  have m21 := mem2 a₂ a₁ ha₂ ha₁ hne12.symm
  have m31 := mem2 a₃ a₁ ha₃ ha₁ hne13.symm
  have m23 := mem2 a₂ a₃ ha₂ ha₃ hne23
  have m32 := mem2 a₃ a₂ ha₃ ha₂ hne23.symm
  have hne_p : a₁ * a₂ ≠ a₁ * a₃ := fun h => hne23 (mul_left_cancel h)
  have hXeq : distinctProdSet 2 A = {a₁ * a₂, a₁ * a₃} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [h2, Finset.card_pair hne_p]
  rw [hXeq] at m21 m31 m23 m32
  simp only [Finset.mem_insert, Finset.mem_singleton] at m21 m31 m23 m32
  have h23 : a₂ * a₃ = a₁ * a₂ := by
    rcases m23 with h | h
    · exact h
    · exact absurd (mul_right_cancel h) hne12.symm
  have h32 : a₃ * a₂ = a₁ * a₃ := by
    rcases m32 with h | h
    · exact absurd (mul_right_cancel h) hne13.symm
    · exact h
  have h21 : a₂ * a₁ = a₁ * a₃ := by
    rcases m21 with h | h
    · exfalso
      have heq : a₂ * a₃ = a₂ * a₁ := h23.trans h.symm
      exact hne13.symm (mul_left_cancel heq)
    · exact h
  have h31 : a₃ * a₁ = a₁ * a₂ := by
    rcases m31 with h | h
    · exact h
    · exfalso
      have heq : a₃ * a₂ = a₃ * a₁ := h32.trans h.symm
      exact hne12.symm (mul_left_cancel heq)
  let h : G := a₁⁻¹ * a₂
  let k : G := a₁⁻¹ * a₃
  have hne : h ≠ 1 := by
    intro h1
    apply hne12
    calc a₁ = a₁ * 1 := (mul_one _).symm
      _ = a₁ * h := by rw [h1]
      _ = a₂ := by simp [h]
  have ha₂_eq : a₂ = a₁ * h := by simp [h]
  have ha₃_eq : a₃ = a₁ * k := by simp [k]
  have h_conj_h : a₁⁻¹ * h * a₁ = k := by
    calc a₁⁻¹ * h * a₁ = a₁⁻¹ * (a₁⁻¹ * (a₂ * a₁)) := by dsimp [h]; group
      _ = a₁⁻¹ * (a₁⁻¹ * (a₁ * a₃)) := by rw [h21]
      _ = k := by dsimp [k]; group
  have h_conj_k : a₁⁻¹ * k * a₁ = h := by
    calc a₁⁻¹ * k * a₁ = a₁⁻¹ * (a₁⁻¹ * (a₃ * a₁)) := by dsimp [k]; group
      _ = a₁⁻¹ * (a₁⁻¹ * (a₁ * a₂)) := by rw [h31]
      _ = h := by dsimp [h]; group
  have hk2 : k ^ 2 = h := by
    have hcalc : (a₁⁻¹ * h * a₁) * k = h := by
      calc (a₁⁻¹ * h * a₁) * k = a₁⁻¹ * (a₁⁻¹ * a₂) * a₁ * (a₁⁻¹ * a₃) := by rfl
        _ = a₁⁻¹ * a₁⁻¹ * (a₂ * a₃) := by group
        _ = a₁⁻¹ * a₁⁻¹ * (a₁ * a₂) := by rw [h23]
        _ = h := by dsimp [h]; group
    rwa [h_conj_h, ← sq] at hcalc
  have hh2 : h ^ 2 = k := by
    calc h ^ 2 = (a₁⁻¹ * k * a₁) * (a₁⁻¹ * k * a₁) := by rw [← h_conj_k, sq]
      _ = a₁⁻¹ * (k * k) * a₁ := by group
      _ = a₁⁻¹ * h * a₁ := by rw [← sq, hk2]
      _ = k := h_conj_h
  have hh3 : h ^ 3 = 1 := by
    have hh4 : h ^ 4 = h := by
      calc h ^ 4 = (h ^ 2) * (h ^ 2) := by group
        _ = k ^ 2 := by rw [hh2, sq]
        _ = h := hk2
    have h1 : h ^ 3 * h = 1 * h := by
      calc h ^ 3 * h = h ^ 4 := by group
        _ = 1 * h := by rw [hh4, one_mul]
    exact mul_right_cancel h1
  have h_inv : h⁻¹ = k := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc h * k = h * h ^ 2 := by rw [hh2]
      _ = h ^ 3 := by group
      _ = 1 := hh3
  refine ⟨a₁, h, hne, hh3, ?_, ?_⟩
  · rw [h_conj_h, h_inv]
  · rw [hAeq, ha₂_eq, ha₃_eq, hh2]

private theorem h_conj_left {G : Type*} [Group G] {a h : G} (hc : a⁻¹ * h * a = h⁻¹) :
    h * a = a * h⁻¹ := by
  calc h * a = a * (a⁻¹ * h * a) := by group
    _ = a * h⁻¹ := by rw [hc]

private theorem h_inv_conj_left {G : Type*} [Group G] {a h : G} (hc : a⁻¹ * h * a = h⁻¹) :
    h⁻¹ * a = a * h := by
  have hc' : a⁻¹ * h⁻¹ * a = h := by
    calc a⁻¹ * h⁻¹ * a = (a⁻¹ * h * a)⁻¹ := by group
      _ = (h⁻¹)⁻¹ := by rw [hc]
      _ = h := inv_inv h
  calc h⁻¹ * a = a * (a⁻¹ * h⁻¹ * a) := by group
    _ = a * h := by rw [hc']

private theorem a_sq_comm_h {G : Type*} [Group G] {a h : G} (hc : a⁻¹ * h * a = h⁻¹) :
    h * a ^ 2 = a ^ 2 * h := by
  calc h * a ^ 2 = (h * a) * a := by rw [sq, mul_assoc]
    _ = (a * h⁻¹) * a := by rw [h_conj_left hc]
    _ = a * (h⁻¹ * a) := by group
    _ = a * (a * h) := by rw [h_inv_conj_left hc]
    _ = a ^ 2 * h := by rw [sq, mul_assoc]

private theorem a_cube_comm_h {G : Type*} [Group G] {a h : G} (hc : a⁻¹ * h * a = h⁻¹) :
    h * a ^ 3 = a ^ 3 * h⁻¹ := by
  calc h * a ^ 3 = (h * a ^ 2) * a := by group
    _ = (a ^ 2 * h) * a := by rw [a_sq_comm_h hc]
    _ = a ^ 2 * (h * a) := by group
    _ = a ^ 2 * (a * h⁻¹) := by rw [h_conj_left hc]
    _ = a ^ 3 * h⁻¹ := by group

private theorem h_inv_eq_sq {G : Type*} [Group G] {h : G} (hh3 : h ^ 3 = 1) : h⁻¹ = h ^ 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc h * h ^ 2 = h ^ 3 := by group
    _ = 1 := hh3
private theorem d3Triple_distinct_elts {G : Type*} [Group G] (a : G) {h : G}
    (hne : h ≠ 1) (hh3 : h ^ 3 = 1) :
    a ≠ a * h ∧ a ≠ a * h ^ 2 ∧ a * h ≠ a * h ^ 2 := by
  have his : h⁻¹ = h ^ 2 := h_inv_eq_sq hh3
  have hne2 : h ^ 2 ≠ 1 := by
    intro h1
    apply hne
    calc h = h⁻¹⁻¹ := (inv_inv h).symm
      _ = (h ^ 2)⁻¹ := by rw [his]
      _ = 1 := by rw [h1, inv_one]
  refine ⟨fun h1 => hne (by simpa using congrArg (a⁻¹ * ·) h1 |>.symm),
    fun h1 => hne2 (by simpa using congrArg (a⁻¹ * ·) h1 |>.symm),
    fun h1 => hne ?_⟩
  have h1' : h = h ^ 2 := mul_left_cancel h1
  calc h = h ^ 2 * h⁻¹ := by group
    _ = h * h⁻¹ := by rw [← h1']
    _ = 1 := mul_inv_cancel h

private theorem d3Triple_all_two_prods {G : Type*} [Group G] {a h : G}
    (hh3 : h ^ 3 = 1) (hc : a⁻¹ * h * a = h⁻¹) :
    (a * (a * h) = a ^ 2 * h) ∧
    (a * (a * h ^ 2) = a ^ 2 * h ^ 2) ∧
    ((a * h) * a = a ^ 2 * h ^ 2) ∧
    ((a * h) * (a * h ^ 2) = a ^ 2 * h) ∧
    ((a * h ^ 2) * a = a ^ 2 * h) ∧
    ((a * h ^ 2) * (a * h) = a ^ 2 * h ^ 2) := by
  have h1 := h_conj_left hc
  have h2 : h ^ 2 * a = a * h := by simpa [h_inv_eq_sq hh3] using h_inv_conj_left hc
  have his : h⁻¹ = h ^ 2 := h_inv_eq_sq hh3
  refine ⟨by rw [sq a, mul_assoc], by rw [sq a, mul_assoc], ?_, ?_, ?_, ?_⟩
  · calc a * h * a = a * (h * a) := by group
      _ = a * (a * h⁻¹) := by rw [h1]
      _ = (a * a) * h ^ 2 := by rw [his, mul_assoc]
      _ = a ^ 2 * h ^ 2 := by rw [sq a]
  · calc a * h * (a * h ^ 2) = a * (h * a) * h ^ 2 := by group
      _ = a * (a * h⁻¹) * h ^ 2 := by rw [h1]
      _ = (a * a) * (h⁻¹ * (h * h)) := by rw [sq h]; group
      _ = a ^ 2 * h := by rw [← mul_assoc h⁻¹ h h, inv_mul_cancel, one_mul, ← sq a]
  · calc a * h ^ 2 * a = a * (h ^ 2 * a) := by group
      _ = a * (a * h) := by rw [h2]
      _ = a ^ 2 * h := by rw [sq a, mul_assoc]
  · calc a * h ^ 2 * (a * h) = a * (h ^ 2 * a) * h := by group
      _ = a * (a * h) * h := by rw [h2]
      _ = (a * a) * (h * h) := by group
      _ = a ^ 2 * h ^ 2 := by rw [sq a, sq h]

theorem distinctProdSet_two_of_isD3Triple {G : Type*} [Group G] [DecidableEq G]
    {a h : G} (hne : h ≠ 1) (hh3 : h ^ 3 = 1) (hc : a⁻¹ * h * a = h⁻¹) :
    distinctProdSet 2 ({a, a * h, a * h ^ 2} : Finset G) = {a ^ 2 * h, a ^ 2 * h ^ 2} := by
  have hp := d3Triple_all_two_prods hh3 hc
  ext x
  simp only [mem_distinctProdSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨L, hnd, hsub, hlen, rfl⟩
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hlen
    have huv : u ≠ v := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hu : u = a ∨ u = a * h ∨ u = a * h ^ 2 := by simpa using hsub u (by simp)
    have hv : v = a ∨ v = a * h ∨ v = a * h ^ 2 := by simpa using hsub v (by simp)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · left; rw [List.prod_cons, List.prod_singleton]; exact hp.1
    · right; rw [List.prod_cons, List.prod_singleton]; exact hp.2.1
    · right; rw [List.prod_cons, List.prod_singleton]; exact hp.2.2.1
    · exact absurd rfl huv
    · left; rw [List.prod_cons, List.prod_singleton]; exact hp.2.2.2.1
    · left; rw [List.prod_cons, List.prod_singleton]; exact hp.2.2.2.2.1
    · right; rw [List.prod_cons, List.prod_singleton]; exact hp.2.2.2.2.2
    · exact absurd rfl huv
  · have hd := d3Triple_distinct_elts a hne hh3
    rintro (rfl | rfl)
    · refine ⟨[a, a * h], by simp [hd.1], fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp,
        rfl, by rw [List.prod_cons, List.prod_singleton, hp.1]⟩
    · refine ⟨[a, a * h ^ 2], by simp [hd.2.1], fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp,
        rfl, by rw [List.prod_cons, List.prod_singleton, hp.2.1]⟩

theorem distinctProdSet_three_of_isD3Triple {G : Type*} [Group G] [DecidableEq G]
    {a h : G} (hne : h ≠ 1) (hh3 : h ^ 3 = 1) (hc : a⁻¹ * h * a = h⁻¹) :
    distinctProdSet 3 ({a, a * h, a * h ^ 2} : Finset G) =
      {a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} := by
  have hd := d3Triple_distinct_elts a hne hh3
  have hp := d3Triple_all_two_prods hh3 hc
  have h1 := h_conj_left hc
  have h2 : h ^ 2 * a = a * h := by simpa [h_inv_eq_sq hh3] using h_inv_conj_left hc
  have h3a : a ^ 2 * h * (a * h ^ 2) = a ^ 3 * h := by
    calc a ^ 2 * h * (a * h ^ 2) = a ^ 2 * (h * a) * h ^ 2 := by group
      _ = a ^ 2 * (a * h⁻¹) * h ^ 2 := by rw [h1]
      _ = a ^ 2 * a * (h⁻¹ * (h * h)) := by rw [sq]; group
      _ = a ^ 3 * h := by rw [← mul_assoc h⁻¹ h h, inv_mul_cancel, one_mul, ← pow_succ a 2]
  have h3b : a ^ 2 * h ^ 2 * (a * h) = a ^ 3 * h ^ 2 := by
    calc a ^ 2 * h ^ 2 * (a * h) = a ^ 2 * (h ^ 2 * a) * h := by group
      _ = a ^ 2 * (a * h) * h := by rw [h2]
      _ = (a ^ 2 * a) * (h * h) := by group
      _ = a ^ 3 * h ^ 2 := by rw [← pow_succ a 2, ← sq]
  have h3c : a ^ 2 * h ^ 2 * (a * h ^ 2) = a ^ 3 := by
    calc a ^ 2 * h ^ 2 * (a * h ^ 2) = a ^ 2 * (h ^ 2 * a) * h ^ 2 := by group
      _ = a ^ 2 * (a * h) * h ^ 2 := by rw [h2]
      _ = (a ^ 2 * a) * (h * h ^ 2) := by group
      _ = a ^ 3 * h ^ 3 := by rw [← pow_succ a 2, ← pow_succ' h 2]
      _ = a ^ 3 := by rw [hh3, mul_one]
  have h3d : a ^ 2 * h * (a * h) = a ^ 3 := by
    calc a ^ 2 * h * (a * h) = a ^ 2 * (h * a) * h := by group
      _ = a ^ 2 * (a * h⁻¹) * h := by rw [h1]
      _ = a ^ 2 * a * (h⁻¹ * h) := by group
      _ = a ^ 3 := by rw [inv_mul_cancel, mul_one, ← pow_succ a 2]
  have h3e : a ^ 2 * h * a = a ^ 3 * h ^ 2 := by
    calc a ^ 2 * h * a = a ^ 2 * (h * a) := by group
      _ = a ^ 2 * (a * h⁻¹) := by rw [h1]
      _ = a ^ 3 * h ^ 2 := by rw [h_inv_eq_sq hh3, ← mul_assoc, ← pow_succ a 2]
  have h3f : a ^ 2 * h ^ 2 * a = a ^ 3 * h := by
    calc a ^ 2 * h ^ 2 * a = a ^ 2 * (h ^ 2 * a) := by group
      _ = a ^ 2 * (a * h) := by rw [h2]
      _ = a ^ 3 * h := by rw [← mul_assoc, ← pow_succ a 2]
  ext x
  simp only [mem_distinctProdSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨L, hnd, hsub, hlen, rfl⟩
    obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp hlen
    have huv : u ≠ v := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
    have huw : u ≠ w := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hvw : v ≠ w := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [heq])
    have hu : u = a ∨ u = a * h ∨ u = a * h ^ 2 := by simpa using hsub u (by simp)
    have hv : v = a ∨ v = a * h ∨ v = a * h ^ 2 := by simpa using hsub v (by simp)
    have hw : w = a ∨ w = a * h ∨ w = a * h ^ 2 := by simpa using hsub w (by simp)
    have hprod3 : [u, v, w].prod = u * v * w := by simp [List.prod_cons, mul_assoc]
    rw [hprod3]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals try exact absurd rfl huw
    all_goals try exact absurd rfl hvw
    · right; left; rw [hp.1, h3a]
    · right; right; rw [hp.2.1, h3b]
    · left; rw [hp.2.2.1, h3c]
    · right; right; rw [hp.2.2.2.1, h3e]
    · left; rw [hp.2.2.2.2.1, h3d]
    · right; left; rw [hp.2.2.2.2.2, h3f]
  · rintro (rfl | rfl | rfl)
    · refine ⟨[a * h, a, a * h ^ 2], by simp [hd.1.symm, hd.2.2, hd.2.1],
        fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> simp,
        rfl, by rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc, hp.2.2.1, h3c]⟩
    · refine ⟨[a, a * h, a * h ^ 2], by simp [hd.1, hd.2.1, hd.2.2],
        fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> simp,
        rfl, by rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc, hp.1, h3a]⟩
    · refine ⟨[a, a * h ^ 2, a * h], by simp [hd.2.1, hd.1, hd.2.2.symm],
        fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> simp,
        rfl, by rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc, hp.2.1, h3b]⟩

theorem no_d3Triple_subset_of_card_four {G : Type*} [Group G] [DecidableEq G]
    {A : Finset G} (hcard : A.card = 4) (hX : (distinctProdSet 3 A).card ≤ 3)
    {T : Finset G} (hTA : T ⊆ A) (hT : IsD3Triple T) : False := by
  rcases hT with ⟨a, h, hne, hh3, hc, rfl⟩
  have h3sub : ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset G) ⊆ distinctProdSet 3 A := by
    rw [← distinctProdSet_three_of_isD3Triple hne hh3 hc]
    exact distinctProdSet_mono hTA
  have hd3 := d3Triple_distinct_elts (a ^ 3) hne hh3
  have h3card : ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd3.1, hd3.2.1]), Finset.card_pair hd3.2.2]
  have hXeq : distinctProdSet 3 A = {a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} :=
    (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
  have hd := d3Triple_distinct_elts a hne hh3
  have hTcard : ({a, a * h, a * h ^ 2} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
  have hdiff : (A \ {a, a * h, a * h ^ 2}).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hTA, hcard, hTcard]; omega)
  rcases hdiff with ⟨u, hu⟩
  rw [Finset.mem_sdiff] at hu
  have hne_u1 : u ≠ a := fun heq => hu.2 (by simp [heq])
  have hne_u2 : u ≠ a * h := fun heq => hu.2 (by simp [heq])
  have hmem : a ^ 2 * h * u ∈ distinctProdSet 3 A := by
    refine mem_distinctProdSet.mpr ⟨[a, a * h, u], by simp [hd.1, hne_u1.symm, hne_u2.symm],
      fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTA (by simp)
        · exact hTA (by simp)
        · exact hu.1,
      rfl, by simp only [List.prod_cons, List.prod_nil, mul_one, sq]; group⟩
  rw [hXeq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq | heq
  · have hu1 : h * u = a := by
      have heq' : a ^ 2 * (h * u) = a ^ 2 * a := by
        simpa [mul_assoc, ← pow_succ a 2] using heq
      exact mul_left_cancel heq'
    have hu2 : u = a * h := by
      calc u = h⁻¹ * (h * u) := by group
        _ = h⁻¹ * a := by rw [hu1]
        _ = a * h := h_inv_conj_left hc
    exact hu.2 (by simp [hu2])
  · have hu1 : h * u = a * h := by
      calc h * u = (a ^ 2)⁻¹ * (a ^ 2 * h * u) := by group
        _ = (a ^ 2)⁻¹ * (a ^ 3 * h) := by rw [heq]
        _ = a * h := by rw [pow_succ a 2]; group
    have hu2 : u = a * h ^ 2 := by
      calc u = h⁻¹ * (h * u) := by group
        _ = h⁻¹ * (a * h) := by rw [hu1]
        _ = (h⁻¹ * a) * h := by group
        _ = (a * h) * h := by rw [h_inv_conj_left hc]
        _ = a * h ^ 2 := by rw [sq, mul_assoc]
    exact hu.2 (by simp [hu2])
  · have hu1 : h * u = a * h ^ 2 := by
      calc h * u = (a ^ 2)⁻¹ * (a ^ 2 * h * u) := by group
        _ = (a ^ 2)⁻¹ * (a ^ 3 * h ^ 2) := by rw [heq]
        _ = a * h ^ 2 := by rw [pow_succ a 2]; group
    have hu2 : u = a := by
      calc u = h⁻¹ * (h * u) := by group
        _ = h⁻¹ * (a * h ^ 2) := by rw [hu1]
        _ = (h⁻¹ * a) * h ^ 2 := by group
        _ = (a * h) * h ^ 2 := by rw [h_inv_conj_left hc]
        _ = a * h ^ 3 := by rw [pow_succ' h 2, mul_assoc]
        _ = a := by rw [hh3, mul_one]
    exact hu.2 (by simp [hu2])

/-- If `|A| = 5` and `|Π₄(A)| ≤ 4`, `A` cannot contain a `D₃`-triple `T = {a, ah, ah^2}`:
`Π₃(T) * u` and `Π₃(T) * v` must meet (giving `v = h^k * u`), and `Π₃(T) * u` must meet
`Π₂(T) * {u * v}`, solving for `u ∈ T`. -/
theorem no_d3Triple_subset_of_card_five {G : Type*} [Group G] [DecidableEq G]
    {A : Finset G} (hcard : A.card = 5) (hX : (distinctProdSet 4 A).card ≤ 4)
    {T : Finset G} (hTA : T ⊆ A) (hT : IsD3Triple T) : False := by
  rcases hT with ⟨a, h, hne, hh3, hc, rfl⟩
  have hd := d3Triple_distinct_elts a hne hh3
  have hTcard : ({a, a * h, a * h ^ 2} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
  have hdiff_card : (A \ {a, a * h, a * h ^ 2}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hTA, hcard, hTcard]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have hu_mem : u ∈ A \ {a, a * h, a * h ^ 2} := huv_eq ▸ by simp
  have hv_mem : v ∈ A \ {a, a * h, a * h ^ 2} := huv_eq ▸ by simp
  rcases Finset.mem_sdiff.mp hu_mem with ⟨huA, huT⟩
  rcases Finset.mem_sdiff.mp hv_mem with ⟨hvA, hvT⟩
  have hT3 : distinctProdSet 3 ({a, a * h, a * h ^ 2} : Finset G) = {a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} :=
    distinctProdSet_three_of_isD3Triple hne hh3 hc
  let Cu : Finset G := ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset G).image (· * u)
  let Cv : Finset G := ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset G).image (· * v)
  have hCu_sub : Cu ⊆ distinctProdSet 4 A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    rw [← hT3] at hw
    have hwA : w ∈ distinctProdSet 3 (A.erase u) := by
      rcases mem_distinctProdSet.mp hw with ⟨L, hnd, hLT, hlen, rfl⟩
      exact mem_distinctProdSet.mpr ⟨L, hnd, fun z hz => Finset.mem_erase.mpr
        ⟨fun hzu => huT (hzu ▸ hLT z hz), hTA (hLT z hz)⟩, hlen, rfl⟩
    exact mul_right_mem_distinctProdSet_succ hwA huA
  have hCv_sub : Cv ⊆ distinctProdSet 4 A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    rw [← hT3] at hw
    have hwA : w ∈ distinctProdSet 3 (A.erase v) := by
      rcases mem_distinctProdSet.mp hw with ⟨L, hnd, hLT, hlen, rfl⟩
      exact mem_distinctProdSet.mpr ⟨L, hnd, fun z hz => Finset.mem_erase.mpr
        ⟨fun hzv => hvT (hzv ▸ hLT z hz), hTA (hLT z hz)⟩, hlen, rfl⟩
    exact mul_right_mem_distinctProdSet_succ hwA hvA
  have hd3 := d3Triple_distinct_elts (a := a ^ 3) hne hh3
  have h3card : ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd3.1, hd3.2.1]), Finset.card_pair hd3.2.2]
  have hCu_card : Cu.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => mul_right_cancel hxy), h3card]
  have hCv_card : Cv.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => mul_right_cancel hxy), h3card]
  have hCu_inter_Cv : (Cu ∩ Cv).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hdisj : Disjoint Cu Cv := Finset.disjoint_iff_inter_eq_empty.mpr h0
    have hunion : (Cu ∪ Cv).card ≤ (distinctProdSet 4 A).card :=
      Finset.card_le_card (Finset.union_subset hCu_sub hCv_sub)
    rw [Finset.card_union_of_disjoint hdisj, hCu_card, hCv_card] at hunion
    omega
  rcases hCu_inter_Cv with ⟨w₀, hw₀⟩
  rcases Finset.mem_inter.mp hw₀ with ⟨hwu, hwv⟩
  rcases Finset.mem_image.mp hwu with ⟨x₁, hx₁, hx₁_eq⟩
  rcases Finset.mem_image.mp hwv with ⟨x₂, hx₂, hx₂_eq⟩
  have hx1_pow : ∃ i < 3, x₁ = a ^ 3 * h ^ i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁
    rcases hx₁ with rfl | rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, rfl⟩
  have hx2_pow : ∃ j < 3, x₂ = a ^ 3 * h ^ j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂
    rcases hx₂ with rfl | rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, rfl⟩
  rcases hx1_pow with ⟨i, hi, rfl⟩
  rcases hx2_pow with ⟨j, hj, rfl⟩
  have hv_in_h : ∃ k : ℕ, v = h ^ k * u := by
    have hpow : a ^ 3 * h ^ i * u = a ^ 3 * h ^ j * v := hx₁_eq.trans hx₂_eq.symm
    have hpow' : h ^ i * u = h ^ j * v := by
      have := mul_left_cancel (a := a ^ 3) (by simpa [mul_assoc] using hpow)
      exact this
    have hj3 : j ≤ 3 := by omega
    have hv_eq : v = h ^ (3 - j + i) * u := by
      calc v = 1 * v := (one_mul v).symm
        _ = h ^ (3 - j) * h ^ j * v := by
            rw [← pow_add, Nat.sub_add_cancel hj3, hh3, one_mul]
        _ = h ^ (3 - j) * (h ^ i * u) := by rw [mul_assoc, hpow']
        _ = h ^ (3 - j + i) * u := by rw [pow_add, mul_assoc]
    exact ⟨3 - j + i, hv_eq⟩
  rcases hv_in_h with ⟨kv, hkv⟩
  have hp1_mem : a ^ 2 * h * u * v ∈ distinctProdSet 4 A := by
    have hp := (d3Triple_all_two_prods hh3 hc).2.2.2.1
    refine mem_distinctProdSet.mpr ⟨[a * h, a * h ^ 2, u, v], ?_, ?_, rfl, ?_⟩
    · have h1u : a * h ≠ u := fun heq => huT (by simp [← heq])
      have h1v : a * h ≠ v := fun heq => hvT (by simp [← heq])
      have h2u : a * h ^ 2 ≠ u := fun heq => huT (by simp [← heq])
      have h2v : a * h ^ 2 ≠ v := fun heq => hvT (by simp [← heq])
      simp [hd.2.2, h1u, h1v, h2u, h2v, huv]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hTA (by simp)
      · exact hTA (by simp)
      · exact huA
      · exact hvA
    · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, hp]
  have hp2_mem : a ^ 2 * h ^ 2 * u * v ∈ distinctProdSet 4 A := by
    have hp := (d3Triple_all_two_prods hh3 hc).2.2.2.2.2
    refine mem_distinctProdSet.mpr ⟨[a * h ^ 2, a * h, u, v], ?_, ?_, rfl, ?_⟩
    · have h1u : a * h ≠ u := fun heq => huT (by simp [← heq])
      have h1v : a * h ≠ v := fun heq => hvT (by simp [← heq])
      have h2u : a * h ^ 2 ≠ u := fun heq => huT (by simp [← heq])
      have h2v : a * h ^ 2 ≠ v := fun heq => hvT (by simp [← heq])
      simp [hd.2.2.symm, h1u, h1v, h2u, h2v, huv]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hTA (by simp)
      · exact hTA (by simp)
      · exact huA
      · exact hvA
    · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, hp]
  have hne_p12 : a ^ 2 * h * u * v ≠ a ^ 2 * h ^ 2 * u * v := by
    intro heq
    have h1 : a ^ 2 * h = a ^ 2 * h ^ 2 := by
      calc a ^ 2 * h = (a ^ 2 * h * u * v) * (u * v)⁻¹ := by group
        _ = (a ^ 2 * h ^ 2 * u * v) * (u * v)⁻¹ := by rw [heq]
        _ = a ^ 2 * h ^ 2 := by group
    have h2 : h = h ^ 2 := mul_left_cancel h1
    exact hd.2.2 (congrArg (a * ·) h2)
  let P2 : Finset G := {a ^ 2 * h * u * v, a ^ 2 * h ^ 2 * u * v}
  have hP2_sub : P2 ⊆ distinctProdSet 4 A := by
    intro z hz; simp [P2] at hz; rcases hz with rfl | rfl <;> assumption
  have hP2_card : P2.card = 2 := Finset.card_pair hne_p12
  have hCu_inter_P2 : (Cu ∩ P2).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hdisj : Disjoint Cu P2 := Finset.disjoint_iff_inter_eq_empty.mpr h0
    have hunion : (Cu ∪ P2).card ≤ (distinctProdSet 4 A).card :=
      Finset.card_le_card (Finset.union_subset hCu_sub hP2_sub)
    rw [Finset.card_union_of_disjoint hdisj, hCu_card, hP2_card] at hunion
    omega
  rcases hCu_inter_P2 with ⟨z₀, hz₀⟩
  rcases Finset.mem_inter.mp hz₀ with ⟨hzCu, hzP2⟩
  rcases Finset.mem_image.mp hzCu with ⟨y, hy, hy_eq⟩
  have hy_pow : ∃ s < 3, y = a ^ 3 * h ^ s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, rfl⟩
  rcases hy_pow with ⟨s, _, rfl⟩
  have hzP2_pow : ∃ r ∈ ({1, 2} : Finset ℕ), z₀ = a ^ 2 * h ^ r * u * v := by
    simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hzP2
    rcases hzP2 with rfl | rfl
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, rfl⟩
  rcases hzP2_pow with ⟨r, _, hzr⟩
  have heq_main : a ^ 3 * h ^ s * u = a ^ 2 * h ^ r * u * (h ^ kv * u) := by
    rw [hy_eq, ← hkv, hzr]
  have hcancel_u : a ^ 3 * h ^ s = a ^ 2 * h ^ r * u * h ^ kv := by
    exact mul_right_cancel (b := u) (by simpa [mul_assoc] using heq_main)
  have ha_comm_pow : ∀ m : ℕ, h ^ m * a = a * (h⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc h ^ (m + 1) * a = h ^ m * (h * a) := by rw [pow_succ, mul_assoc]
        _ = h ^ m * (a * h⁻¹) := by rw [h_conj_left hc]
        _ = (h ^ m * a) * h⁻¹ := by group
        _ = (a * (h⁻¹) ^ m) * h⁻¹ := by rw [ih]
        _ = a * (h⁻¹) ^ (m + 1) := by rw [pow_succ, mul_assoc]
  have ha_comm_inv_pow : ∀ m : ℕ, (h ^ m)⁻¹ * a = a * h ^ m := by
    intro m
    calc (h ^ m)⁻¹ * a = (h⁻¹) ^ m * a := by simp
      _ = (a * h ^ m * a⁻¹) * a := by
          have hc' : a⁻¹ * h⁻¹ * a = h := by
            calc a⁻¹ * h⁻¹ * a = (a⁻¹ * h * a)⁻¹ := by group
              _ = (h⁻¹)⁻¹ := by rw [hc]
              _ = h := inv_inv h
          have : ∀ k : ℕ, (h⁻¹) ^ k * a = a * h ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              calc (h⁻¹) ^ (k + 1) * a = (h⁻¹) ^ k * (h⁻¹ * a) := by rw [pow_succ, mul_assoc]
                _ = (h⁻¹) ^ k * (a * h) := by rw [h_inv_conj_left hc]
                _ = ((h⁻¹) ^ k * a) * h := by group
                _ = a * h ^ k * h := by rw [ihk]
                _ = a * h ^ (k + 1) := by rw [pow_succ, mul_assoc]
          rw [this m]; group
      _ = a * h ^ m := by group
  have h1 : h ^ r * u * h ^ kv = a * h ^ s := by
    have := mul_left_cancel (a := a ^ 2) (by simpa [mul_assoc, pow_succ] using hcancel_u)
    calc h ^ r * u * h ^ kv = (a ^ 2)⁻¹ * (a ^ 2 * h ^ r * u * h ^ kv) := by group
      _ = (a ^ 2)⁻¹ * (a ^ 3 * h ^ s) := by rw [← hcancel_u]
      _ = a * h ^ s := by group
  have hhk_pow : (h ^ kv)⁻¹ = h ^ (3 - kv % 3) := by
    have hkm : h ^ kv = h ^ (kv % 3) := by
      conv_lhs => rw [← Nat.div_add_mod kv 3]
      rw [pow_add, pow_mul, hh3, one_pow, one_mul]
    rw [hkm]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt kv (by omega))), hh3]
  have hu_eq : u = a * h ^ (r + s + (3 - kv % 3)) := by
    calc u = (h ^ r)⁻¹ * (h ^ r * u * h ^ kv) * (h ^ kv)⁻¹ := by group
      _ = (h ^ r)⁻¹ * (a * h ^ s) * (h ^ kv)⁻¹ := by rw [h1]
      _ = ((h ^ r)⁻¹ * a) * h ^ s * (h ^ kv)⁻¹ := by group
      _ = (a * h ^ r) * h ^ s * h ^ (3 - kv % 3) := by rw [ha_comm_inv_pow, hhk_pow]
      _ = a * h ^ (r + s + (3 - kv % 3)) := by simp [pow_add, mul_assoc]
  have hpow_mem : ∀ m : ℕ, a * h ^ m ∈ ({a, a * h, a * h ^ 2} : Finset G) := by
    intro m
    have hm : h ^ m = h ^ (m % 3) := by
      conv_lhs => rw [← Nat.div_add_mod m 3]
      rw [pow_add, pow_mul, hh3, one_pow, one_mul]
    rw [hm]
    have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
    match hmod : m % 3 with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | _ + 3 => omega
  exact huT (hu_eq ▸ hpow_mem _)

end SizeThree

/-! ## Section 3: Triviality of Homomorphisms from Perfect Groups into `S₄` -/

section S4Perfect

private def v4Elems : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
   Equiv.swap 0 3 * Equiv.swap 1 2}

private theorem s4_comm_even_in_v4 :
    ∀ σ τ : Equiv.Perm (Fin 4),
      Equiv.Perm.sign σ = 1 → Equiv.Perm.sign τ = 1 → σ * τ * σ⁻¹ * τ⁻¹ ∈ v4Elems := by
  decide

private theorem v4Elems_comm :
    ∀ σ ∈ v4Elems, ∀ τ ∈ v4Elems, σ * τ = τ * σ := by
  decide

private theorem v4Elems_one : (1 : Equiv.Perm (Fin 4)) ∈ v4Elems := by decide

private theorem v4Elems_mul :
    ∀ σ ∈ v4Elems, ∀ τ ∈ v4Elems, σ * τ ∈ v4Elems := by
  decide

private theorem v4Elems_inv :
    ∀ σ ∈ v4Elems, σ⁻¹ ∈ v4Elems := by
  decide

private noncomputable def embedPermFin4 {n : ℕ} (hn : n ≤ 4) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin 4) where
  toFun σ :=
    { toFun := fun i => if h : i.val < n then Fin.castLE hn (σ ⟨i.val, h⟩) else i
      invFun := fun i => if h : i.val < n then Fin.castLE hn (σ⁻¹ ⟨i.val, h⟩) else i
      left_inv := fun i => by
        dsimp only
        by_cases h : i.val < n
        · have h2 : (Fin.castLE hn (σ ⟨i.val, h⟩)).val < n := (σ ⟨i.val, h⟩).isLt
          rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h2)]
          ext
          simp
        · simp [h]
      right_inv := fun i => by
        dsimp only
        by_cases h : i.val < n
        · have h2 : (Fin.castLE hn (σ⁻¹ ⟨i.val, h⟩)).val < n := (σ⁻¹ ⟨i.val, h⟩).isLt
          rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h2)]
          ext
          simp
        · simp [h] }
  map_one' := by
    ext i
    simp only [Equiv.Perm.coe_one, Equiv.coe_fn_mk, id_eq]
    by_cases h : i.val < n
    · simp [h]
    · simp [h]
  map_mul' σ τ := by
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    by_cases h : i.val < n
    · simp [h]
    · simp [h]

private theorem embedPermFin4_injective {n : ℕ} (hn : n ≤ 4) :
    Function.Injective (embedPermFin4 hn) := by
  intro σ τ hst
  ext i
  have h := congrArg (fun p => (p (Fin.castLE hn i)).val) hst
  simpa [embedPermFin4, i.isLt] using h

theorem trivial_hom_of_perfect_to_perm_le_four {M : Type*} [Group M]
    (hperf : commutator M = ⊤) {n : ℕ} (hn : n ≤ 4) (f : M →* Equiv.Perm (Fin n)) (x : M) :
    f x = 1 := by
  let ι : Equiv.Perm (Fin n) →* Equiv.Perm (Fin 4) := embedPermFin4 hn
  let g : M →* Equiv.Perm (Fin 4) := ι.comp f
  have hι_inj : Function.Injective ι := embedPermFin4_injective hn
  suffices hg : ∀ y : M, g y = 1 from hι_inj (by simpa [g] using hg x)
  have hsign1 : ∀ y : M, Equiv.Perm.sign (g y) = 1 := by
    have hker : ∀ y ∈ commutator M, Equiv.Perm.sign (g y) = 1 := by
      intro y hy
      rw [commutator_eq_closure] at hy
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨a, b, rfl⟩
        rw [map_commutatorElement, map_commutatorElement]
        exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
      | one => simp
      | mul a b _ _ ha hb => simp [ha, hb]
      | inv a _ ha => simp [ha]
    intro y
    exact hker y (hperf ▸ Subgroup.mem_top y)
  have hV4 : ∀ y : M, g y ∈ v4Elems := by
    have hker : ∀ y ∈ commutator M, g y ∈ v4Elems := by
      intro y hy
      rw [commutator_eq_closure] at hy
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨a, b, rfl⟩
        simpa [commutatorElement_def, map_mul, map_inv] using
          s4_comm_even_in_v4 (g a) (g b) (hsign1 a) (hsign1 b)
      | one => simpa using v4Elems_one
      | mul a b _ _ ha hb =>
        rw [map_mul]
        exact v4Elems_mul (g a) ha (g b) hb
      | inv a _ ha =>
        rw [map_inv]
        exact v4Elems_inv (g a) ha
    intro y
    exact hker y (hperf ▸ Subgroup.mem_top y)
  have hg_comm : ∀ y z : M, g y * g z * (g y)⁻¹ * (g z)⁻¹ = 1 := by
    intro y z
    rw [v4Elems_comm (g y) (hV4 y) (g z) (hV4 z)]
    group
  have hker : ∀ y ∈ commutator M, g y = 1 := by
    intro y hy
    rw [commutator_eq_closure] at hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨a, b, rfl⟩
      simpa [commutatorElement_def, map_mul, map_inv] using hg_comm a b
    | one => simp
    | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha => simp [ha]
  intro y
  exact hker y (hperf ▸ Subgroup.mem_top y)

end S4Perfect

/-! ## Section 4: Normal Boundary-1 Generation Theorem -/

section NormalBoundary

private theorem erase_union_singleton_of_boundary_one {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hcard : X.card = Y.card)
    {x z : α} (hx : X \ Y = {x}) (hz : z ∈ Y \ X) :
    Y = insert z (X.erase x) := by
  have hxX : x ∈ X := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hzX : z ∉ X := (Finset.mem_sdiff.mp hz).2
  have hz_not : z ∉ X.erase x := fun hm => hzX (Finset.mem_of_mem_erase hm)
  apply (Finset.eq_of_subset_of_card_le _ _).symm
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_erase] at hy
    rcases hy with rfl | ⟨hyx, hyX⟩
    · exact (Finset.mem_sdiff.mp hz).1
    · by_contra hyY
      have : y ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hyX, hyY⟩
      rw [hx, Finset.mem_singleton] at this
      exact hyx this
  · rw [Finset.card_insert_of_notMem hz_not, Finset.card_erase_of_mem hxX, ← hcard]
    have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨z, (Finset.mem_sdiff.mp hz).1⟩
    omega

private theorem sdiff_card_one_symm {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hcard : X.card = Y.card) (hs : (X \ Y).card = 1) : (Y \ X).card = 1 := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  omega

/-- **Normal Boundary-1 Generation Theorem**:
If `2 ≤ X.card`, `X ⊆ c * M` sits inside a single left coset of `M ≤ G`, every `u ∈ M` satisfies
`u * X = X * u`, and `S = {g ∈ M | g ≠ 1 ∧ |X \ X * g| = 1}` generates `M`, then EITHER:
- `(a)` `S ⊆ {g, g⁻¹}` for some `g ∈ S` (so `M` is cyclic `⟨g⟩`), OR
- `(b)` `∃ z ∉ X, ∀ w, c⁻¹ * w ∈ M → w ∈ X ∨ w = z` (so `X = c * M \ {z}`). -/
theorem normal_boundary_one_generation {G : Type*} [Group G] [DecidableEq G]
    (M : Subgroup G) (c : G) (X : Finset G) (hX2 : 2 ≤ X.card)
    (hXM : ∀ x ∈ X, c⁻¹ * x ∈ M)
    (hnorm : ∀ u ∈ M, X.image (u * ·) = X.image (· * u))
    (hgen : M ≤ Subgroup.closure {g : G | g ∈ M ∧ g ≠ 1 ∧ (X \ X.image (· * g)).card = 1}) :
    (∃ g ∈ M, g ≠ 1 ∧ (X \ X.image (· * g)).card = 1 ∧
      ∀ r ∈ M, r ≠ 1 → (X \ X.image (· * r)).card = 1 → r = g ∨ r = g⁻¹) ∨
    (∃ z : G, z ∉ X ∧ ∀ w : G, c⁻¹ * w ∈ M → w ∈ X ∨ w = z) := by
  let S : Set G := {g : G | g ∈ M ∧ g ≠ 1 ∧ (X \ X.image (· * g)).card = 1}
  have imgR_card : ∀ g : G, (X.image (· * g)).card = X.card := fun g =>
    Finset.card_image_of_injective X (fun a b hab => mul_right_cancel hab)
  have imgL_card : ∀ g : G, (X.image (g * ·)).card = X.card := fun g =>
    Finset.card_image_of_injective X (fun a b hab => mul_left_cancel hab)
  have inv_mem_S : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    rcases hg with ⟨hgM, hgne, hgc⟩
    refine ⟨M.inv_mem hgM, inv_ne_one.mpr hgne, ?_⟩
    have hbij : ((X.image (· * g)) \ X).card = 1 :=
      sdiff_card_one_symm (imgR_card g).symm hgc
    have himg : (X \ X.image (· * g⁻¹)) = ((X.image (· * g)) \ X).image (· * g⁻¹) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hyX, hygi⟩
        refine ⟨y * g, ⟨⟨y, hyX, rfl⟩, fun hyX' => hygi ⟨y * g, hyX', by simp⟩⟩, by simp⟩
      · rintro ⟨w, ⟨⟨x, hxX, rfl⟩, hxX'⟩, rfl⟩
        exact ⟨by simpa using hxX, fun ⟨x', hx'X, hx'eq⟩ => hxX' (by
          have : x' = x * g := by simpa [mul_assoc] using congrArg (· * g) hx'eq
          rw [← this]; exact hx'X)⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel hab), hbij]
  have extract_xz : ∀ g ∈ S, ∃ x_g z_g : G,
      X \ X.image (· * g) = {x_g} ∧ X.image (· * g) \ X = {z_g} ∧ z_g ∉ X := by
    intro g hg
    obtain ⟨x_g, hx_g⟩ := Finset.card_eq_one.mp hg.2.2
    obtain ⟨z_g, hz_g⟩ := Finset.card_eq_one.mp (sdiff_card_one_symm (imgR_card g).symm hg.2.2)
    have hz_not : z_g ∉ X := (Finset.mem_sdiff.mp (hz_g ▸ Finset.mem_singleton_self z_g)).2
    exact ⟨x_g, z_g, hx_g, hz_g, hz_not⟩
  have z_inv_eq : ∀ g (hg : g ∈ S) x_g z_g,
      X \ X.image (· * g) = {x_g} → X.image (· * g) \ X = {z_g} →
      X \ X.image (· * g⁻¹) = {z_g * g⁻¹} ∧ X.image (· * g⁻¹) \ X = {x_g * g⁻¹} ∧
      X.image (g⁻¹ * ·) \ X = {g⁻¹ * x_g} := by
    intro g hg x_g z_g hxg hzg
    have h1 : X \ X.image (· * g⁻¹) = {z_g * g⁻¹} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro w hw
        rw [Finset.mem_singleton] at hw
        subst hw
        have hzmem : z_g ∈ X.image (· * g) \ X := hzg ▸ Finset.mem_singleton_self z_g
        rcases Finset.mem_sdiff.mp hzmem with ⟨hzimg, hznot⟩
        rcases Finset.mem_image.mp hzimg with ⟨y, hyX, hyz⟩
        refine Finset.mem_sdiff.mpr ⟨by rw [← hyz, mul_inv_cancel_right]; exact hyX, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, huX, hueq⟩
        have huz : u = z_g := by simpa using congrArg (· * g) hueq
        exact hznot (huz ▸ huX)
      · have hgi := (inv_mem_S g hg).2.2
        rw [hgi]
        simp
    have h2 : X.image (· * g⁻¹) \ X = {x_g * g⁻¹} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro w hw
        rw [Finset.mem_singleton] at hw
        subst hw
        have hxmem : x_g ∈ X \ X.image (· * g) := hxg ▸ Finset.mem_singleton_self x_g
        rcases Finset.mem_sdiff.mp hxmem with ⟨hxX, hxnot⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem (· * g⁻¹) hxX, ?_⟩
        intro hmem
        exact hxnot (Finset.mem_image.mpr ⟨x_g * g⁻¹, hmem, by simp⟩)
      · have hgi := sdiff_card_one_symm (imgR_card g⁻¹).symm (inv_mem_S g hg).2.2
        rw [hgi]
        simp
    have h3 : X.image (g⁻¹ * ·) \ X = {g⁻¹ * x_g} := by
      have hnorm_gi : X.image (g⁻¹ * ·) = X.image (· * g⁻¹) := hnorm g⁻¹ (M.inv_mem hg.1)
      rw [hnorm_gi]
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro w hw
        rw [Finset.mem_singleton] at hw
        subst hw
        have hxmem : x_g ∈ X \ X.image (· * g) := hxg ▸ Finset.mem_singleton_self x_g
        rcases Finset.mem_sdiff.mp hxmem with ⟨hxX, hxnot⟩
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [← hnorm_gi]
          exact Finset.mem_image_of_mem (g⁻¹ * ·) hxX
        · intro hmem
          have hximg : x_g ∈ X.image (g * ·) := by
            refine Finset.mem_image.mpr ⟨g⁻¹ * x_g, hmem, by simp⟩
          rw [hnorm g hg.1] at hximg
          exact hxnot hximg
      · have hgi := sdiff_card_one_symm (imgR_card g⁻¹).symm (inv_mem_S g hg).2.2
        rw [hgi]
        simp
    exact ⟨h1, h2, h3⟩
  by_cases hsame : ∀ g₁ ∈ S, ∀ g₂ ∈ S, X.image (· * g₁) \ X = X.image (· * g₂) \ X
  · right -- Constant exterior boundary element `z₀` makes `insert z₀ X` right-`M`-invariant
    have hexS : ∃ g₀ ∈ S, True := by
      by_contra hno
      have hSempty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg => hno ⟨g, hg, trivial⟩
      have hMle1 : M ≤ ⊥ := by
        intro u hu
        have hucl := hgen hu
        have hSdef : {g : G | g ∈ M ∧ g ≠ 1 ∧ (X \ X.image (· * g)).card = 1} = ∅ := hSempty
        rw [hSdef, Subgroup.closure_empty] at hucl
        exact hucl
      have hXle1 : X.card ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => by
        have h1 : c⁻¹ * x₁ = 1 := hMle1 (hXM x₁ hx₁)
        have h2 : c⁻¹ * x₂ = 1 := hMle1 (hXM x₂ hx₂)
        exact mul_left_cancel (a := c⁻¹) (h1.trans h2.symm)
      omega
    rcases hexS with ⟨g₀, hg₀, _⟩
    obtain ⟨x₀, z₀, _, hz₀_eq, hz₀_not⟩ := extract_xz g₀ hg₀
    refine ⟨z₀, hz₀_not, ?_⟩
    let W : Finset G := insert z₀ X
    have hW_inv : ∀ u ∈ M, W.image (· * u) = W := by
      have hW_S : ∀ g ∈ S, W.image (· * g) = W := by
        intro g hg
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hwW, rfl⟩
          simp only [W, Finset.mem_insert] at hwW ⊢
          rcases hwW with hwz | hwX
          · have hgi := inv_mem_S g hg
            have hsame_gi := hsame g₀ hg₀ g⁻¹ hgi
            rw [hz₀_eq] at hsame_gi
            have hz_sdiff : z₀ ∈ X.image (· * g⁻¹) \ X := hsame_gi.symm ▸ Finset.mem_singleton_self z₀
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hz_sdiff).1 with ⟨y, hyX, hyz⟩
            right; rw [hwz, ← hyz, inv_mul_cancel_right]; exact hyX
          · by_cases hwg : w * g ∈ X
            · exact Or.inr hwg
            · have : w * g ∈ X.image (· * g) \ X :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem (· * g) hwX, hwg⟩
              rw [← hsame g₀ hg₀ g hg, hz₀_eq, Finset.mem_singleton] at this
              exact Or.inl this
        · exact (Finset.card_image_of_injective W (fun a b hab => mul_right_cancel hab)).symm.le
      have hW_cl : ∀ u ∈ Subgroup.closure S, W.image (· * u) = W := by
        intro u hucl
        induction hucl using Subgroup.closure_induction with
        | mem g hg => exact hW_S g hg
        | one => simp
        | mul u v _ _ ihu ihv =>
          calc W.image (· * (u * v)) = (W.image (· * u)).image (· * v) := by
                rw [Finset.image_image]; congr 1; funext a; simp [mul_assoc]
            _ = W := by rw [ihu, ihv]
        | inv u _ ihu =>
          have h1 : (W.image (· * u)).image (· * u⁻¹) = W := by
            rw [Finset.image_image]; ext y; simp
          calc W.image (· * u⁻¹) = (W.image (· * u)).image (· * u⁻¹) := by rw [ihu]
            _ = W := h1
      exact fun u hu => hW_cl u (hgen hu)
    intro w hcw
    obtain ⟨x_any, hx_any⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hdiff : x_any⁻¹ * w ∈ M := by
      have hxM := hXM x_any hx_any
      have h1 : (c⁻¹ * x_any)⁻¹ * (c⁻¹ * w) ∈ M := M.mul_mem (M.inv_mem hxM) hcw
      simpa [mul_assoc] using h1
    have hwW : w ∈ W.image (· * (x_any⁻¹ * w)) :=
      Finset.mem_image.mpr ⟨x_any, Finset.mem_insert_of_mem hx_any, by simp⟩
    rw [hW_inv _ hdiff] at hwW
    simp only [W, Finset.mem_insert] at hwW
    exact hwW.symm
  · -- Non-constant exterior boundaries: comparing `(X * b) * a = b * (X * a)` pins a common
    -- interior boundary point `xg` so `X.erase xg` is `M`-invariant, contradicting `2 ≤ |X|`.
    left
    push Not at hsame
    rcases hsame with ⟨g₀, hg₀, h₀, hh₀, hne_z⟩
    have key_claim : ∀ a (ha : a ∈ S) b (hb : b ∈ S) x_a z_a x_b z_b,
        X \ X.image (· * a) = {x_a} → X.image (· * a) \ X = {z_a} →
        X \ X.image (· * b) = {x_b} → X.image (· * b) \ X = {z_b} →
        z_a ≠ z_b → z_a = x_b * a ∧ z_b = b * x_a := by
      intro a ha b hb x_a z_a x_b z_b hxa hza hxb hzb hzne
      have hza_not : z_a ∉ X := (Finset.mem_sdiff.mp (hza ▸ Finset.mem_singleton_self z_a)).2
      have hzb_not : z_b ∉ X := (Finset.mem_sdiff.mp (hzb ▸ Finset.mem_singleton_self z_b)).2
      have hxa_mem : x_a ∈ X := (Finset.mem_sdiff.mp (hxa ▸ Finset.mem_singleton_self x_a)).1
      have hxb_mem : x_b ∈ X := (Finset.mem_sdiff.mp (hxb ▸ Finset.mem_singleton_self x_b)).1
      have hXb : X.image (· * b) = insert z_b (X.erase x_b) :=
        erase_union_singleton_of_boundary_one (imgR_card b).symm hxb
          (hzb ▸ Finset.mem_singleton_self z_b)
      have hXa : X.image (· * a) = insert z_a (X.erase x_a) :=
        erase_union_singleton_of_boundary_one (imgR_card a).symm hxa
          (hza ▸ Finset.mem_singleton_self z_a)
      have hb_eq : (X.image (· * b)).image (· * a) = (X.image (· * a)).image (b * ·) := by
        rw [← hnorm b hb.1, Finset.image_image, Finset.image_image]
        congr 1; funext w; simp [mul_assoc]
      have hz_part1 : z_a = x_b * a := by
        by_contra hne_xa
        have hza_L : z_a ∈ ((X.image (· * b)).image (· * a)) \ X := by
          refine Finset.mem_sdiff.mpr ⟨?_, hza_not⟩
          have hz_in_Xa : z_a ∈ X.image (· * a) := (Finset.mem_sdiff.mp (hza ▸ Finset.mem_singleton_self z_a)).1
          rcases Finset.mem_image.mp hz_in_Xa with ⟨u, huX, huz⟩
          refine Finset.mem_image.mpr ⟨u, ?_, huz⟩
          by_contra hu_not
          have hu_sdiff : u ∈ X \ X.image (· * b) := Finset.mem_sdiff.mpr ⟨huX, hu_not⟩
          rw [hxb, Finset.mem_singleton] at hu_sdiff
          exact hne_xa (huz ▸ hu_sdiff ▸ rfl)
        rw [hb_eq, hXa] at hza_L
        rcases Finset.mem_sdiff.mp hza_L with ⟨hza_R, _⟩
        rcases Finset.mem_image.mp hza_R with ⟨v, hv, hv_eq⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hv
        rcases hv with hvz | ⟨_, hvX⟩
        · exact hb.2.1 (mul_right_cancel (b := z_a) (by simpa [hvz] using hv_eq))
        · have hv_mem : b * v ∈ X.image (b * ·) := Finset.mem_image_of_mem (b * ·) hvX
          rw [hnorm b hb.1, hXb, hv_eq] at hv_mem
          simp only [Finset.mem_insert, Finset.mem_erase] at hv_mem
          rcases hv_mem with heq | ⟨_, hzX⟩
          · exact hzne heq
          · exact hza_not hzX
      have hz_part2 : z_b = b * x_a := by
        by_contra hne_bx
        have hzb_R : z_b ∈ ((X.image (· * a)).image (b * ·)) \ X := by
          refine Finset.mem_sdiff.mpr ⟨?_, hzb_not⟩
          have hzb_in_Xb : z_b ∈ X.image (· * b) := (Finset.mem_sdiff.mp (hzb ▸ Finset.mem_singleton_self z_b)).1
          rw [← hnorm b hb.1] at hzb_in_Xb
          rcases Finset.mem_image.mp hzb_in_Xb with ⟨u, huX, huz⟩
          refine Finset.mem_image.mpr ⟨u, ?_, huz⟩
          by_contra hu_not
          have hu_sdiff : u ∈ X \ X.image (· * a) := Finset.mem_sdiff.mpr ⟨huX, hu_not⟩
          rw [hxa, Finset.mem_singleton] at hu_sdiff
          exact hne_bx (huz ▸ hu_sdiff ▸ rfl)
        rw [← hb_eq, hXb] at hzb_R
        rcases Finset.mem_sdiff.mp hzb_R with ⟨hzb_L, _⟩
        rcases Finset.mem_image.mp hzb_L with ⟨v, hv, hv_eq⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hv
        rcases hv with hvz | ⟨_, hvX⟩
        · exact ha.2.1 (mul_left_cancel (a := z_b) (by simpa [hvz] using hv_eq))
        · have hv_mem : v * a ∈ X.image (· * a) := Finset.mem_image_of_mem (· * a) hvX
          rw [hXa, hv_eq] at hv_mem
          simp only [Finset.mem_insert, Finset.mem_erase] at hv_mem
          rcases hv_mem with heq | ⟨_, hzX⟩
          · exact hzne heq.symm
          · exact hzb_not hzX
      exact ⟨hz_part1, hz_part2⟩
    by_cases hcyc : ∀ r ∈ M, r ≠ 1 → (X \ X.image (· * r)).card = 1 → r = g₀ ∨ r = g₀⁻¹
    · exact ⟨g₀, hg₀.1, hg₀.2.1, hg₀.2.2, hcyc⟩
    · exfalso
      push Not at hcyc
      rcases hcyc with ⟨r, hrM, hrne, hrc, hrg1, hrgi⟩
      have hrS : r ∈ S := ⟨hrM, hrne, hrc⟩
      have hpair : ∃ g' ∈ S, ∃ h' ∈ S, X.image (· * g') \ X ≠ X.image (· * h') \ X ∧ h' ≠ g'⁻¹ := by
        by_cases h_inv : h₀ ≠ g₀⁻¹
        · exact ⟨g₀, hg₀, h₀, hh₀, hne_z, h_inv⟩
        · have h_eq_inv : h₀ = g₀⁻¹ := not_not.mp h_inv
          rw [h_eq_inv] at hne_z
          by_cases hr_diff : X.image (· * r) \ X = X.image (· * g₀) \ X
          · exact ⟨g₀⁻¹, inv_mem_S g₀ hg₀, r, hrS, fun heq => hne_z (hr_diff.symm.trans heq.symm),
              fun heq => hrg1 (by simpa using heq)⟩
          · exact ⟨g₀, hg₀, r, hrS, fun heq => hr_diff heq.symm, hrgi⟩
      rcases hpair with ⟨g', hg', h', hh', hgh_ne, hgh_inv⟩
      obtain ⟨xg, zg, hxg, hzg, hzg_not⟩ := extract_xz g' hg'
      obtain ⟨xh, zh, hxh, hzh, hzh_not⟩ := extract_xz h' hh'
      have hzg_ne_zh : zg ≠ zh := fun heq => hgh_ne (by rw [hzg, hzh, heq])
      have key_gh := key_claim g' hg' h' hh' xg zg xh zh hxg hzg hxh hzh hzg_ne_zh
      have hh'i := inv_mem_S h' hh'
      have hg'i := inv_mem_S g' hg'
      have hhi_inv := z_inv_eq h' hh' xh zh hxh hzh
      have hgi_inv := z_inv_eq g' hg' xg zg hxg hzg
      have hzg_ne_zhi : zg ≠ xh * h'⁻¹ := by
        intro heq
        have heq2 : xh * g' = xh * h'⁻¹ := key_gh.1.symm.trans heq
        exact hgh_inv (inv_injective (by simpa using mul_left_cancel heq2 |>.symm))
      have hzh_ne_zgi : zh ≠ xg * g'⁻¹ := by
        have h_eq_inv_img : (g'⁻¹ * xg : G) = xg * g'⁻¹ := by
          have h1 : X.image (· * g'⁻¹) \ X = X.image (g'⁻¹ * ·) \ X := by rw [hnorm g'⁻¹ (M.inv_mem hg'.1)]
          rw [hgi_inv.2.1, hgi_inv.2.2] at h1
          exact (Finset.singleton_inj.mp h1).symm
        intro heq
        have heq2 : h' * xg = g'⁻¹ * xg := key_gh.2.symm.trans (heq.trans h_eq_inv_img.symm)
        exact hgh_inv (mul_right_cancel heq2)
      have hhi_diff : X.image (· * g') \ X ≠ X.image (· * h'⁻¹) \ X := by
        rw [hzg, hhi_inv.2.1]; exact fun heq => hzg_ne_zhi (Finset.singleton_inj.mp heq)
      have hgi_diff : X.image (· * h') \ X ≠ X.image (· * g'⁻¹) \ X := by
        rw [hzh, hgi_inv.2.1]; exact fun heq => hzh_ne_zgi (Finset.singleton_inj.mp heq)
      have key_ghi := key_claim g' hg' h'⁻¹ hh'i xg zg (zh * h'⁻¹) (xh * h'⁻¹)
        hxg hzg hhi_inv.1 hhi_inv.2.1 hzg_ne_zhi
      have key_hgi := key_claim h' hh' g'⁻¹ hg'i xh zh (zg * g'⁻¹) (xg * g'⁻¹)
        hxh hzh hgi_inv.1 hgi_inv.2.1 hzh_ne_zgi
      have h_x_eq : xh = xg := by
        have heq := key_hgi.2
        have h_inv_comm : (g'⁻¹ * xg : G) = xg * g'⁻¹ := by
          have h1 : X.image (· * g'⁻¹) \ X = X.image (g'⁻¹ * ·) \ X := by rw [hnorm g'⁻¹ (M.inv_mem hg'.1)]
          rw [hgi_inv.2.1, hgi_inv.2.2] at h1
          exact (Finset.singleton_inj.mp h1).symm
        rw [← h_inv_comm] at heq
        exact (mul_left_cancel heq).symm
      have hx_stable : ∀ s ∈ S, (X.erase xg).image (· * s) = X.erase xg := by
        have h_fix_of_zx : ∀ a (ha : a ∈ S), X \ X.image (· * a) = {xg} →
            X.image (· * a) \ X = {xg * a} → (X.erase xg).image (· * a) = X.erase xg := by
          intro a _ hxa hza
          have hXa := erase_union_singleton_of_boundary_one (imgR_card a).symm hxa
            (hza ▸ Finset.mem_singleton_self (xg * a))
          have hsub : (X.erase xg).image (· * a) ⊆ X.erase xg := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
            have hu' := Finset.mem_erase.mp hu
            have hum : u * a ∈ X.image (· * a) := Finset.mem_image_of_mem (· * a) hu'.2
            have hunot : u * a ≠ xg * a := fun heq => hu'.1 (mul_right_cancel heq)
            have hu_in_X : u * a ∈ X := by
              by_contra hnot
              have : u * a ∈ X.image (· * a) \ X := Finset.mem_sdiff.mpr ⟨hum, hnot⟩
              rw [hza, Finset.mem_singleton] at this
              exact hunot this
            refine Finset.mem_erase.mpr ⟨?_, hu_in_X⟩
            intro heq
            have hnot : xg ∉ X.image (· * a) := (Finset.mem_sdiff.mp (hxa ▸ Finset.mem_singleton_self xg)).2
            exact hnot (heq ▸ hum)
          exact Finset.eq_of_subset_of_card_le hsub
            (Finset.card_image_of_injective _ (fun x y hxy => mul_right_cancel hxy)).symm.le
        have hzg_eq : zg = xg * g' := key_gh.1.trans (by rw [h_x_eq])
        have hzh_eq : zh = xh * h' := by
          have h1 : zh * h'⁻¹ * g' = xg * g' := key_ghi.1.symm.trans hzg_eq
          have h2 : zh * h'⁻¹ = xg := mul_right_cancel h1
          simpa [← h_x_eq] using congrArg (· * h') h2
        have hfix_g : (X.erase xg).image (· * g') = X.erase xg :=
          h_fix_of_zx g' hg' hxg (hzg_eq ▸ hzg)
        have hfix_h : (X.erase xg).image (· * h') = X.erase xg :=
          h_fix_of_zx h' hh' (by rw [← h_x_eq]; exact hxh) (by rw [← h_x_eq, ← hzh_eq]; exact hzh)
        have hfix_inv : ∀ a : G, (X.erase xg).image (· * a) = X.erase xg →
            (X.erase xg).image (· * a⁻¹) = X.erase xg := by
          intro a ha
          have h1 : ((X.erase xg).image (· * a)).image (· * a⁻¹) = X.erase xg := by
            rw [Finset.image_image]; ext y; simp
          calc (X.erase xg).image (· * a⁻¹) = ((X.erase xg).image (· * a)).image (· * a⁻¹) := by rw [ha]
            _ = X.erase xg := h1
        intro s hs
        by_cases hsg : s = g'
        · exact hsg ▸ hfix_g
        by_cases hsgi : s = g'⁻¹
        · exact hsgi ▸ hfix_inv g' hfix_g
        by_cases hsh : s = h'
        · exact hsh ▸ hfix_h
        by_cases hshi : s = h'⁻¹
        · exact hshi ▸ hfix_inv h' hfix_h
        obtain ⟨xs, zs, hxs, hzs, _⟩ := extract_xz s hs
        have hstep : ∀ a (ha : a ∈ S) za, X \ X.image (· * a) = {xg} →
            X.image (· * a) \ X = {za} → za = xg * a → zs ≠ za →
            (X.erase xg).image (· * s) = X.erase xg := by
          intro a ha za hxa hza hza_eq hne_za
          have key_as := key_claim a ha s hs xg za xs zs hxa hza hxs hzs hne_za.symm
          have key_sa := key_claim s hs a ha xs zs xg za hxs hzs hxa hza hne_za
          have hxs_eq : xs = xg := mul_right_cancel (key_as.1.symm.trans hza_eq)
          exact h_fix_of_zx s hs (hxs_eq ▸ hxs) (key_sa.1 ▸ hzs)
        by_cases hne_zg : zs ≠ zg
        · exact hstep g' hg' zg hxg hzg hzg_eq hne_zg
        · have hne_zh : zs ≠ zh := fun heq => hzg_ne_zh ((not_not.mp hne_zg).symm.trans heq)
          exact hstep h' hh' zh (by rw [← h_x_eq]; exact hxh) hzh (by rw [← h_x_eq]; exact hzh_eq) hne_zh
      have hxg_mem_X : xg ∈ X := (Finset.mem_sdiff.mp (hxg ▸ Finset.mem_singleton_self xg)).1
      have hne_erase : (X.erase xg).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hxg_mem_X]; omega)
      rcases hne_erase with ⟨w₀, hw₀⟩
      have hw₀_X : w₀ ∈ X := Finset.mem_of_mem_erase hw₀
      have hdiff_M : w₀⁻¹ * xg ∈ M := by
        have h1 : (c⁻¹ * w₀)⁻¹ * (c⁻¹ * xg) ∈ M := M.mul_mem (M.inv_mem (hXM w₀ hw₀_X)) (hXM xg hxg_mem_X)
        simpa [mul_assoc] using h1
      have hfix_cl : ∀ u ∈ Subgroup.closure S, (X.erase xg).image (· * u) = X.erase xg := by
        intro u hucl
        induction hucl using Subgroup.closure_induction with
        | mem s hs => exact hx_stable s hs
        | one => simp
        | mul u v _ _ ihu ihv =>
          calc (X.erase xg).image (· * (u * v)) = ((X.erase xg).image (· * u)).image (· * v) := by
                rw [Finset.image_image]; congr 1; funext a; simp [mul_assoc]
            _ = X.erase xg := by rw [ihu, ihv]
        | inv u _ ihu =>
          have h1 : ((X.erase xg).image (· * u)).image (· * u⁻¹) = X.erase xg := by
            rw [Finset.image_image]; ext y; simp
          calc (X.erase xg).image (· * u⁻¹) = ((X.erase xg).image (· * u)).image (· * u⁻¹) := by rw [ihu]
            _ = X.erase xg := h1
      have hxg_in_erase : xg ∈ X.erase xg := by
        rw [← hfix_cl _ (hgen hdiff_M)]
        exact Finset.mem_image.mpr ⟨w₀, hw₀, by simp⟩
      exact (Finset.mem_erase.mp hxg_in_erase).1 rfl

/-- If `X ⊆ c * ⟨g⟩` has size `k ≥ 2` and `(X \ X * g).card = 1`, then `X` is a geometric
progression `{x₀, x₀ * g, ..., x₀ * g^(k-1)}` of `k` distinct elements with `x₀ * g^k ∉ X` and
`g^j ≠ 1` for all `1 ≤ j ≤ k`. -/
theorem gp_of_cyclic_boundary_one {G : Type*} [Group G] [DecidableEq G]
    (c g : G) (X : Finset G) (_hX2 : 2 ≤ X.card)
    (hXM : ∀ x ∈ X, c⁻¹ * x ∈ Subgroup.zpowers g)
    (hb1 : (X \ X.image (· * g)).card = 1) :
    ∃ x₀ ∈ X,
      (∀ i < X.card, x₀ * g ^ i ∈ X) ∧
      (∀ i < X.card, ∀ j < X.card, x₀ * g ^ i = x₀ * g ^ j → i = j) ∧
      x₀ * g ^ X.card ∉ X ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ X.card → g ^ j ≠ 1) := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hb1
  have hx₀_mem : x₀ ∈ X := (Finset.mem_sdiff.mp (hx₀ ▸ Finset.mem_singleton_self x₀)).1
  have hx₀_not : x₀ ∉ X.image (· * g) :=
    (Finset.mem_sdiff.mp (hx₀ ▸ Finset.mem_singleton_self x₀)).2
  have hback : ∀ w ∈ X, w ≠ x₀ → w * g⁻¹ ∈ X := by
    intro w hwX hwne
    have hwin : w ∈ X.image (· * g) := by
      by_contra hnot
      have hs : w ∈ X \ X.image (· * g) := Finset.mem_sdiff.mpr ⟨hwX, hnot⟩
      rw [hx₀, Finset.mem_singleton] at hs
      exact hwne hs
    rcases Finset.mem_image.mp hwin with ⟨u, huX, rfl⟩
    simpa using huX
  have hpow_pos : ∀ w ∈ X, ∃ r : ℕ, w = x₀ * g ^ r := by
    intro w hwX
    have hxM := hXM x₀ hx₀_mem
    have hwM := hXM w hwX
    have hdiff : x₀⁻¹ * w ∈ Subgroup.zpowers g := by
      have h1 := (Subgroup.zpowers g).mul_mem ((Subgroup.zpowers g).inv_mem hxM) hwM
      simpa [mul_assoc] using h1
    rcases Subgroup.mem_zpowers_iff.mp hdiff with ⟨k, hk⟩
    have hwk : w = x₀ * g ^ k := by
      calc w = x₀ * (x₀⁻¹ * w) := by group
        _ = x₀ * g ^ k := by rw [← hk]
    rcases le_or_gt 0 k with hk0 | hkneg
    · refine ⟨k.toNat, ?_⟩
      rw [hwk, ← zpow_natCast, Int.toNat_of_nonneg hk0]
    · -- `k < 0`: walk backwards from `w` or get a positive power `g ^ d = 1`!
      have h_fin_ord : ∃ d : ℕ, 0 < d ∧ g ^ d = 1 := by
        by_contra hinf
        push Not at hinf
        have hstep : ∀ t : ℕ, x₀ * g ^ (k - (t : ℤ)) ∈ X := by
          intro t
          induction t with
          | zero => simpa using hwk ▸ hwX
          | succ t ih =>
            have hne : x₀ * g ^ (k - (t : ℤ)) ≠ x₀ := by
              intro heq
              have h1 : g ^ (k - (t : ℤ)) = 1 := mul_left_cancel (a := x₀) (by simpa using heq)
              have hneg : k - (t : ℤ) < 0 := by omega
              let d : ℕ := (-(k - (t : ℤ))).toNat
              have hdpos : 0 < d := by dsimp [d]; omega
              have hdz : (d : ℤ) = -(k - (t : ℤ)) := by dsimp [d]; omega
              have hgd : g ^ d = 1 := by
                have := congrArg (·⁻¹) h1
                simpa [← zpow_neg, ← hdz, zpow_natCast] using this
              exact hinf d hdpos hgd
            have hb := hback _ ih hne
            have hsub : x₀ * g ^ (k - (t : ℤ)) * g⁻¹ = x₀ * g ^ (k - ((t + 1 : ℕ) : ℤ)) := by
              rw [mul_assoc, ← zpow_sub_one]
              congr 2; omega
            rwa [hsub] at hb
        let f : Fin (X.card + 1) → X := fun i => ⟨x₀ * g ^ (k - (i.val : ℤ)), hstep i.val⟩
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
        have hval : x₀ * g ^ (k - (i.val : ℤ)) = x₀ * g ^ (k - (j.val : ℤ)) :=
          congrArg Subtype.val hfeq
        have hgz : g ^ ((i.val : ℤ) - (j.val : ℤ)) = 1 := by
          have := mul_left_cancel hval
          calc g ^ ((i.val : ℤ) - (j.val : ℤ)) = (g ^ (k - (j.val : ℤ))) * (g ^ (k - (i.val : ℤ)))⁻¹ := by
                rw [← zpow_neg, ← zpow_add]; congr 1; omega
            _ = 1 := by rw [this, mul_inv_cancel]
        wlog hlt : i.val < j.val generalizing i j
        · have hjlt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hij (Fin.ext heq).symm)
          exact this j i hij.symm hfeq.symm hval.symm (by
            have h1 := congrArg (·⁻¹) hgz
            simpa [← zpow_neg] using h1) hjlt
        let d : ℕ := j.val - i.val
        have hdpos : 0 < d := by dsimp [d]; omega
        have hdz : (d : ℤ) = -((i.val : ℤ) - (j.val : ℤ)) := by dsimp [d]; omega
        have hgd : g ^ d = 1 := by
          have := congrArg (·⁻¹) hgz
          simpa [← zpow_neg, ← hdz, zpow_natCast] using this
        exact hinf d hdpos hgd
      rcases h_fin_ord with ⟨d, hdpos, hgd⟩
      let m : ℕ := (-k).toNat
      have hm : (m : ℤ) = -k := by dsimp [m]; omega
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos
      have hpos_z : 0 ≤ k + ((m * d : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hm]
        calc k + (-k) * (d : ℤ) = (-k) * ((d : ℤ) - 1) := by ring
          _ ≥ 0 := mul_nonneg (by omega) (by omega)
      have hpow_eq : g ^ k = g ^ ((k + ((m * d : ℕ) : ℤ)).toNat) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos_z, zpow_add, zpow_natCast, pow_mul', hgd, one_pow, mul_one]
      exact ⟨(k + ((m * d : ℕ) : ℤ)).toNat, by rw [hwk, hpow_eq]⟩
  have hprefix : ∀ m : ℕ, m ≤ X.card → ∀ i < m, x₀ * g ^ i ∈ X := by
    intro m
    induction m with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro hm i hi
      by_cases him : i < m
      · exact ih (by omega) i him
      · have hieq : i = m := by omega
        subst hieq
        by_cases hi0 : i = 0
        · subst hi0; simpa using hx₀_mem
        · by_contra hnot
          let P : Finset G := (Finset.range i).image (fun j => x₀ * g ^ j)
          have hPsub : P ⊆ X := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
            exact ih (by omega) j (Finset.mem_range.mp hj)
          have hPcard : P.card ≤ i := (Finset.card_image_le).trans (by rw [Finset.card_range])
          have hdiff : (X \ P).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset hPsub]; omega)
          have h_exists_r : ∃ r : ℕ, x₀ * g ^ r ∈ X \ P := by
            rcases hdiff with ⟨w, hw⟩
            obtain ⟨r, rfl⟩ := hpow_pos w (Finset.mem_sdiff.mp hw).1
            exact ⟨r, hw⟩
          let r₀ := Nat.find h_exists_r
          have hr₀_spec : x₀ * g ^ r₀ ∈ X \ P := Nat.find_spec h_exists_r
          have hr₀_X : x₀ * g ^ r₀ ∈ X := (Finset.mem_sdiff.mp hr₀_spec).1
          have hr₀_notP : x₀ * g ^ r₀ ∉ P := (Finset.mem_sdiff.mp hr₀_spec).2
          have hr₀_ge : i ≤ r₀ := by
            by_contra hrlt
            exact hr₀_notP (Finset.mem_image.mpr ⟨r₀, Finset.mem_range.mpr (by omega), rfl⟩)
          have hr₀_ne : r₀ ≠ i := fun heq => hnot (heq ▸ hr₀_X)
          have hr₀_gt : i < r₀ := lt_of_le_of_ne hr₀_ge hr₀_ne.symm
          have hr₀_ne_x₀ : x₀ * g ^ r₀ ≠ x₀ := fun heq =>
            hr₀_notP (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using heq.symm⟩)
          have hback_r : x₀ * g ^ (r₀ - 1) ∈ X := by
            have hb := hback _ hr₀_X hr₀_ne_x₀
            have heq : x₀ * g ^ r₀ * g⁻¹ = x₀ * g ^ (r₀ - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r₀), pow_succ]
              group
            rwa [heq] at hb
          have hback_notP : x₀ * g ^ (r₀ - 1) ∉ P := by
            intro hmemP
            rcases Finset.mem_image.mp hmemP with ⟨j, hj, hj_eq⟩
            have hj_lt : j < i := Finset.mem_range.mp hj
            have hstep_eq : x₀ * g ^ r₀ = x₀ * g ^ (j + 1) := by
              calc x₀ * g ^ r₀ = x₀ * g ^ (r₀ - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
                _ = (x₀ * g ^ (r₀ - 1)) * g := by rw [pow_succ, mul_assoc]
                _ = (x₀ * g ^ j) * g := by rw [hj_eq]
                _ = x₀ * g ^ (j + 1) := by rw [pow_succ, mul_assoc]
            by_cases hji : j + 1 < i
            · exact hr₀_notP (hstep_eq ▸ Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hji, rfl⟩)
            · have hji_eq : j + 1 = i := by omega
              exact hnot (hji_eq ▸ hstep_eq ▸ hr₀_X)
          have hr₀_min := Nat.find_min h_exists_r (by omega : r₀ - 1 < r₀)
          exact hr₀_min (Finset.mem_sdiff.mpr ⟨hback_r, hback_notP⟩)
  have hpow_ne1 : ∀ j : ℕ, 1 ≤ j → j ≤ X.card → g ^ j ≠ 1 := by
    intro j hj1 hjX hgj
    have hmem : x₀ * g ^ (j - 1) ∈ X := hprefix X.card le_rfl (j - 1) (by omega)
    have hx₀_img : x₀ ∈ X.image (· * g) := by
      refine Finset.mem_image.mpr ⟨x₀ * g ^ (j - 1), hmem, ?_⟩
      calc x₀ * g ^ (j - 1) * g = x₀ * g ^ (j - 1 + 1) := by rw [pow_succ, mul_assoc]
        _ = x₀ * g ^ j := by rw [Nat.sub_add_cancel hj1]
        _ = x₀ := by rw [hgj, mul_one]
    exact hx₀_not hx₀_img
  have hinj : ∀ i < X.card, ∀ j < X.card, x₀ * g ^ i = x₀ * g ^ j → i = j := by
    intro i hi j hj heq
    wlog hij : i ≤ j generalizing i j
    · exact (this j hj i hi heq.symm (le_of_not_ge hij)).symm
    by_cases hlt : i < j
    · exfalso
      have h1 : g ^ (j - i) = 1 := by
        have h' := mul_left_cancel heq
        have h'' : g ^ i * g ^ (j - i) = g ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hij, mul_one, ← h']
        exact mul_left_cancel h''
      exact hpow_ne1 (j - i) (by omega) (by omega) h1
    · omega
  have hlast : x₀ * g ^ X.card ∉ X := by
    intro hmem
    let Q : Finset G := (Finset.range X.card).image (fun i => x₀ * g ^ i)
    have hQsub : Q ⊆ X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact hprefix X.card le_rfl i (Finset.mem_range.mp hi)
    have hQcard : Q.card = X.card := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro a ha b hb hab
        exact hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
    have hQX : Q = X := Finset.eq_of_subset_of_card_le hQsub (by omega)
    rw [← hQX] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    have hi_lt := Finset.mem_range.mp hi
    rw [hQcard] at heq
    have h1 : g ^ (X.card - i) = 1 := by
      have h' := mul_left_cancel heq
      have h'' : g ^ i * g ^ (X.card - i) = g ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi_lt), mul_one, h']
      exact mul_left_cancel h''
    exact hpow_ne1 (X.card - i) (by omega) (by omega) h1
  exact ⟨x₀, hx₀_mem, hprefix X.card le_rfl, hinj, hlast, hpow_ne1⟩

end NormalBoundary

end GaoNonabelian
