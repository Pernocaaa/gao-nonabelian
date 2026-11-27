import GaoNonabelian.WindowAndCosetReduction

/-!
# Power-Block Extraction and Interleaved Center-Power Completion

Establishes degree-weighted `2`- and `3`-set `g₀`-power product theorems, extracts `g₀`-power
blocks of size `≤ 3` from multisets over `G \ {g₀}` of size `≥ |G|` (`max count ≤ 3`), and
provides saturation and interleaved completion criteria when `g₀ ^ k₀ ∈ Z(G)`.
-/

namespace GaoNonabelian

/-! ## Section 1: `g₀`-Power Blocks (`IsPowerBlock`) -/

section PowerBlocks

/-- A multiset `V` over `G` is a `g₀`-power block if its elements can be ordered into a list
whose product equals `g₀ ^ V.card`. -/
def IsPowerBlock {G : Type*} [Monoid G] (g₀ : G) (V : Multiset G) : Prop :=
  ∃ L : List G, (L : Multiset G) = V ∧ L.prod = g₀ ^ L.length

theorem isPowerBlock_zero {G : Type*} [Monoid G] (g₀ : G) :
    IsPowerBlock g₀ (0 : Multiset G) :=
  ⟨[], rfl, by simp⟩

theorem isPowerBlock_add {G : Type*} [Monoid G] {g₀ : G} {V₁ V₂ : Multiset G}
    (h₁ : IsPowerBlock g₀ V₁) (h₂ : IsPowerBlock g₀ V₂) :
    IsPowerBlock g₀ (V₁ + V₂) := by
  rcases h₁ with ⟨L₁, rfl, hL₁⟩
  rcases h₂ with ⟨L₂, rfl, hL₂⟩
  refine ⟨L₁ ++ L₂, by simp, ?_⟩
  simp [List.prod_append, hL₁, hL₂, pow_add]

theorem isPowerBlock_list_sum {G : Type*} [Monoid G] {g₀ : G} {Vs : List (Multiset G)}
    (hVs : ∀ V ∈ Vs, IsPowerBlock g₀ V) : IsPowerBlock g₀ Vs.sum := by
  induction Vs with
  | nil => exact isPowerBlock_zero g₀
  | cons V rest ih =>
    simp only [List.sum_cons]
    exact isPowerBlock_add (hVs V List.mem_cons_self)
      (ih fun U hU => hVs U (List.mem_cons_of_mem V hU))

theorem isProductOne_of_isPowerBlock_pad {G : Type*} [Group G] [Fintype G] {g₀ : G}
    {V : Multiset G} (hV : IsPowerBlock g₀ V) (hle : V.card ≤ Fintype.card G) :
    IsProductOne (V + Multiset.replicate (Fintype.card G - V.card) g₀) := by
  rcases hV with ⟨L, rfl, hL⟩
  have hlen : L.length ≤ Fintype.card G := by simpa using hle
  refine ⟨L ++ List.replicate (Fintype.card G - L.length) g₀, ?_, ?_⟩
  · simp [← Multiset.coe_add, Multiset.coe_replicate]
  · rw [List.prod_append, hL, List.prod_replicate, ← pow_add,
      Nat.add_sub_cancel' hlen, pow_card_eq_one]

end PowerBlocks

/-! ## Section 2: Degree-Weighted 2-Set & 3-Set `g₀`-Power Theorems -/

section SetPowerTheorems

open scoped Pointwise

/-- **2-Set `g₀`-Power Theorem**:
In any finite group `G`, if `g₀ ^ d₁ ∉ X₁`, `g₀ ^ d₂ ∉ X₂`, and `|X₁| + |X₂| ≥ |G|`, then
`g₀ ^ (d₁ + d₂) ∈ X₁ * X₂`. -/
theorem two_set_power_theorem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) {d₁ d₂ : ℕ} {X₁ X₂ : Finset G}
    (h₁ : g₀ ^ d₁ ∉ X₁) (h₂ : g₀ ^ d₂ ∉ X₂)
    (hcard : Fintype.card G ≤ X₁.card + X₂.card) :
    g₀ ^ (d₁ + d₂) ∈ X₁ * X₂ := by
  let Y : Finset G := X₂.image (fun x => g₀ ^ (d₁ + d₂) * x⁻¹)
  have hYcard : Y.card = X₂.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact inv_injective (mul_left_cancel hab)
  let U : Finset G := Finset.univ.erase (g₀ ^ d₁)
  have hX₁U : X₁ ⊆ U := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => h₁ (h ▸ hx), Finset.mem_univ x⟩
  have hYU : Y ⊆ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    have hx' : x = g₀ ^ d₂ := by
      have heq : g₀ ^ d₁ * g₀ ^ d₂ = g₀ ^ d₁ * x := by
        rw [← pow_add]
        calc
          g₀ ^ (d₁ + d₂) = (g₀ ^ (d₁ + d₂) * x⁻¹) * x := by group
          _ = g₀ ^ d₁ * x := by rw [h]
      exact (mul_left_cancel heq).symm
    exact h₂ (hx' ▸ hx)
  have hUcard : U.card = Fintype.card G - 1 := by
    simp [U]
  have hunion : (X₁ ∪ Y).card ≤ Fintype.card G - 1 := by
    rw [← hUcard]
    exact Finset.card_le_card (Finset.union_subset hX₁U hYU)
  have hinter_eq := Finset.card_union_add_card_inter X₁ Y
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hinter_pos : 0 < (X₁ ∩ Y).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at ha
  rcases ha with ⟨ha₁, haY⟩
  rcases Finset.mem_image.mp haY with ⟨x₂, hx₂, hax⟩
  refine Finset.mem_mul.mpr ⟨a, ha₁, x₂, hx₂, ?_⟩
  rw [← hax]
  group

/-- Three-set `g₀`-power product lemma: if `g₀ ^ dᵢ ∉ Xᵢ` and `|G| ≤ |X₁| + |X₂| + |X₃|`, then
either `g₀ ^ (dᵢ + dⱼ) ∈ Xᵢ * Xⱼ` for a cyclic pair or
`g₀ ^ (d₁ + d₂ + d₃) ∈ X₁ * X₂ * X₃ ∪ X₂ * X₃ * X₁`. -/
theorem three_set_power_theorem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) {d₁ d₂ d₃ : ℕ} {X₁ X₂ X₃ : Finset G}
    (h₁ : g₀ ^ d₁ ∉ X₁) (h₂ : g₀ ^ d₂ ∉ X₂) (h₃ : g₀ ^ d₃ ∉ X₃)
    (hcard : Fintype.card G ≤ X₁.card + X₂.card + X₃.card) :
    g₀ ^ (d₁ + d₂) ∈ X₁ * X₂ ∨
    g₀ ^ (d₂ + d₃) ∈ X₂ * X₃ ∨
    g₀ ^ (d₃ + d₁) ∈ X₃ * X₁ ∨
    g₀ ^ (d₁ + d₂ + d₃) ∈ X₁ * X₂ * X₃ ∨
    g₀ ^ (d₁ + d₂ + d₃) ∈ X₂ * X₃ * X₁ := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h12, h23, h31, h123, h231⟩
  by_cases hX₁ : X₁ = ∅
  · subst hX₁
    simp only [Finset.card_empty, zero_add] at hcard
    exact h23 (two_set_power_theorem g₀ h₂ h₃ hcard)
  by_cases hX₂ : X₂ = ∅
  · subst hX₂
    simp only [Finset.card_empty, add_zero] at hcard
    exact h31 (two_set_power_theorem g₀ h₃ h₁ (by omega))
  by_cases hX₃ : X₃ = ∅
  · subst hX₃
    simp only [Finset.card_empty, add_zero] at hcard
    exact h12 (two_set_power_theorem g₀ h₁ h₂ hcard)
  let W : Finset G := (insert (g₀ ^ d₁) X₁)ᶜ
  have hins1 : (insert (g₀ ^ d₁) X₁).card = X₁.card + 1 :=
    Finset.card_insert_of_notMem h₁
  have hins_le : X₁.card + 1 ≤ Fintype.card G := by
    rw [← hins1]
    exact Finset.card_le_univ _
  have hWcard : W.card ≤ X₂.card + X₃.card - 1 := by
    dsimp [W]
    rw [Finset.card_compl, hins1]
    omega
  have hmem_W_iff : ∀ u : G, u ∈ W ↔ u ≠ g₀ ^ d₁ ∧ u ∉ X₁ := by
    intro u
    simp [W]
  -- Step A: Show X₂ * g₀^d₃ ⊆ X₂ * X₃
  let P_rest : Finset G :=
    X₃.image (fun z => g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹)
  let P : Finset G := insert 1 P_rest
  let Q : Finset G := X₂.image (fun y => g₀ ^ (d₁ + d₂) * y⁻¹)
  have h1_not_Prest : (1 : G) ∉ P_rest := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hz1⟩
    have heq : g₀ ^ (d₁ + d₂) * g₀ ^ d₃ = g₀ ^ (d₁ + d₂) * z := by
      rw [← pow_add]
      calc
        g₀ ^ (d₁ + d₂ + d₃)
            = (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹) * g₀ ^ (d₁ + d₂) * z := by group
        _ = 1 * g₀ ^ (d₁ + d₂) * z := by rw [hz1]
        _ = g₀ ^ (d₁ + d₂) * z := by group
    have hz_eq : z = g₀ ^ d₃ := (mul_left_cancel heq).symm
    exact h₃ (hz_eq ▸ hz)
  have hPcard : P.card = X₃.card + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_Prest]
    have hinj : Function.Injective
        (fun z : G => g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹) := by
      intro a b hab
      exact inv_injective (mul_left_cancel (mul_right_cancel hab))
    rw [Finset.card_image_of_injective _ hinj]
  have hQcard : Q.card = X₂.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact inv_injective (mul_left_cancel hab)
  have hPQ_sub : P * Q ⊆ W := by
    intro u hu
    rcases Finset.mem_mul.mp hu with ⟨p, hp, q, hq, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    rw [hmem_W_iff]
    rcases Finset.mem_insert.mp hp with rfl | hp_rest
    · constructor
      · intro heq
        have hy_eq : g₀ ^ d₁ * y = g₀ ^ d₁ * g₀ ^ d₂ := by
          rw [← pow_add]
          calc
            g₀ ^ d₁ * y = (1 * (g₀ ^ (d₁ + d₂) * y⁻¹)) * y := by rw [heq]
            _ = g₀ ^ (d₁ + d₂) := by group
        exact h₂ (mul_left_cancel hy_eq ▸ hy)
      · intro hmem
        apply h12
        refine Finset.mem_mul.mpr ⟨_, hmem, y, hy, ?_⟩
        group
    · rcases Finset.mem_image.mp hp_rest with ⟨z, hz, rfl⟩
      have hprod_simp : (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹) *
          (g₀ ^ (d₁ + d₂) * y⁻¹) = g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * y⁻¹ := by group
      rw [hprod_simp]
      constructor
      · intro heq
        apply h23
        have heq' : g₀ ^ d₁ * (y * z) = g₀ ^ d₁ * g₀ ^ (d₂ + d₃) := by
          rw [← pow_add, ← add_assoc]
          calc
            g₀ ^ d₁ * (y * z) = (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * y⁻¹) * (y * z) := by rw [heq]
            _ = g₀ ^ (d₁ + d₂ + d₃) := by group
        rw [← mul_left_cancel heq']
        exact Finset.mem_mul.mpr ⟨y, hy, z, hz, rfl⟩
      · intro hmem
        apply h123
        have hxyz : (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * y⁻¹) * y * z = g₀ ^ (d₁ + d₂ + d₃) := by group
        rw [← hxyz]
        exact Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr ⟨_, hmem, y, hy, rfl⟩, z, hz, rfl⟩
  have hPQ_lt : (P * Q).card < P.card + Q.card - 1 := by
    have hle : (P * Q).card ≤ W.card := Finset.card_le_card hPQ_sub
    omega
  have hstepA : ∀ y ∈ X₂, y * g₀ ^ d₃ ∈ X₂ * X₃ := by
    intro y hy
    have hkemp : ¬ (∀ a ∈ P, ∀ b ∈ Q,
        a * b = 1 * (g₀ ^ (d₁ + d₂) * y⁻¹) → a = 1 ∧ b = g₀ ^ (d₁ + d₂) * y⁻¹) := by
      intro huniq
      have hk := kemperman_nonabelian P Q (Finset.mem_insert_self 1 P_rest)
        (Finset.mem_image_of_mem _ hy) huniq
      omega
    push Not at hkemp
    rcases hkemp with ⟨p, hp, q, hq, hpq, hne⟩
    have hp_ne : p ≠ 1 := by
      intro hp1
      exact hne hp1 (by simpa [hp1] using hpq)
    rcases Finset.mem_insert.mp hp with hp1 | hp_rest
    · exact absurd hp1 hp_ne
    rcases Finset.mem_image.mp hp_rest with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y', hy', rfl⟩
    have hprod_eq : g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (y')⁻¹ = g₀ ^ (d₁ + d₂) * y⁻¹ := by
      calc
        g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (y')⁻¹
            = (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹) * (g₀ ^ (d₁ + d₂) * (y')⁻¹) := by
                group
        _ = 1 * (g₀ ^ (d₁ + d₂) * y⁻¹) := hpq
        _ = g₀ ^ (d₁ + d₂) * y⁻¹ := one_mul _
    have hinv_eq : y' * z * (g₀ ^ (d₁ + d₂ + d₃))⁻¹ = y * (g₀ ^ (d₁ + d₂))⁻¹ := by
      calc
        y' * z * (g₀ ^ (d₁ + d₂ + d₃))⁻¹
            = (g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (y')⁻¹)⁻¹ := by group
        _ = (g₀ ^ (d₁ + d₂) * y⁻¹)⁻¹ := by rw [hprod_eq]
        _ = y * (g₀ ^ (d₁ + d₂))⁻¹ := by group
    have hyz : y' * z = y * g₀ ^ d₃ := by
      calc
        y' * z = (y' * z * (g₀ ^ (d₁ + d₂ + d₃))⁻¹) * g₀ ^ (d₁ + d₂ + d₃) := by group
        _ = (y * (g₀ ^ (d₁ + d₂))⁻¹) * (g₀ ^ (d₁ + d₂) * g₀ ^ d₃) := by
              rw [hinv_eq, pow_add g₀ (d₁ + d₂) d₃]
        _ = y * g₀ ^ d₃ := by group
    rw [← hyz]
    exact Finset.mem_mul.mpr ⟨y', hy', z, hz, rfl⟩
  -- Step B: Show g₀^d₂ * X₃ ⊆ X₂ * X₃
  have hgpow : g₀ ^ (d₁ + d₂ + d₃) = g₀ ^ d₂ * g₀ ^ (d₃ + d₁) := by
    have hexp : d₁ + d₂ + d₃ = d₂ + (d₃ + d₁) := by omega
    rw [hexp, pow_add]
  let P' : Finset G := X₃.image (fun z => z⁻¹ * g₀ ^ (d₃ + d₁))
  let Q'_rest : Finset G :=
    X₂.image (fun y => (g₀ ^ (d₃ + d₁))⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃))
  let Q' : Finset G := insert 1 Q'_rest
  have h1_not_Q'rest : (1 : G) ∉ Q'_rest := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hy1⟩
    have heq : g₀ ^ d₂ * g₀ ^ (d₃ + d₁) = y * g₀ ^ (d₃ + d₁) := by
      calc
        g₀ ^ d₂ * g₀ ^ (d₃ + d₁)
            = g₀ ^ (d₁ + d₂ + d₃) := hgpow.symm
        _ = y * g₀ ^ (d₃ + d₁) * ((g₀ ^ (d₃ + d₁))⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) := by group
        _ = y * g₀ ^ (d₃ + d₁) * 1 := by rw [hy1]
        _ = y * g₀ ^ (d₃ + d₁) := by group
    exact h₂ ((mul_right_cancel heq).symm ▸ hy)
  have hP'card : P'.card = X₃.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact inv_injective (mul_right_cancel hab)
  have hQ'card : Q'.card = X₂.card + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_Q'rest]
    have hinj : Function.Injective
        (fun y : G => (g₀ ^ (d₃ + d₁))⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) := by
      intro a b hab
      exact inv_injective (mul_left_cancel (mul_right_cancel hab))
    rw [Finset.card_image_of_injective _ hinj]
  have hP'Q'_sub : P' * Q' ⊆ W := by
    intro u hu
    rcases Finset.mem_mul.mp hu with ⟨p, hp, q, hq, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    rw [hmem_W_iff]
    rcases Finset.mem_insert.mp hq with rfl | hq_rest
    · constructor
      · intro heq
        apply h₃
        have heq' : z * g₀ ^ d₁ = g₀ ^ d₃ * g₀ ^ d₁ := by
          rw [← pow_add]
          calc
            z * g₀ ^ d₁ = z * ((z⁻¹ * g₀ ^ (d₃ + d₁)) * 1) := by rw [heq]
            _ = g₀ ^ (d₃ + d₁) := by group
        exact mul_right_cancel heq' ▸ hz
      · intro hmem
        apply h31
        refine Finset.mem_mul.mpr ⟨z, hz, _, hmem, ?_⟩
        group
    · rcases Finset.mem_image.mp hq_rest with ⟨y, hy, rfl⟩
      have hprod_simp : (z⁻¹ * g₀ ^ (d₃ + d₁)) *
          ((g₀ ^ (d₃ + d₁))⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) =
          z⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃) := by group
      rw [hprod_simp]
      constructor
      · intro heq
        apply h23
        have heq' : (y * z) * g₀ ^ d₁ = g₀ ^ (d₂ + d₃) * g₀ ^ d₁ := by
          have hexp : d₁ + d₂ + d₃ = (d₂ + d₃) + d₁ := by omega
          rw [← pow_add, ← hexp]
          calc
            (y * z) * g₀ ^ d₁ = (y * z) * (z⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) := by rw [heq]
            _ = g₀ ^ (d₁ + d₂ + d₃) := by group
        rw [← mul_right_cancel heq']
        exact Finset.mem_mul.mpr ⟨y, hy, z, hz, rfl⟩
      · intro hmem
        apply h231
        have hxyz : y * z * (z⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) = g₀ ^ (d₁ + d₂ + d₃) := by group
        rw [← hxyz]
        exact Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr ⟨y, hy, z, hz, rfl⟩, _, hmem, rfl⟩
  have hP'Q'_lt : (P' * Q').card < P'.card + Q'.card - 1 := by
    have hle : (P' * Q').card ≤ W.card := Finset.card_le_card hP'Q'_sub
    omega
  have hstepB : ∀ z ∈ X₃, g₀ ^ d₂ * z ∈ X₂ * X₃ := by
    intro z hz
    have hkemp : ¬ (∀ a ∈ P', ∀ b ∈ Q',
        a * b = (z⁻¹ * g₀ ^ (d₃ + d₁)) * 1 → a = z⁻¹ * g₀ ^ (d₃ + d₁) ∧ b = 1) := by
      intro huniq
      have hk := kemperman_nonabelian P' Q' (Finset.mem_image_of_mem _ hz)
        (Finset.mem_insert_self 1 Q'_rest) huniq
      omega
    push Not at hkemp
    rcases hkemp with ⟨p, hp, q, hq, hpq, hne⟩
    have hq_ne : q ≠ 1 := by
      intro hq1
      exact hne (by simpa [hq1] using hpq) hq1
    rcases Finset.mem_insert.mp hq with hq1 | hq_rest
    · exact absurd hq1 hq_ne
    rcases Finset.mem_image.mp hp with ⟨z', hz', rfl⟩
    rcases Finset.mem_image.mp hq_rest with ⟨y, hy, rfl⟩
    have hprod_eq : (z')⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃) = z⁻¹ * g₀ ^ (d₃ + d₁) := by
      calc
        (z')⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)
            = ((z')⁻¹ * g₀ ^ (d₃ + d₁)) * ((g₀ ^ (d₃ + d₁))⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃)) := by
                group
        _ = (z⁻¹ * g₀ ^ (d₃ + d₁)) * 1 := hpq
        _ = z⁻¹ * g₀ ^ (d₃ + d₁) := mul_one _
    have hinv_eq : (g₀ ^ (d₁ + d₂ + d₃))⁻¹ * y * z' = (g₀ ^ (d₃ + d₁))⁻¹ * z := by
      calc
        (g₀ ^ (d₁ + d₂ + d₃))⁻¹ * y * z'
            = ((z')⁻¹ * y⁻¹ * g₀ ^ (d₁ + d₂ + d₃))⁻¹ := by group
        _ = (z⁻¹ * g₀ ^ (d₃ + d₁))⁻¹ := by rw [hprod_eq]
        _ = (g₀ ^ (d₃ + d₁))⁻¹ * z := by group
    have hyz : y * z' = g₀ ^ d₂ * z := by
      calc
        y * z' = g₀ ^ (d₁ + d₂ + d₃) * ((g₀ ^ (d₁ + d₂ + d₃))⁻¹ * y * z') := by group
        _ = (g₀ ^ d₂ * g₀ ^ (d₃ + d₁)) * ((g₀ ^ (d₃ + d₁))⁻¹ * z) := by
              rw [hinv_eq, hgpow]
        _ = g₀ ^ d₂ * z := by group
    rw [← hyz]
    exact Finset.mem_mul.mpr ⟨y, hy, z', hz', rfl⟩
  -- Size bound on X₂ * X₃ via inclusion into W
  have hX23_le : (X₂ * X₃).card ≤ W.card := by
    let f : G → G := fun u => g₀ ^ (d₁ + d₂ + d₃) * u⁻¹
    have hfinj : Function.Injective f := by
      intro a b hab
      exact inv_injective (mul_left_cancel hab)
    have himg_sub : (X₂ * X₃).image f ⊆ W := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rcases Finset.mem_mul.mp hu with ⟨y, hy, z, hz, rfl⟩
      apply hPQ_sub
      refine Finset.mem_mul.mpr ⟨g₀ ^ (d₁ + d₂ + d₃) * z⁻¹ * (g₀ ^ (d₁ + d₂))⁻¹,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz),
        g₀ ^ (d₁ + d₂) * y⁻¹, Finset.mem_image_of_mem _ hy, ?_⟩
      dsimp [f]
      group
    rw [← Finset.card_image_of_injective (X₂ * X₃) hfinj]
    exact Finset.card_le_card himg_sub
  -- Step C: Apply Kemperman to (X₂ ∪ {g₀^d₂}) * (X₃ ∪ {g₀^d₃})
  let Y₂ : Finset G := insert (g₀ ^ d₂) X₂
  let Y₃ : Finset G := insert (g₀ ^ d₃) X₃
  have hY₂card : Y₂.card = X₂.card + 1 := Finset.card_insert_of_notMem h₂
  have hY₃card : Y₃.card = X₃.card + 1 := Finset.card_insert_of_notMem h₃
  have hY₂₃_sub : Y₂ * Y₃ ⊆ insert (g₀ ^ (d₂ + d₃)) (X₂ * X₃) := by
    intro w hw
    rcases Finset.mem_mul.mp hw with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_insert.mp ha with rfl | haX <;>
      rcases Finset.mem_insert.mp hb with rfl | hbX
    · rw [← pow_add]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hstepB b hbX)
    · exact Finset.mem_insert_of_mem (hstepA a haX)
    · exact Finset.mem_insert_of_mem (Finset.mem_mul.mpr ⟨a, haX, b, hbX, rfl⟩)
  have huniq_23 : ∀ a ∈ Y₂, ∀ b ∈ Y₃,
      a * b = g₀ ^ d₂ * g₀ ^ d₃ → a = g₀ ^ d₂ ∧ b = g₀ ^ d₃ := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haX <;>
      rcases Finset.mem_insert.mp hb with rfl | hbX
    · exact ⟨rfl, rfl⟩
    · have hb' : b = g₀ ^ d₃ := mul_left_cancel hab
      exact absurd (hb' ▸ hbX) h₃
    · have ha' : a = g₀ ^ d₂ := mul_right_cancel hab
      exact absurd (ha' ▸ haX) h₂
    · exfalso
      apply h23
      rw [← pow_add] at hab
      exact hab ▸ Finset.mem_mul.mpr ⟨a, haX, b, hbX, rfl⟩
  have hkemp_final := kemperman_nonabelian Y₂ Y₃
    (Finset.mem_insert_self (g₀ ^ d₂) X₂) (Finset.mem_insert_self (g₀ ^ d₃) X₃) huniq_23
  have hY₂₃_le : (Y₂ * Y₃).card ≤ (X₂ * X₃).card + 1 :=
    (Finset.card_le_card hY₂₃_sub).trans (Finset.card_insert_le _ _)
  omega

/-- **`h = 4` Structural Merge Consequence**:
Given `A₁, A₂, A₃, A₄ ⊆ G \ {g₀}` with `|A₁| + |A₂| + |A₃| + |A₄| ≥ |G|`, if all pairwise
`g₀²`-products and triple/quadruple `g₀`-power products along `(A₁, A₂ * A₃, A₄)` are avoided,
then `|A₂ * A₃| ≤ |A₂| + |A₃| - 1`. -/
theorem four_set_pair_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) {A₁ A₂ A₃ A₄ : Finset G}
    (h₁ : g₀ ∉ A₁) (h₂₃ : g₀ ^ 2 ∉ A₂ * A₃) (h₄ : g₀ ∉ A₄)
    (h123 : g₀ ^ 3 ∉ A₁ * (A₂ * A₃)) (h234 : g₀ ^ 3 ∉ (A₂ * A₃) * A₄)
    (h41 : g₀ ^ 2 ∉ A₄ * A₁)
    (h1234 : g₀ ^ 4 ∉ A₁ * (A₂ * A₃) * A₄) (h2341 : g₀ ^ 4 ∉ (A₂ * A₃) * A₄ * A₁)
    (hcard : Fintype.card G ≤ A₁.card + A₂.card + A₃.card + A₄.card) :
    (A₂ * A₃).card ≤ A₂.card + A₃.card - 1 := by
  by_contra hgt
  have hge : A₂.card + A₃.card ≤ (A₂ * A₃).card := by omega
  have htot : Fintype.card G ≤ A₁.card + (A₂ * A₃).card + A₄.card := by omega
  have h1 : g₀ ^ 1 ∉ A₁ := by simpa using h₁
  have h4 : g₀ ^ 1 ∉ A₄ := by simpa using h₄
  rcases three_set_power_theorem g₀ h1 h₂₃ h4 htot with
    h | h | h | h | h
  · exact h123 h
  · exact h234 h
  · exact h41 h
  · exact h1234 h
  · exact h2341 h

end SetPowerTheorems

/-! ## Section 3: Unshifted Multiset Extraction for `max count ≤ 2` and `≤ 3` -/

section MultisetExtraction

private def layerFinset {G : Type*} [DecidableEq G] (T : Multiset G) (i : ℕ) : Finset G :=
  T.toFinset.filter (fun x => i ≤ T.count x)

private theorem sum_count_toFinset {G : Type*} [DecidableEq G] (T : Multiset G) :
    ∑ x ∈ T.toFinset, T.count x = T.card := by
  induction T using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp [ha]
      rw [hto, Multiset.card_cons]
      have hsum : ∑ x ∈ s.toFinset, (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset, (s.count x + if a = x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Multiset.count_cons]
        by_cases hx : x = a
        · subst hx
          simp
        · simp [hx, Ne.symm hx]
      rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
      simp [ha]
    · have ha_to : a ∉ s.toFinset := by simpa using ha
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp [Finset.mem_insert, Multiset.mem_toFinset]
      rw [hto, Finset.sum_insert ha_to, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, Multiset.card_cons]
      have hsum : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        simp [Multiset.count_cons_of_ne hne]
      rw [hsum, ih]
      omega

private theorem card_layerFinset_two {G : Type*} [DecidableEq G] {T : Multiset G}
    (hmax : ∀ x : G, T.count x ≤ 2) :
    (layerFinset T 1).card + (layerFinset T 2).card = T.card := by
  dsimp [layerFinset]
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← sum_count_toFinset T]
  apply Finset.sum_congr rfl
  intro x hx
  have hpos : 0 < T.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hle : T.count x ≤ 2 := hmax x
  split_ifs <;> omega

private theorem card_layerFinset_three {G : Type*} [DecidableEq G] {T : Multiset G}
    (hmax : ∀ x : G, T.count x ≤ 3) :
    (layerFinset T 1).card + (layerFinset T 2).card + (layerFinset T 3).card = T.card := by
  dsimp [layerFinset]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sum_count_toFinset T]
  apply Finset.sum_congr rfl
  intro x hx
  have hpos : 0 < T.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hle : T.count x ≤ 3 := hmax x
  split_ifs <;> omega

private theorem mem_not_layerFinset {G : Type*} [DecidableEq G] {T : Multiset G} {g₀ : G}
    (hg₀ : g₀ ∉ T) (i : ℕ) (_hi : 1 ≤ i) : g₀ ∉ layerFinset T i := by
  intro hmem
  have hmemT : g₀ ∈ T.toFinset := (Finset.mem_filter.mp hmem).1
  exact hg₀ (Multiset.mem_toFinset.mp hmemT)

private theorem pair_le_of_mem_layers {G : Type*} [DecidableEq G] {T : Multiset G}
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    {a b : G} (ha : a ∈ layerFinset T i) (hb : b ∈ layerFinset T j) :
    (([a, b] : List G) : Multiset G) ≤ T := by
  have hac : i ≤ T.count a := (Finset.mem_filter.mp ha).2
  have hbc : j ≤ T.count b := (Finset.mem_filter.mp hb).2
  rw [Multiset.le_iff_count]
  intro x
  change (a ::ₘ ({b} : Multiset G)).count x ≤ T.count x
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · subst hxa
    subst hxb
    simp only [Multiset.count_cons_self, Multiset.count_singleton, ↓reduceIte]
    omega
  · subst hxa
    simp only [Multiset.count_cons_self, Multiset.count_singleton, hxb, ↓reduceIte]
    omega
  · subst hxb
    simp only [Multiset.count_cons_of_ne hxa, Multiset.count_singleton, ↓reduceIte]
    omega
  · simp [Multiset.count_cons_of_ne hxa, hxb]

private theorem triple_le_of_mem_layers {G : Type*} [DecidableEq G] {T : Multiset G}
    {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b c : G} (ha : a ∈ layerFinset T i) (hb : b ∈ layerFinset T j) (hc : c ∈ layerFinset T k) :
    (([a, b, c] : List G) : Multiset G) ≤ T := by
  have hac : i ≤ T.count a := (Finset.mem_filter.mp ha).2
  have hbc : j ≤ T.count b := (Finset.mem_filter.mp hb).2
  have hcc : k ≤ T.count c := (Finset.mem_filter.mp hc).2
  rw [Multiset.le_iff_count]
  intro x
  change (a ::ₘ b ::ₘ ({c} : Multiset G)).count x ≤ T.count x
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c
  · subst hxa
    subst hxb
    subst hxc
    simp only [Multiset.count_cons_self, Multiset.count_singleton, ↓reduceIte]
    omega
  · subst hxa
    subst hxb
    simp only [Multiset.count_cons_self, Multiset.count_singleton, hxc, ↓reduceIte]
    omega
  · subst hxa
    subst hxc
    simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hxb,
      Multiset.count_singleton, ↓reduceIte]
    omega
  · subst hxa
    simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hxb,
      Multiset.count_singleton, hxc, ↓reduceIte]
    omega
  · subst hxb
    subst hxc
    simp only [Multiset.count_cons_of_ne hxa, Multiset.count_cons_self,
      Multiset.count_singleton, ↓reduceIte]
    omega
  · subst hxb
    simp only [Multiset.count_cons_of_ne hxa, Multiset.count_cons_self,
      Multiset.count_singleton, hxc, ↓reduceIte]
    omega
  · subst hxc
    simp only [Multiset.count_cons_of_ne hxa, Multiset.count_cons_of_ne hxb,
      Multiset.count_singleton, ↓reduceIte]
    omega
  · simp [Multiset.count_cons_of_ne hxa, Multiset.count_cons_of_ne hxb, hxc]

open scoped Pointwise in
/-- **(`(★)` for `h ≤ 2`)**:
For ANY finite group `G`, any `g₀ ∈ G`, and any multiset `T` over `G \ {g₀}` with
`max count ≤ 2` and `|T| ≥ |G|`, `T` contains a `2`-element submultiset whose product in some
order equals `g₀ ^ 2`. -/
theorem exists_powerBlock_of_max_count_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) {T : Multiset G} (hg₀ : g₀ ∉ T) (hmax : ∀ x : G, T.count x ≤ 2)
    (hcard : Fintype.card G ≤ T.card) :
    ∃ V ≤ T, V.card = 2 ∧ IsPowerBlock g₀ V := by
  let X₁ := layerFinset T 1
  let X₂ := layerFinset T 2
  have h1 : g₀ ^ 1 ∉ X₁ := by simpa using mem_not_layerFinset hg₀ 1 le_rfl
  have h2 : g₀ ^ 1 ∉ X₂ := by simpa using mem_not_layerFinset hg₀ 2 (by omega)
  have hsum : Fintype.card G ≤ X₁.card + X₂.card := by
    rw [card_layerFinset_two hmax]
    exact hcard
  have hprod := two_set_power_theorem g₀ h1 h2 hsum
  rcases Finset.mem_mul.mp hprod with ⟨a, ha, b, hb, hab⟩
  refine ⟨(([a, b] : List G) : Multiset G),
    pair_le_of_mem_layers le_rfl (by omega) (by decide) ha hb, by simp, ?_⟩
  refine ⟨[a, b], rfl, ?_⟩
  simpa [pow_two] using hab

open scoped Pointwise in
/-- **Corollary 1 (`(★)` for `h ≤ 3`)**:
For ANY finite group `G`, any `g₀ ∈ G`, and any multiset `T` over `G \ {g₀}` with
`max count ≤ 3` and `|T| ≥ |G|`, `T` contains a nonempty submultiset `V` of size `k ∈ {2, 3}`
that can be ordered to multiply to `g₀ ^ k`. -/
theorem exists_powerBlock_of_max_count_le_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) {T : Multiset G} (hg₀ : g₀ ∉ T) (hmax : ∀ x : G, T.count x ≤ 3)
    (hcard : Fintype.card G ≤ T.card) :
    ∃ V ≤ T, V ≠ 0 ∧ V.card ≤ 3 ∧ IsPowerBlock g₀ V := by
  let X₁ := layerFinset T 1
  let X₂ := layerFinset T 2
  let X₃ := layerFinset T 3
  have h1 : g₀ ^ 1 ∉ X₁ := by simpa using mem_not_layerFinset hg₀ 1 le_rfl
  have h2 : g₀ ^ 1 ∉ X₂ := by simpa using mem_not_layerFinset hg₀ 2 (by omega)
  have h3 : g₀ ^ 1 ∉ X₃ := by simpa using mem_not_layerFinset hg₀ 3 (by omega)
  have hsum : Fintype.card G ≤ X₁.card + X₂.card + X₃.card := by
    rw [card_layerFinset_three hmax]
    exact hcard
  rcases three_set_power_theorem g₀ h1 h2 h3 hsum with
    h12 | h23 | h31 | h123 | h231
  · rcases Finset.mem_mul.mp h12 with ⟨a, ha, b, hb, hab⟩
    refine ⟨(([a, b] : List G) : Multiset G),
      pair_le_of_mem_layers (by omega) (by omega) (by decide) ha hb, by simp, by simp,
      ⟨[a, b], rfl, by simpa using hab⟩⟩
  · rcases Finset.mem_mul.mp h23 with ⟨b, hb, c, hc, hbc⟩
    refine ⟨(([b, c] : List G) : Multiset G),
      pair_le_of_mem_layers (by omega) (by omega) (by decide) hb hc, by simp, by simp,
      ⟨[b, c], rfl, by simpa using hbc⟩⟩
  · rcases Finset.mem_mul.mp h31 with ⟨c, hc, a, ha, hca⟩
    refine ⟨(([c, a] : List G) : Multiset G),
      pair_le_of_mem_layers (by omega) (by omega) (by decide) hc ha, by simp, by simp,
      ⟨[c, a], rfl, by simpa using hca⟩⟩
  · rcases Finset.mem_mul.mp h123 with ⟨ab, hab, c, hc, habc⟩
    rcases Finset.mem_mul.mp hab with ⟨a, ha, b, hb, rfl⟩
    refine ⟨(([a, b, c] : List G) : Multiset G),
      triple_le_of_mem_layers (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) ha hb hc,
      by simp, by simp, ⟨[a, b, c], rfl, by simpa [mul_assoc] using habc⟩⟩
  · rcases Finset.mem_mul.mp h231 with ⟨bc, hbc, a, ha, hbca⟩
    rcases Finset.mem_mul.mp hbc with ⟨b, hb, c, hc, rfl⟩
    refine ⟨(([b, c, a] : List G) : Multiset G),
      triple_le_of_mem_layers (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) hb hc ha,
      by simp, by simp, ⟨[b, c, a], rfl, by simpa [mul_assoc] using hbca⟩⟩

/-- Every multiset `T` over `G \ {g₀}` with maximum multiplicity at most `3` decomposes as
`Vs.sum + R = T` where `Vs` consists of nonempty `g₀`-power blocks of size `≤ 3` and
`R.card < |G|`. -/
theorem extract_powerBlocks_le_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) : ∀ (m : ℕ) (T : Multiset G),
      T.card = m → g₀ ∉ T → (∀ x : G, T.count x ≤ 3) →
      ∃ (Vs : List (Multiset G)) (R : Multiset G),
        Vs.sum + R = T ∧
        (∀ V ∈ Vs, V ≠ 0 ∧ V.card ≤ 3 ∧ IsPowerBlock g₀ V) ∧
        R.card < Fintype.card G := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm hg₀ hmax
    by_cases hlt : T.card < Fintype.card G
    · exact ⟨[], T, by simp, fun V hV => by simp at hV, hlt⟩
    · have hge : Fintype.card G ≤ T.card := not_lt.mp hlt
      obtain ⟨V, hVle, hVne, hVcard, hVpow⟩ :=
        exists_powerBlock_of_max_count_le_three g₀ hg₀ hmax hge
      have hVpos : 0 < V.card := Multiset.card_pos.mpr hVne
      have hTV_card : (T - V).card < m := by
        rw [Multiset.card_sub hVle, hm]
        have := Multiset.card_le_card hVle
        omega
      have hg₀_TV : g₀ ∉ T - V := fun hmem =>
        hg₀ (Multiset.mem_of_le (Multiset.sub_le_self T V) hmem)
      have hmax_TV : ∀ x : G, (T - V).count x ≤ 3 := fun x =>
        (Multiset.le_iff_count.mp (Multiset.sub_le_self T V) x).trans (hmax x)
      obtain ⟨Vs, R, hsum, hVs, hRlt⟩ :=
        ih (T - V).card hTV_card (T - V) rfl hg₀_TV hmax_TV
      refine ⟨V :: Vs, R, ?_, ?_, hRlt⟩
      · rw [List.sum_cons, add_assoc, hsum, add_comm V (T - V), Multiset.sub_add_cancel hVle]
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWmem
        · exact ⟨hVne, hVcard, hVpow⟩
        · exact hVs W hWmem

end MultisetExtraction

/-! ## Section 4: Power-Block Saturation and Interleaved Completion -/

section InterleavedPhaseTwo

private theorem interleaved_center_pow_prod {G : Type*} [Group G]
    {g₀ : G} {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G) :
    ∀ L : List G,
      (L.flatMap (fun w => (g₀ * w) :: List.replicate (k₀ - 1) g₀)).prod =
        g₀ ^ (L.length * k₀) * ((g₀ ^ (k₀ - 1))⁻¹ * L.prod * g₀ ^ (k₀ - 1))
  | [] => by simp
  | w :: rest => by
    have ih := interleaved_center_pow_prod hk₀_pos hk₀_center rest
    rw [List.flatMap_cons, List.prod_append, List.prod_cons, List.prod_replicate,
      List.length_cons, ih]
    have hk0_eq : g₀ * g₀ ^ (k₀ - 1) = g₀ ^ k₀ := by
      calc
        g₀ * g₀ ^ (k₀ - 1) = g₀ ^ 1 * g₀ ^ (k₀ - 1) := by rw [pow_one]
        _ = g₀ ^ (1 + (k₀ - 1)) := (pow_add g₀ 1 (k₀ - 1)).symm
        _ = g₀ ^ k₀ := by congr 1; omega
    have hpow : g₀ * w * g₀ ^ (k₀ - 1) =
        g₀ ^ k₀ * ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) := by
      calc
        g₀ * w * g₀ ^ (k₀ - 1)
            = (g₀ * g₀ ^ (k₀ - 1)) * ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) := by group
        _ = g₀ ^ k₀ * ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) := by rw [hk0_eq]
    have hcomm : ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) * g₀ ^ (rest.length * k₀) =
        g₀ ^ (rest.length * k₀) * ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) := by
      have hc : g₀ ^ (rest.length * k₀) ∈ Subgroup.center G := by
        rw [mul_comm, pow_mul]
        exact Subgroup.pow_mem _ hk₀_center rest.length
      exact Subgroup.mem_center_iff.mp hc ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1))
    have hpow_tot : g₀ ^ k₀ * g₀ ^ (rest.length * k₀) = g₀ ^ ((rest.length + 1) * k₀) := by
      rw [← pow_add, Nat.add_mul, one_mul, add_comm k₀]
    rw [hpow, mul_assoc (g₀ ^ k₀),
      ← mul_assoc ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) (g₀ ^ (rest.length * k₀)),
      hcomm]
    calc
      g₀ ^ k₀ * (g₀ ^ (rest.length * k₀) * ((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) *
          ((g₀ ^ (k₀ - 1))⁻¹ * rest.prod * g₀ ^ (k₀ - 1)))
          = (g₀ ^ k₀ * g₀ ^ (rest.length * k₀)) *
              (((g₀ ^ (k₀ - 1))⁻¹ * w * g₀ ^ (k₀ - 1)) *
                ((g₀ ^ (k₀ - 1))⁻¹ * rest.prod * g₀ ^ (k₀ - 1))) := by group
      _ = g₀ ^ ((rest.length + 1) * k₀) *
            ((g₀ ^ (k₀ - 1))⁻¹ * (w * rest.prod) * g₀ ^ (k₀ - 1)) := by
            rw [hpow_tot]
            group

private theorem interleaved_center_pow_coe {G : Type*} [Mul G] (g₀ : G) (k₀ : ℕ) (L : List G) :
    ((L.flatMap (fun w => (g₀ * w) :: List.replicate (k₀ - 1) g₀) : List G) : Multiset G) =
      (L : Multiset G).map (g₀ * ·) + Multiset.replicate (L.length * (k₀ - 1)) g₀ := by
  induction L with
  | nil => simp
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      Multiset.coe_replicate, Multiset.map_cons]
    rw [ih, Nat.add_mul, one_mul, add_comm (rest.length * (k₀ - 1)), Multiset.replicate_add]
    simp only [← Multiset.singleton_add]
    ac_rfl

private theorem interleaved_center_pow_length {G : Type*} [Mul G] (g₀ : G) {k₀ : ℕ}
    (hk₀_pos : 0 < k₀) (L : List G) :
    (L.flatMap (fun w => (g₀ * w) :: List.replicate (k₀ - 1) g₀)).length = L.length * k₀ := by
  induction L with
  | nil => simp
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, ih, Nat.succ_mul]
    omega

private theorem hasLenProductOneSubseq_of_suffix_and_interleaved
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R U₀ : Multiset G} {g₀ : G} {h k₀ : ℕ}
    (hsplit : Multiset.replicate h g₀ + U₀ + R = S)
    (hk₀_pos : 0 < k₀) (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    {Q : Multiset G} (hQle : Q ≤ U₀) (hQpow : IsPowerBlock g₀ Q)
    {W' : Multiset G} (hW'le : W' ≤ R.map (g₀⁻¹ * ·)) (hW'prod : IsProductOne W')
    (hlo : Fintype.card G - h ≤ Q.card + W'.card)
    (hhi : Q.card + W'.card * k₀ ≤ Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  rcases hQpow with ⟨LQ, hLQcoe, hLQprod⟩
  rcases hW'prod with ⟨LW, hLWcoe, hLWprod⟩
  have hLQlen : LQ.length = Q.card := by simpa using congrArg Multiset.card hLQcoe
  have hLWlen : LW.length = W'.card := by simpa using congrArg Multiset.card hLWcoe
  let p := n - Q.card - W'.card * k₀
  let M : List G := LW.flatMap (fun w => (g₀ * w) :: List.replicate (k₀ - 1) g₀)
  let L_final : List G := LQ ++ M ++ List.replicate p g₀
  have hMcoe : (M : Multiset G) =
      W'.map (g₀ * ·) + Multiset.replicate (W'.card * (k₀ - 1)) g₀ := by
    dsimp [M]
    rw [interleaved_center_pow_coe, hLWcoe, hLWlen]
  have hMlen : M.length = W'.card * k₀ := by
    dsimp [M]
    rw [interleaved_center_pow_length g₀ hk₀_pos, hLWlen]
  have hLfinal_coe : (L_final : Multiset G) =
      (Q + W'.map (g₀ * ·)) + Multiset.replicate (W'.card * (k₀ - 1) + p) g₀ := by
    dsimp [L_final]
    rw [← Multiset.coe_add, ← Multiset.coe_add, hLQcoe, hMcoe, Multiset.coe_replicate,
      Multiset.replicate_add]
    ac_rfl
  have hk_split : W'.card * k₀ = W'.card + W'.card * (k₀ - 1) := by
    calc
      W'.card * k₀ = W'.card * (1 + (k₀ - 1)) := by congr 1; omega
      _ = W'.card * 1 + W'.card * (k₀ - 1) := Nat.mul_add _ _ _
      _ = W'.card + W'.card * (k₀ - 1) := by rw [mul_one]
  have hg₀_count : W'.card * (k₀ - 1) + p ≤ h := by
    dsimp [p]
    change n - h ≤ Q.card + W'.card at hlo
    change Q.card + W'.card * k₀ ≤ n at hhi
    omega
  have hLfinal_le : (L_final : Multiset G) ≤ S := by
    rw [hLfinal_coe, ← hsplit]
    have hW'R : W'.map (g₀ * ·) ≤ R := by
      have h1 := Multiset.map_le_map (f := (g₀ * ·)) hW'le
      have h2 : (R.map (g₀⁻¹ * ·)).map (g₀ * ·) = R := by
        rw [Multiset.map_map]
        simp
      rwa [h2] at h1
    have hrep_le : Multiset.replicate (W'.card * (k₀ - 1) + p) g₀ ≤ Multiset.replicate h g₀ := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = g₀
      · subst hx
        simpa using hg₀_count
      · simp [Multiset.count_replicate, Ne.symm hx]
    have hrearr : Multiset.replicate h g₀ + U₀ + R = (U₀ + R) + Multiset.replicate h g₀ := by
      ac_rfl
    rw [hrearr]
    exact add_le_add (add_le_add hQle hW'R) hrep_le
  have hLfinal_len : L_final.length = n := by
    dsimp [L_final, p]
    rw [List.length_append, List.length_append, List.length_replicate, hLQlen, hMlen]
    change Q.card + W'.card * k₀ ≤ n at hhi
    omega
  have hLfinal_prod : L_final.prod = 1 := by
    dsimp [L_final]
    rw [List.prod_append, List.prod_append, hLQprod]
    have hMprod : M.prod = g₀ ^ (W'.card * k₀) := by
      dsimp [M]
      rw [interleaved_center_pow_prod hk₀_pos hk₀_center, hLWlen, hLWprod,
        mul_one, inv_mul_cancel, mul_one]
    rw [hMprod, List.prod_replicate, ← pow_add, ← pow_add]
    have hexp : LQ.length + W'.card * k₀ + p = n := by
      dsimp [p]
      rw [hLQlen]
      change Q.card + W'.card * k₀ ≤ n at hhi
      omega
    rw [hexp]
    exact pow_card_eq_one
  exact ⟨(L_final : Multiset G), hLfinal_le, by simpa using hLfinal_len,
    ⟨L_final, rfl, hLfinal_prod⟩⟩

/-- If `S = Multiset.replicate h g₀ + Vs.sum + R` where each `V ∈ Vs` is a `g₀`-power block
of size `≤ m ≤ h + 1` (`0 < m`) and `|G| - h ≤ |Vs.sum|`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem hasLenProductOneSubseq_of_powerBlock_saturation {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs : List (Multiset G)} {g₀ : G} {h m : ℕ}
    (hsplit : Multiset.replicate h g₀ + Vs.sum + R = S)
    (hm_pos : 0 < m) (hm_le : m ≤ h + 1)
    (hVs_card : ∀ V ∈ Vs, V.card ≤ m)
    (hVs_pow : ∀ V ∈ Vs, IsPowerBlock g₀ V)
    (hUge : Fintype.card G - h ≤ Vs.sum.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  by_cases hn_le_h : n ≤ h
  · refine ⟨Multiset.replicate n g₀, ?_, Multiset.card_replicate n g₀, ?_⟩
    · rw [← hsplit]
      have hrep : Multiset.replicate n g₀ ≤ Multiset.replicate h g₀ := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = g₀
        · subst hx
          simp only [Multiset.count_replicate, ↓reduceIte]
          exact hn_le_h
        · simp [Multiset.count_replicate, Ne.symm hx]
      exact hrep.trans ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _))
    · exact ⟨List.replicate n g₀, Multiset.coe_replicate n g₀, by simp [n, pow_card_eq_one]⟩
  · obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
      exists_prefix_multiset_card_in_interval Vs m (n - h) hm_pos hVs_card hUge
    rcases hPpref with ⟨Q, hPQ⟩
    have hP_le_U : P.sum ≤ Vs.sum := by
      rw [← hPQ, List.sum_append]
      exact Multiset.le_add_right _ _
    have hP_pow : IsPowerBlock g₀ P.sum := by
      apply isPowerBlock_list_sum
      intro V hV
      apply hVs_pow
      rw [← hPQ]
      exact List.mem_append_left Q hV
    have hP_le_n : P.sum.card ≤ n := by
      dsimp [n] at hPhi hn_le_h ⊢
      omega
    refine ⟨P.sum + Multiset.replicate (n - P.sum.card) g₀, ?_, ?_,
      isProductOne_of_isPowerBlock_pad hP_pow hP_le_n⟩
    · rw [← hsplit]
      have hrep : Multiset.replicate (n - P.sum.card) g₀ ≤ Multiset.replicate h g₀ := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = g₀
        · subst hx
          simp only [Multiset.count_replicate, ↓reduceIte]
          omega
        · simp [Multiset.count_replicate, Ne.symm hx]
      have hrearr : Multiset.replicate h g₀ + Vs.sum + R =
          (Vs.sum + Multiset.replicate h g₀) + R := by ac_rfl
      rw [hrearr]
      exact (add_le_add hP_le_U hrep).trans (Multiset.le_add_right _ _)
    · simp [n, hP_le_n]

/-- With `g₀ ^ k₀ ∈ Z(G)` (`0 < k₀`), if `R.map (g₀⁻¹ * ·)` contains a product-one submultiset
`W'` with `|G| - h ≤ |Vs.sum| + |W'|` and `|Vs.sum| + |W'| * k₀ ≤ |G|`, then interleaving `k₀ - 1`
copies of `g₀` after each element of `g₀ * W'` completes `Vs.sum` to a length-`|G|` product-one
submultiset of `S`. -/
theorem hasLenProductOneSubseq_of_powerBlock_interleaved {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs : List (Multiset G)} {g₀ : G} {h k₀ : ℕ}
    (hsplit : Multiset.replicate h g₀ + Vs.sum + R = S)
    (hk₀_pos : 0 < k₀) (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    (hVs_pow : ∀ V ∈ Vs, IsPowerBlock g₀ V)
    {W' : Multiset G} (hW'le : W' ≤ R.map (g₀⁻¹ * ·)) (hW'prod : IsProductOne W')
    (hW'lo : Fintype.card G - h ≤ Vs.sum.card + W'.card)
    (hW'hi : Vs.sum.card + W'.card * k₀ ≤ Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  hasLenProductOneSubseq_of_suffix_and_interleaved hsplit hk₀_pos hk₀_center
    le_rfl (isPowerBlock_list_sum hVs_pow) hW'le hW'prod hW'lo hW'hi

/-- When `S.card = s(G) + |G| - 1` and `g₀ ^ k₀ ∈ Z(G)` (`0 < k₀`), `S` contains a length-`|G|`
product-one submultiset whenever `|Vs.sum| < |G| - h` and
`k₀ * (|G| - h + d(G)) ≤ |G| + (k₀ - 1) * |Vs.sum|`. -/
theorem hasLenProductOneSubseq_of_powerBlock_interleaved_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs : List (Multiset G)} {g₀ : G} {h k₀ : ℕ}
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hsplit : Multiset.replicate h g₀ + Vs.sum + R = S)
    (hk₀_pos : 0 < k₀) (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    (hVs_pow : ∀ V ∈ Vs, IsPowerBlock g₀ V)
    (hUlt : Vs.sum.card < Fintype.card G - h)
    (hthresh : k₀ * (Fintype.card G - h + smallDavenport G) ≤
      Fintype.card G + (k₀ - 1) * Vs.sum.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  have hS_add : h + Vs.sum.card + R.card = S.card := by
    have hc := congrArg Multiset.card hsplit
    simpa [Multiset.card_add, Multiset.card_replicate] using hc
  have hRcard : ((n - h) - Vs.sum.card) + smallDavenport G ≤ (R.map (g₀⁻¹ * ·)).card := by
    rw [Multiset.card_map]
    rw [hcard, sConst_eq_smallDavenport_add_one] at hS_add
    have hn_pos : 0 < n := Fintype.card_pos
    dsimp [n] at hUlt ⊢
    omega
  obtain ⟨W', hW'le, hW'prod, hW'lo, hW'hi⟩ :=
    extract_productOne_in_window ((n - h) - Vs.sum.card) (R.map (g₀⁻¹ * ·)) hRcard
  have hW_add : W'.card + Vs.sum.card ≤ n - h + smallDavenport G := by
    dsimp [n] at hUlt hW'hi ⊢
    omega
  have hmul_le : k₀ * (W'.card + Vs.sum.card) ≤ k₀ * (n - h + smallDavenport G) :=
    Nat.mul_le_mul_left k₀ hW_add
  have hk_eq : k₀ * Vs.sum.card = Vs.sum.card + (k₀ - 1) * Vs.sum.card := by
    calc
      k₀ * Vs.sum.card = (1 + (k₀ - 1)) * Vs.sum.card := by congr 1; omega
      _ = 1 * Vs.sum.card + (k₀ - 1) * Vs.sum.card := Nat.add_mul _ _ _
      _ = Vs.sum.card + (k₀ - 1) * Vs.sum.card := by rw [one_mul]
  rw [Nat.mul_add, hk_eq] at hmul_le
  have hW'hi_fin : Vs.sum.card + W'.card * k₀ ≤ n := by
    rw [mul_comm W'.card k₀]
    dsimp [n] at hmul_le hthresh ⊢
    omega
  have hW'lo_fin : n - h ≤ Vs.sum.card + W'.card := by omega
  exact hasLenProductOneSubseq_of_powerBlock_interleaved hsplit hk₀_pos hk₀_center hVs_pow
    hW'le hW'prod hW'lo_fin hW'hi_fin

/-- With `g₀ ^ k₀ ∈ Z(G)` (`0 < k₀`), if each block in `Vs` has size `≤ m` (`0 < m`) and
`R.map (g₀⁻¹ * ·)` contains a product-one submultiset `W'` with `|G| < |Vs.sum| + |W'| * k₀`,
`|W'| * k₀ ≤ |G|`, and `|W'| * (k₀ - 1) + m - 1 ≤ h`, then dropping a prefix `P <+: Vs` yields
a length-`|G|` product-one submultiset of `S`. -/
theorem hasLenProductOneSubseq_of_powerBlock_interleaved_prefix_drop {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs : List (Multiset G)} {g₀ : G} {h m k₀ : ℕ}
    (hsplit : Multiset.replicate h g₀ + Vs.sum + R = S)
    (hm_pos : 0 < m) (hVs_card : ∀ V ∈ Vs, V.card ≤ m)
    (hVs_pow : ∀ V ∈ Vs, IsPowerBlock g₀ V)
    (hk₀_pos : 0 < k₀) (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    {W' : Multiset G} (hW'le : W' ≤ R.map (g₀⁻¹ * ·)) (hW'prod : IsProductOne W')
    (hovershoot : Fintype.card G < Vs.sum.card + W'.card * k₀)
    (hW'k₀_le : W'.card * k₀ ≤ Fintype.card G)
    (hslack : W'.card * (k₀ - 1) + m - 1 ≤ h) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  let L := Vs.sum.card + W'.card * k₀ - n
  have hLU : L ≤ Vs.sum.card := by
    dsimp [L, n] at hW'k₀_le hovershoot ⊢
    omega
  obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
    exists_prefix_multiset_card_in_interval Vs m L hm_pos hVs_card hLU
  rcases hPpref with ⟨Q, hPQ⟩
  have hUsplit : P.sum + Q.sum = Vs.sum := by
    rw [← hPQ, List.sum_append]
  have hUcard : P.sum.card + Q.sum.card = Vs.sum.card := by
    have hc := congrArg Multiset.card hUsplit
    simpa using hc
  have hQle : Q.sum ≤ Vs.sum := by
    rw [← hUsplit]
    exact Multiset.le_add_left _ _
  have hQpow : IsPowerBlock g₀ Q.sum := by
    apply isPowerBlock_list_sum
    intro V hV
    apply hVs_pow
    rw [← hPQ]
    exact List.mem_append_right P hV
  have hk_split : W'.card * k₀ = W'.card + W'.card * (k₀ - 1) := by
    calc
      W'.card * k₀ = W'.card * (1 + (k₀ - 1)) := by congr 1; omega
      _ = W'.card * 1 + W'.card * (k₀ - 1) := Nat.mul_add _ _ _
      _ = W'.card + W'.card * (k₀ - 1) := by rw [mul_one]
  have hQlo : n - h ≤ Q.sum.card + W'.card := by
    dsimp [L, n] at hPhi hovershoot hslack ⊢
    omega
  have hQhi : Q.sum.card + W'.card * k₀ ≤ n := by
    dsimp [L, n] at hPlo hovershoot ⊢
    omega
  exact hasLenProductOneSubseq_of_suffix_and_interleaved hsplit hk₀_pos hk₀_center
    hQle hQpow hW'le hW'prod hQlo hQhi

end InterleavedPhaseTwo

end GaoNonabelian
