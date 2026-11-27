import GaoNonabelian.BlockInterleaving

/-!
# Pair-Free Shifted Complements and Large-Center Multiplicity-2 Cases

Covers pair-free shifted complements at `h ≤ 3` (including exponent-`3` groups with
`|G| ≤ 3 * d(G) + 1` and `|G| % 3 ≠ 2`) and `h ≤ 2` completions for large centers
(`|G| < 2 * |Z(G)| + d(G)` and the even-order equality boundary).
-/

namespace GaoNonabelian

/-! ## Section 1: Pair-Free Shifted Complements (`max count ≤ 3`) -/

section CaseOne

/-- **Maximal Triple Extraction for Pair-Free `h ≤ 3` Multisets**:
If `(1 : G) ∉ T`, `∀ x, T.count x ≤ 3`, and `T` contains no product-one pair, then pulling out
product-one triples greedily leaves a remainder `R` containing NO nonempty product-one block of
size `≤ 3`, forcing `|R| < |G|`. -/
theorem extract_maximal_triples_of_pair_free {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ∀ (m : ℕ) (T : Multiset G),
      T.card = m → (1 : G) ∉ T → (∀ x : G, T.count x ≤ 3) →
      (∀ V₀ ≤ T, V₀.card = 2 → ¬ IsProductOne V₀) →
      ∃ (Vs : List (Multiset G)) (R : Multiset G),
        Vs.sum + R = T ∧
        (∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V) ∧
        (∀ C ≤ R, C ≠ 0 → C.card ≤ 3 → ¬ IsProductOne C) ∧
        R.card < Fintype.card G := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm h1 hmax hnopair
    by_cases hex : ∃ V ≤ T, V.card = 3 ∧ IsProductOne V
    · rcases hex with ⟨V, hVle, hVcard, hVprod⟩
      have hTV_lt : (T - V).card < m := by
        rw [Multiset.card_sub hVle, hm, hVcard]
        have := Multiset.card_le_card hVle
        omega
      have h1_TV : (1 : G) ∉ T - V := fun hmem =>
        h1 (Multiset.mem_of_le (Multiset.sub_le_self T V) hmem)
      have hmax_TV : ∀ x : G, (T - V).count x ≤ 3 := fun x =>
        (Multiset.le_iff_count.mp (Multiset.sub_le_self T V) x).trans (hmax x)
      have hnopair_TV : ∀ V₀ ≤ T - V, V₀.card = 2 → ¬ IsProductOne V₀ := fun V₀ hle =>
        hnopair V₀ (hle.trans (Multiset.sub_le_self T V))
      obtain ⟨Vs, R, hsum, hVs, hRavoid, hRlt⟩ :=
        ih (T - V).card hTV_lt (T - V) rfl h1_TV hmax_TV hnopair_TV
      refine ⟨V :: Vs, R, ?_, ?_, hRavoid, hRlt⟩
      · rw [List.sum_cons, add_assoc, hsum, add_comm V (T - V), Multiset.sub_add_cancel hVle]
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWmem
        · exact ⟨hVcard, hVprod⟩
        · exact hVs W hWmem
    · have havoid : ∀ C ≤ T, C ≠ 0 → C.card ≤ 3 → ¬ IsProductOne C := by
        intro C hCle hCne hCcard hCprod
        have hCpos : 0 < C.card := Multiset.card_pos.mpr hCne
        by_cases hc1 : C.card = 1
        · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc1
          subst hx
          rcases hCprod with ⟨L, hLcoe, hLprod⟩
          have hL1 : L.length = 1 := by simpa using congrArg Multiset.card hLcoe
          obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hL1
          subst hy
          have hy1 : y = 1 := by simpa using hLprod
          subst hy1
          have h1C : (1 : G) ∈ ({1} : Multiset G) := Multiset.mem_singleton_self 1
          have h1T : (1 : G) ∈ T := Multiset.mem_of_le hCle (by simp [← hLcoe])
          exact h1 h1T
        · by_cases hc2 : C.card = 2
          · exact hnopair C hCle hc2 hCprod
          · have hc3 : C.card = 3 := by omega
            exact hex ⟨C, hCle, hc3, hCprod⟩
      have hRlt : T.card < Fintype.card G := by
        by_contra hge
        have hge' : Fintype.card G ≤ T.card := not_lt.mp hge
        obtain ⟨V, hVle, hVne, hVcard, hVpow⟩ :=
          exists_powerBlock_of_max_count_le_three (1 : G) h1 hmax hge'
        rw [isPowerBlock_one_iff_isProductOne] at hVpow
        exact havoid V hVle hVne hVcard hVpow
      exact ⟨[], T, by simp, fun V hV => by simp at hV, havoid, hRlt⟩

/-- If `({1} : Multiset G) + Vs.sum ≤ S'` where `Vs` consists of product-one triples,
`|G| ≤ 3 * Vs.length + 1`, and `|G| % 3 ≠ 2`, then `S'` contains a length-`|G|` product-one
submultiset. -/
theorem hasLenProductOneSubseq_of_one_and_triples {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S' : Multiset G} {Vs : List (Multiset G)}
    (hsub : ({1} : Multiset G) + Vs.sum ≤ S')
    (hVs : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V)
    (hle : Fintype.card G ≤ 3 * Vs.length + 1)
    (hmod : Fintype.card G % 3 ≠ 2) :
    HasLenProductOneSubseq (Fintype.card G) S' := by
  let q := Fintype.card G / 3
  have hq_le : q ≤ Vs.length := by omega
  let P := Vs.take q
  have hP_len : P.length = q := by simp [P, hq_le]
  have hP_card : P.sum.card = 3 * q := by
    rw [list_sum_card_eq_mul 3 P fun V hV => (hVs V (List.mem_of_mem_take hV)).1, hP_len]
  have hP_le : P.sum ≤ Vs.sum := by
    have h1 : P.sum + (Vs.drop q).sum = Vs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [← h1]
    exact Multiset.le_add_right _ _
  have hP_prod : IsProductOne P.sum :=
    isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
  by_cases hm0 : Fintype.card G % 3 = 0
  · refine ⟨P.sum, (hP_le.trans (Multiset.le_add_left _ _)).trans hsub, ?_, hP_prod⟩
    rw [hP_card]
    omega
  · have hm1 : Fintype.card G % 3 = 1 := by omega
    refine ⟨({1} : Multiset G) + P.sum, (add_le_add le_rfl hP_le).trans hsub, ?_,
      isProductOne_add isProductOne_singleton_one hP_prod⟩
    rw [Multiset.card_add, Multiset.card_singleton, hP_card]
    omega

/-- If `S' = ({1} : Multiset G) + Vs.sum + R` where `Vs` consists of product-one triples, then
any product-one `W ≤ R` with `|G| - (3 * Vs.length + 1) ≤ |W| ≤ |G|` and `(|G| - |W|) % 3 ≠ 2`
completes to a length-`|G|` product-one submultiset of `S'`. -/
theorem hasLenProductOneSubseq_of_one_triples_and_rem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S' R : Multiset G} {Vs : List (Multiset G)}
    (hsplit : ({1} : Multiset G) + Vs.sum + R = S')
    (hVs : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V)
    {W : Multiset G} (hWle : W ≤ R) (hWprod : IsProductOne W)
    (hWlo : Fintype.card G - (3 * Vs.length + 1) ≤ W.card)
    (hWhi : W.card ≤ Fintype.card G)
    (hmod : (Fintype.card G - W.card) % 3 ≠ 2) :
    HasLenProductOneSubseq (Fintype.card G) S' := by
  let k := Fintype.card G - W.card
  let q := k / 3
  have hq_le : q ≤ Vs.length := by
    dsimp [q, k] at hWlo ⊢
    omega
  let P := Vs.take q
  have hP_len : P.length = q := by simp [P, hq_le]
  have hP_card : P.sum.card = 3 * q := by
    rw [list_sum_card_eq_mul 3 P fun V hV => (hVs V (List.mem_of_mem_take hV)).1, hP_len]
  have hP_le : P.sum ≤ Vs.sum := by
    have h1 : P.sum + (Vs.drop q).sum = Vs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [← h1]
    exact Multiset.le_add_right _ _
  have hP_prod : IsProductOne P.sum :=
    isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
  by_cases hm0 : k % 3 = 0
  · refine ⟨P.sum + W, ?_, ?_, isProductOne_add hP_prod hWprod⟩
    · rw [← hsplit]
      exact add_le_add (hP_le.trans (Multiset.le_add_left _ _)) hWle
    · rw [Multiset.card_add, hP_card]
      dsimp [q, k] at hWhi hm0 ⊢
      omega
  · have hm1 : k % 3 = 1 := by omega
    refine ⟨(({1} : Multiset G) + P.sum) + W, ?_, ?_,
      isProductOne_add (isProductOne_add isProductOne_singleton_one hP_prod) hWprod⟩
    · rw [← hsplit]
      exact add_le_add (add_le_add le_rfl hP_le) hWle
    · rw [Multiset.card_add, Multiset.card_add, Multiset.card_singleton, hP_card]
      dsimp [q, k] at hWhi hm1 ⊢
      omega

private theorem exists_one_four_five_three_sum_mid :
    ∀ b c k : ℕ, (c = 4 ∨ c = 5) → 1 ≤ b → 3 ≤ k → k ≤ c + 3 * b - 2 →
      ∃ z ≤ 1, ∃ w ≤ 1, ∃ y ≤ b, z + c * w + 3 * y = k
  | 0, _, _, _, hb, _, _ => by omega
  | 1, c, k, hc, _, hklo, hkhi => by
    rcases hc with rfl | rfl
    · have : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨0, by omega, 0, by omega, 1, by omega, rfl⟩
      · exact ⟨0, by omega, 1, le_rfl, 0, by omega, rfl⟩
      · exact ⟨1, le_rfl, 1, le_rfl, 0, by omega, rfl⟩
    · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, 0, by omega, 1, by omega, rfl⟩
      · exact ⟨1, le_rfl, 0, by omega, 1, by omega, rfl⟩
      · exact ⟨0, by omega, 1, le_rfl, 0, by omega, rfl⟩
      · exact ⟨1, le_rfl, 1, le_rfl, 0, by omega, rfl⟩
  | b' + 2, c, k, hc, _, hklo, hkhi => by
    have ih := exists_one_four_five_three_sum_mid (b' + 1) c
    by_cases hlow : k ≤ c + 3 * (b' + 1) - 2
    · obtain ⟨z, hz, w, hw, y, hy, hsum⟩ := ih k hc (by omega) hklo hlow
      exact ⟨z, hz, w, hw, y, by omega, hsum⟩
    · have hk3_lo : 3 ≤ k - 3 := by omega
      have hk3_hi : k - 3 ≤ c + 3 * (b' + 1) - 2 := by omega
      obtain ⟨z, hz, w, hw, y, hy, hsum⟩ := ih (k - 3) hc (by omega) hk3_lo hk3_hi
      refine ⟨z, hz, w, hw, y + 1, by omega, ?_⟩
      omega

/-- If `B = {1} + C + Vs.sum` where `C.card ∈ {4, 5}`, `IsProductOne C`, and `Vs` consists
of `1 ≤ Vs.length` product-one triples, then `B` contains a product-one submultiset of every size
`k ∈ {0, 1} ∪ [3, |B| - 3] ∪ {|B| - 1, |B|}`. -/
theorem hasProductOneLengths_one_four_five_three_blocks {G : Type*} [Group G]
    {C : Multiset G} {Vs : List (Multiset G)}
    (hCprod : IsProductOne C) (hCcard : C.card = 4 ∨ C.card = 5)
    (hb : 1 ≤ Vs.length) (hVs : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V) :
    ∀ k : ℕ,
      k = 0 ∨ k = 1 ∨
        (3 ≤ k ∧ k ≤ (({1} : Multiset G) + C + Vs.sum).card - 3) ∨
        k = (({1} : Multiset G) + C + Vs.sum).card - 1 ∨
        k = (({1} : Multiset G) + C + Vs.sum).card →
      ∃ U ≤ ({1} : Multiset G) + C + Vs.sum, U.card = k ∧ IsProductOne U := by
  have hVsum : Vs.sum.card = 3 * Vs.length :=
    list_sum_card_eq_mul 3 Vs fun V hV => (hVs V hV).1
  have hBcard : (({1} : Multiset G) + C + Vs.sum).card = 1 + C.card + 3 * Vs.length := by
    rw [Multiset.card_add, Multiset.card_add, Multiset.card_singleton, hVsum]
  intro k hk
  rcases hk with rfl | rfl | ⟨hklo, hkhi⟩ | hkn1 | rfl
  · exact ⟨0, Multiset.zero_le _, rfl, isProductOne_zero⟩
  · refine ⟨({1} : Multiset G), ?_, rfl, isProductOne_singleton_one⟩
    exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
  · have hkhi' : k ≤ C.card + 3 * Vs.length - 2 := by
      rw [hBcard] at hkhi
      omega
    obtain ⟨z, hz, w, hw, y, hy, hsum⟩ :=
      exists_one_four_five_three_sum_mid Vs.length C.card k hCcard hb hklo hkhi'
    let P₁ : Multiset G := if z = 1 then ({1} : Multiset G) else 0
    let P₂ : Multiset G := if w = 1 then C else 0
    let P₃ := Vs.take y
    have hP₁_le : P₁ ≤ ({1} : Multiset G) := by
      dsimp [P₁]
      split_ifs <;> simp
    have hP₂_le : P₂ ≤ C := by
      dsimp [P₂]
      split_ifs <;> simp
    have hP₃_le : P₃.sum ≤ Vs.sum := by
      have h1 : P₃.sum + (Vs.drop y).sum = Vs.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [← h1]
      exact Multiset.le_add_right _ _
    have hP₁_prod : IsProductOne P₁ := by
      dsimp [P₁]
      split_ifs
      · exact isProductOne_singleton_one
      · exact isProductOne_zero
    have hP₂_prod : IsProductOne P₂ := by
      dsimp [P₂]
      split_ifs
      · exact hCprod
      · exact isProductOne_zero
    have hP₃_prod : IsProductOne P₃.sum :=
      isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
    have hP₁_card : P₁.card = z := by
      dsimp [P₁]
      split_ifs with hz1
      · simp [hz1]
      · have hz0 : z = 0 := by omega
        simp [hz0]
    have hP₂_card : P₂.card = C.card * w := by
      dsimp [P₂]
      split_ifs with hw1
      · simp [hw1]
      · have hw0 : w = 0 := by omega
        simp [hw0]
    have hP₃_card : P₃.sum.card = 3 * y := by
      rw [list_sum_card_eq_mul 3 P₃ fun V hV => (hVs V (List.mem_of_mem_take hV)).1]
      simp [P₃, hy]
    refine ⟨P₁ + P₂ + P₃.sum, add_le_add (add_le_add hP₁_le hP₂_le) hP₃_le, ?_,
      isProductOne_add (isProductOne_add hP₁_prod hP₂_prod) hP₃_prod⟩
    rw [Multiset.card_add, Multiset.card_add, hP₁_card, hP₂_card, hP₃_card, hsum]
  · refine ⟨C + Vs.sum, ?_, ?_, isProductOne_add hCprod (isProductOne_list_sum fun V hV => (hVs V hV).2)⟩
    · rw [add_assoc]
      exact Multiset.le_add_left _ _
    · rw [hkn1, hBcard, Multiset.card_add, hVsum]
      omega
  · refine ⟨({1} : Multiset G) + C + Vs.sum, le_rfl, rfl,
      isProductOne_add (isProductOne_add isProductOne_singleton_one hCprod)
        (isProductOne_list_sum fun V hV => (hVs V hV).2)⟩

/-- If `B = {1} + C + Vs.sum ≤ S'` (`|C| ∈ {4, 5}`, `IsProductOne C`, `1 ≤ Vs.length` triples)
satisfies `3 ≤ |G| ≤ |B|` and `|G| ≠ |B| - 2`, then `S'` contains a length-`|G|` product-one
submultiset. -/
theorem hasLenProductOneSubseq_of_one_four_five_triples {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S' C : Multiset G} {Vs : List (Multiset G)}
    (hsub : ({1} : Multiset G) + C + Vs.sum ≤ S')
    (hCprod : IsProductOne C) (hCcard : C.card = 4 ∨ C.card = 5)
    (hb : 1 ≤ Vs.length) (hVs : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V)
    (h3n : 3 ≤ Fintype.card G)
    (hle : Fintype.card G ≤ (({1} : Multiset G) + C + Vs.sum).card)
    (hne2 : Fintype.card G ≠ (({1} : Multiset G) + C + Vs.sum).card - 2) :
    HasLenProductOneSubseq (Fintype.card G) S' := by
  let B := ({1} : Multiset G) + C + Vs.sum
  have hk_range : Fintype.card G = 0 ∨ Fintype.card G = 1 ∨
      (3 ≤ Fintype.card G ∧ Fintype.card G ≤ B.card - 3) ∨
      Fintype.card G = B.card - 1 ∨ Fintype.card G = B.card := by
    dsimp [B] at hle hne2 ⊢
    omega
  obtain ⟨U, hUle, hUcard, hUprod⟩ :=
    hasProductOneLengths_one_four_five_three_blocks hCprod hCcard hb hVs (Fintype.card G) hk_range
  exact ⟨U, hUle.trans hsub, hUcard, hUprod⟩

/-- If `S' = B + R` (`B = {1} + C + Vs.sum`, `|C| ∈ {4, 5}`, `1 ≤ Vs.length` triples,
`|B| ≤ |G|`), any product-one `W ≤ R` with `|G| - |B| ≤ |W| ≤ |G|` and
`|W| ∉ {|G| - 2, |G| - |B| + 2}` completes to a length-`|G|` product-one submultiset of `S'`. -/
theorem hasLenProductOneSubseq_of_one_four_five_triples_and_rem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S' R C : Multiset G} {Vs : List (Multiset G)}
    (hsplit : ({1} : Multiset G) + C + Vs.sum + R = S')
    (hCprod : IsProductOne C) (hCcard : C.card = 4 ∨ C.card = 5)
    (hb : 1 ≤ Vs.length) (hVs : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V)
    (hBle : (({1} : Multiset G) + C + Vs.sum).card ≤ Fintype.card G)
    {W : Multiset G} (hWle : W ≤ R) (hWprod : IsProductOne W)
    (hWlo : Fintype.card G - (({1} : Multiset G) + C + Vs.sum).card ≤ W.card)
    (hWhi : W.card ≤ Fintype.card G)
    (hne_n2 : W.card ≠ Fintype.card G - 2)
    (hne_u2 : W.card ≠ Fintype.card G - (({1} : Multiset G) + C + Vs.sum).card + 2) :
    HasLenProductOneSubseq (Fintype.card G) S' := by
  let B := ({1} : Multiset G) + C + Vs.sum
  let k := Fintype.card G - W.card
  have hVsum : Vs.sum.card = 3 * Vs.length :=
    list_sum_card_eq_mul 3 Vs fun V hV => (hVs V hV).1
  have hBge : 8 ≤ B.card := by
    have hB_eq : B.card = C.card + 1 + 3 * Vs.length := by
      dsimp [B]
      rw [Multiset.card_add, Multiset.card_cons, hVsum]
    omega
  have hk_range : k = 0 ∨ k = 1 ∨ (3 ≤ k ∧ k ≤ B.card - 3) ∨ k = B.card - 1 ∨ k = B.card := by
    dsimp [k, B] at hBle hWlo hWhi hne_n2 hne_u2 hBge ⊢
    omega
  obtain ⟨U, hUle, hUcard, hUprod⟩ :=
    hasProductOneLengths_one_four_five_three_blocks hCprod hCcard hb hVs k hk_range
  refine ⟨U + W, ?_, ?_, isProductOne_add hUprod hWprod⟩
  · rw [← hsplit]
    exact add_le_add hUle hWle
  · rw [Multiset.card_add, hUcard]
    dsimp [k]
    omega

/-- **Pair-Free Multiplicity-3 Lower Bound**:
If `(1 : G) ∉ T`, `∀ x, T.count x ≤ 3`, `|T| = |G| + d(G) - 1`, and `T` contains NO product-one
pair, then at least `d(G)` elements of `G` appear with multiplicity exactly `3` in `T`. -/
theorem card_count_three_ge_smallDavenport_of_pair_free {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {T : Multiset G} (h1 : (1 : G) ∉ T) (hmax : ∀ x : G, T.count x ≤ 3)
    (hcard : T.card = Fintype.card G + smallDavenport G - 1)
    (hnopair : ∀ V₀ ≤ T, V₀.card = 2 → ¬ IsProductOne V₀) :
    smallDavenport G ≤ (Finset.univ.filter (fun x : G => T.count x = 3)).card := by
  let M₃ : Finset G := Finset.univ.filter (fun x : G => T.count x = 3)
  have hsum_T : ∑ x ∈ Finset.univ.erase (1 : G), T.count x = T.card := by
    have hfull := multiset_sum_count_univ T
    rw [← Finset.add_sum_erase Finset.univ (fun x => T.count x) (Finset.mem_univ (1 : G)),
      Multiset.count_eq_zero.mpr h1, zero_add] at hfull
    exact hfull
  have hsum_inv : ∑ x ∈ Finset.univ.erase (1 : G), T.count x⁻¹ = T.card := by
    have hbij : ∑ x ∈ Finset.univ.erase (1 : G), T.count x⁻¹ =
        ∑ x ∈ Finset.univ.erase (1 : G), T.count x := by
      refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        exact inv_ne_one.mpr hx
      · intro a _ b _ hab
        exact inv_injective hab
      · intro y hy
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
        exact ⟨y⁻¹, Finset.mem_erase.mpr ⟨inv_ne_one.mpr hy, Finset.mem_univ _⟩, inv_inv y⟩
      · intro _ _; rfl
    rw [hbij, hsum_T]
  have hbound : ∀ x ∈ Finset.univ.erase (1 : G),
      T.count x + T.count x⁻¹ ≤
        2 + if (x ∈ M₃ ∨ x⁻¹ ∈ M₃) then 1 else 0 := by
    intro x hx
    by_cases heq : x = x⁻¹
    · have hxx : x * x = 1 := by
        calc
          x * x = x * x⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel x
      have hc_le : T.count x ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ T.count x := by omega
        have hle : (([x, x] : List G) : Multiset G) ≤ T := by
          rw [Multiset.le_iff_count]
          intro y
          by_cases hy : y = x
          · subst hy
            simpa [Multiset.coe_count, List.count_cons] using h2'
          · simp [Multiset.coe_count, Ne.symm hy]
        exact hnopair _ hle (by simp) ⟨[x, x], rfl, by simpa using hxx⟩
      rw [← heq]
      omega
    · have hzero : T.count x = 0 ∨ T.count x⁻¹ = 0 := by
        by_contra hpos
        push Not at hpos
        have hc1 : 1 ≤ T.count x := by omega
        have hc2 : 1 ≤ T.count x⁻¹ := by omega
        have hle : (([x, x⁻¹] : List G) : Multiset G) ≤ T := by
          rw [Multiset.le_iff_count]
          intro y
          by_cases hyx : y = x <;> by_cases hyi : y = x⁻¹
          · exact absurd (hyx.symm.trans hyi) heq
          · subst hyx
            simpa [Multiset.coe_count, List.count_cons, Ne.symm hyi] using hc1
          · subst hyi
            simpa [Multiset.coe_count, List.count_cons, Ne.symm hyx] using hc2
          · simp [Multiset.coe_count, Ne.symm hyx, Ne.symm hyi]
        exact hnopair _ hle (by simp) ⟨[x, x⁻¹], rfl, by simp⟩
      have hx_le := hmax x
      have hi_le := hmax x⁻¹
      rcases hzero with h0 | h0
      · by_cases hi3 : T.count x⁻¹ = 3
        · have hiM : x⁻¹ ∈ M₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi3⟩
          simp only [Or.inr hiM, ↓reduceIte, h0, hi3]
          decide
        · omega
      · by_cases hx3 : T.count x = 3
        · have hxM : x ∈ M₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩
          simp only [Or.inl hxM, ↓reduceIte, h0, hx3]
          decide
        · omega
  let F : Finset G := (Finset.univ.erase (1 : G)).filter (fun x => x ∈ M₃ ∨ x⁻¹ ∈ M₃)
  have hF_sub : F ⊆ M₃ ∪ M₃.image Inv.inv := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    rcases hmem with hxM | hiM
    · exact Finset.mem_union_left _ hxM
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x⁻¹, hiM, inv_inv x⟩)
  have hF_card : F.card ≤ 2 * M₃.card := by
    calc
      F.card ≤ (M₃ ∪ M₃.image Inv.inv).card := Finset.card_le_card hF_sub
      _ ≤ M₃.card + (M₃.image Inv.inv).card := Finset.card_union_le _ _
      _ ≤ M₃.card + M₃.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * M₃.card := by omega
  have hsum_le : 2 * T.card ≤
      ∑ x ∈ Finset.univ.erase (1 : G),
        (2 + if (x ∈ M₃ ∨ x⁻¹ ∈ M₃) then (1 : ℕ) else 0) := by
    calc
      2 * T.card = T.card + T.card := by omega
      _ = ∑ x ∈ Finset.univ.erase (1 : G), T.count x +
            ∑ x ∈ Finset.univ.erase (1 : G), T.count x⁻¹ := by rw [hsum_T, hsum_inv]
      _ = ∑ x ∈ Finset.univ.erase (1 : G), (T.count x + T.count x⁻¹) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ x ∈ Finset.univ.erase (1 : G),
            (2 + if (x ∈ M₃ ∨ x⁻¹ ∈ M₃) then 1 else 0) := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hsum_le
  have hite_sum : ∑ x ∈ Finset.univ.erase (1 : G),
      (if (x ∈ M₃ ∨ x⁻¹ ∈ M₃) then (1 : ℕ) else 0) = F.card := by
    rw [← Finset.card_filter]
  rw [hite_sum, hcard] at hsum_le
  have hn : 0 < Fintype.card G := Fintype.card_pos
  change smallDavenport G ≤ M₃.card
  omega

/-- If `∀ x : G, x ^ 3 = 1`, `|G| ≤ 3 * d(G) + 1`, `|G| % 3 ≠ 2`, `S.card = s(G) + |G| - 1`,
`∀ x, S.count x ≤ 3`, and `S` meets `Subgroup.center G`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem gao_of_pair_free_exponent_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hexp : ∀ x : G, x ^ 3 = 1)
    (hd_large : Fintype.card G ≤ 3 * smallDavenport G + 1)
    (hmod : Fintype.card G % 3 ≠ 2)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases hcenter with ⟨z, hz, hzS⟩
  by_cases hz2 : 2 ≤ S.count z
  · exact gao_of_max_count_le_three_of_center_and_pair hcard hmax hz hzS (Or.inl hz2)
  · have hz1 : S.count z = 1 := by
      have := Multiset.count_pos.mpr hzS
      omega
    let S' := S.map (z⁻¹ * ·)
    have hcount1 : S'.count (1 : G) = 1 := by
      rw [multiset_count_map_inv_mul_one, hz1]
    have hmem1 : (1 : G) ∈ S' := Multiset.count_pos.mp (by omega)
    let T := S'.erase 1
    by_cases hex : ∃ V₀ ≤ T, V₀.card = 2 ∧ IsProductOne V₀
    · exact gao_of_max_count_le_three_of_center_and_pair hcard hmax hz hzS (Or.inr hex)
    · have h1T : (1 : G) ∉ T := by
        rw [← Multiset.count_pos, not_lt, Multiset.count_erase_self, hcount1]
      have hmaxT : ∀ x : G, T.count x ≤ 3 := fun x => by
        have h1 := Multiset.le_iff_count.mp (Multiset.erase_le (1 : G) S') x
        rw [multiset_count_map_inv_mul] at h1
        exact h1.trans (hmax (z * x))
      have hTcard : T.card = Fintype.card G + smallDavenport G - 1 := by
        rw [Multiset.card_erase_of_mem hmem1, Multiset.card_map, hcard,
          sConst_eq_smallDavenport_add_one, Nat.pred_eq_sub_one]
        have hn : 0 < Fintype.card G := Fintype.card_pos
        omega
      have hM₃_ge := card_count_three_ge_smallDavenport_of_pair_free h1T hmaxT hTcard
        (fun V₀ h1' h2' h3' => hex ⟨V₀, h1', h2', h3'⟩)
      let M₃ : Finset G := Finset.univ.filter (fun x : G => T.count x = 3)
      change smallDavenport G ≤ M₃.card at hM₃_ge
      let Vs : List (Multiset G) := M₃.toList.map (fun x => Multiset.replicate 3 x)
      have count_rep_sum : ∀ (L : List G), L.Nodup → ∀ y : G,
          ((L.map (fun x => Multiset.replicate 3 x)).sum).count y = if y ∈ L then 3 else 0 := by
        intro L
        induction L with
        | nil => simp
        | @cons a rest ih =>
          intro hnd y
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, Multiset.count_add, ih hnd.2 y]
          by_cases hy : y = a
          · subst hy
            simp [hnd.1]
          · simp [hy]
      have hVs_le_T : Vs.sum ≤ T := by
        rw [Multiset.le_iff_count]
        intro y
        rw [count_rep_sum M₃.toList (Finset.nodup_toList M₃) y]
        split_ifs with hy
        · have hyM : y ∈ M₃ := Finset.mem_toList.mp hy
          have hc3 : T.count y = 3 := (Finset.mem_filter.mp hyM).2
          omega
        · omega
      have hsub : ({1} : Multiset G) + Vs.sum ≤ S' := by
        rw [← Multiset.cons_erase hmem1, ← Multiset.singleton_add]
        exact add_le_add le_rfl hVs_le_T
      have hVs_prop : ∀ V ∈ Vs, V.card = 3 ∧ IsProductOne V := by
        intro V hV
        rcases List.mem_map.mp hV with ⟨x, _, rfl⟩
        refine ⟨Multiset.card_replicate 3 x, ⟨[x, x, x], ?_, ?_⟩⟩
        · exact Multiset.coe_replicate 3 x
        · simpa [pow_three] using hexp x
      have hVs_len : Vs.length = M₃.card := by simp [Vs, Finset.length_toList]
      have hle : Fintype.card G ≤ 3 * Vs.length + 1 := by
        rw [hVs_len]
        omega
      exact hasLenProductOneSubseq_of_center_shift hz
        (hasLenProductOneSubseq_of_one_and_triples hsub hVs_prop hle hmod)

end CaseOne

/-! ## Section 2: Pair/Triple Decompositions and Large-Center Results -/

section CaseTwo

/-- If `∀ x, T.count x ≤ 2` and `|G| + 1 ≤ T.card`, then for every `g : G`, `T` contains a
`2`-element submultiset `[a, b]` with `a * b = g`. -/
theorem exists_pair_with_product_of_max_count_le_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {T : Multiset G} (hmax : ∀ x : G, T.count x ≤ 2)
    (hcard : Fintype.card G + 1 ≤ T.card) (g : G) :
    ∃ a b : G, (([a, b] : List G) : Multiset G) ≤ T ∧ a * b = g := by
  let A₁ : Finset G := T.toFinset.filter (fun x => 1 ≤ T.count x)
  let A₂ : Finset G := T.toFinset.filter (fun x => 2 ≤ T.count x)
  have hsum : A₁.card + A₂.card = T.card := by
    dsimp [A₁, A₂]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hto : ∑ x ∈ T.toFinset, T.count x = T.card := by
      have hsub : T.toFinset ⊆ Finset.univ := Finset.subset_univ _
      rw [← multiset_sum_count_univ T, ← Finset.sum_subset hsub]
      intro x _ hx
      exact Multiset.count_eq_zero.mpr fun hm => hx (Multiset.mem_toFinset.mpr hm)
    rw [← hto]
    apply Finset.sum_congr rfl
    intro x hx
    have hpos : 0 < T.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
    have hle : T.count x ≤ 2 := hmax x
    split_ifs <;> omega
  let B := A₂.image (fun b => g * b⁻¹)
  have hBinj : B.card = A₂.card := by
    apply Finset.card_image_of_injOn
    intro b₁ _ b₂ _ heq
    exact inv_injective (mul_left_cancel heq)
  have hcard_sum : Fintype.card G < A₁.card + B.card := by
    rw [hBinj, hsum]
    omega
  have hinter_nonempty : (A₁ ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have h0 : (A₁ ∩ B).card = 0 := by rw [heq]; rfl
    have hun := Finset.card_union_add_card_inter A₁ B
    have hle : (A₁ ∪ B).card ≤ Fintype.card G := Finset.card_le_univ _
    omega
  rcases hinter_nonempty with ⟨a, ha⟩
  rcases Finset.mem_inter.mp ha with ⟨ha₁, haB⟩
  rcases Finset.mem_image.mp haB with ⟨b, hb₂, hab_eq⟩
  have ha_cnt : 1 ≤ T.count a := (Finset.mem_filter.mp ha₁).2
  have hb_cnt : 2 ≤ T.count b := (Finset.mem_filter.mp hb₂).2
  refine ⟨a, b, ?_, ?_⟩
  · rw [Multiset.le_iff_count]
    intro y
    by_cases hya : y = a <;> by_cases hyb : y = b
    · subst hya
      subst hyb
      simpa [Multiset.coe_count, List.count_cons] using hb_cnt
    · subst hya
      simpa [Multiset.coe_count, List.count_cons, Ne.symm hyb] using ha_cnt
    · subst hyb
      simpa [Multiset.coe_count, List.count_cons, Ne.symm hya] using (by omega : 1 ≤ T.count y)
    · simp [Multiset.coe_count, Ne.symm hya, Ne.symm hyb]
  · calc
      a * b = (g * b⁻¹) * b := by rw [← hab_eq]
      _ = g := by group

/-- If `2 ≤ d(G)`, `S.card = s(G) + |G| - 1`, `∀ y, S.count y ≤ 2`, and `x ∈ S`, then `x` lies in
a `3`-element product-one submultiset `O ≤ S`. -/
theorem exists_triple_containing_of_max_count_le_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hd2 : 2 ≤ smallDavenport G) {S : Multiset G}
    (hcard : S.card = sConst G + Fintype.card G - 1) (hmax : ∀ y : G, S.count y ≤ 2)
    {x : G} (hx : x ∈ S) :
    ∃ O ≤ S, x ∈ O ∧ O.card = 3 ∧ IsProductOne O := by
  let T := S.erase x
  have hTmax : ∀ y : G, T.count y ≤ 2 := fun y =>
    (Multiset.le_iff_count.mp (Multiset.erase_le x S) y).trans (hmax y)
  have hTcard : Fintype.card G + 1 ≤ T.card := by
    rw [Multiset.card_erase_of_mem hx, hcard, sConst_eq_smallDavenport_add_one, Nat.pred_eq_sub_one]
    have hn : 0 < Fintype.card G := Fintype.card_pos
    omega
  obtain ⟨a, b, hable, hab_eq⟩ :=
    exists_pair_with_product_of_max_count_le_two hTmax hTcard x⁻¹
  refine ⟨x ::ₘ (([a, b] : List G) : Multiset G), ?_, Multiset.mem_cons_self x _, by simp, ?_⟩
  · rw [← Multiset.cons_erase hx]
    exact Multiset.cons_le_cons x hable
  · refine ⟨[a, b, x], ?_, ?_⟩
    · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    · simp [← mul_assoc, hab_eq]

/-- **Seeded `(3 + 2 * a)` Decomposition under `h = 2`, `1 ∉ S`, `d(G) ≥ 2`**:
At critical length with `1 ∉ S`, `max count ≤ 2`, and `d(G) ≥ 2`, `S` decomposes as
`O + Vs₂.sum + R = S` with one product-one triple `O`, product-one pairs `Vs₂`, `|R| < |G|`, and
`3 + 2 * Vs₂.length ≥ d(G) + 1`. -/
theorem exists_two_three_decomposition_of_h2 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hd2 : 2 ≤ smallDavenport G) {S : Multiset G}
    (hcard : S.card = sConst G + Fintype.card G - 1) (h1 : (1 : G) ∉ S)
    (hmax : ∀ y : G, S.count y ≤ 2) :
    ∃ (O : Multiset G) (Vs₂ : List (Multiset G)) (R : Multiset G),
      O + Vs₂.sum + R = S ∧ O.card = 3 ∧ IsProductOne O ∧
      (∀ V ∈ Vs₂, V.card = 2 ∧ IsProductOne V) ∧ R.card < Fintype.card G ∧
      smallDavenport G + 1 ≤ 3 + 2 * Vs₂.length := by
  have hSpos : 0 < S.card := by
    rw [hcard, sConst_eq_smallDavenport_add_one]
    have hn : 0 < Fintype.card G := Fintype.card_pos
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hSpos)
  obtain ⟨O, hOle, _, hOcard, hOprod⟩ :=
    exists_triple_containing_of_max_count_le_two hd2 hcard hmax hx
  have h1_rem : (1 : G) ∉ S - O := fun hmem =>
    h1 (Multiset.mem_of_le (Multiset.sub_le_self S O) hmem)
  have hmax_rem : ∀ y : G, (S - O).count y ≤ 2 := fun y =>
    (Multiset.le_iff_count.mp (Multiset.sub_le_self S O) y).trans (hmax y)
  obtain ⟨Vs₂, R, hVsR, hVs_prop, hRlt⟩ :=
    extract_powerBlocks_le_two (1 : G) (S - O).card (S - O) rfl h1_rem hmax_rem
  have hVs₂_prod : ∀ V ∈ Vs₂, V.card = 2 ∧ IsProductOne V := fun V hV =>
    ⟨(hVs_prop V hV).1, (isPowerBlock_one_iff_isProductOne V).mp (hVs_prop V hV).2⟩
  have hsplit : O + Vs₂.sum + R = S := by
    rw [add_assoc, hVsR, add_comm O (S - O), Multiset.sub_add_cancel hOle]
  have hVs_card : Vs₂.sum.card = 2 * Vs₂.length :=
    list_sum_card_eq_mul 2 Vs₂ fun V hV => (hVs₂_prod V hV).1
  have hcards : 3 + 2 * Vs₂.length + R.card = S.card := by
    have hc := congrArg Multiset.card hsplit
    simpa [Multiset.card_add, hOcard, hVs_card, add_assoc] using hc
  have hlower : smallDavenport G + 1 ≤ 3 + 2 * Vs₂.length := by
    rw [hcard, sConst_eq_smallDavenport_add_one] at hcards
    omega
  exact ⟨O, Vs₂, R, hsplit, hOcard, hOprod, hVs₂_prod, hRlt, hlower⟩

/-- Given `a * b * c = 1` and product-one pairs `Vs`, `B = {a, a⁻¹, b, b⁻¹, c, c⁻¹} + Vs.sum`
contains a product-one submultiset of every size `k ∈ {0} ∪ [2, |B| - 2] ∪ {|B|}`. -/
theorem hasProductOneLengths_pairs_with_B6 {G : Type*} [Group G]
    {a b c : G} (habc : a * b * c = 1) {Vs : List (Multiset G)}
    (hVs : ∀ V ∈ Vs, V.card = 2 ∧ IsProductOne V) :
    let B₆ : Multiset G := (([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G)
    ∀ k : ℕ,
      k = 0 ∨ (2 ≤ k ∧ k ≤ (B₆ + Vs.sum).card - 2) ∨ k = (B₆ + Vs.sum).card →
      ∃ U ≤ B₆ + Vs.sum, U.card = k ∧ IsProductOne U := by
  intro B₆
  have hVs_card : Vs.sum.card = 2 * Vs.length :=
    list_sum_card_eq_mul 2 Vs fun V hV => (hVs V hV).1
  have hB₆_card : B₆.card = 6 := by simp [B₆]
  have hBcard : (B₆ + Vs.sum).card = 6 + 2 * Vs.length := by
    rw [Multiset.card_add, hB₆_card, hVs_card]
  have hB₆_prod : IsProductOne B₆ := ⟨[a, a⁻¹, b, b⁻¹, c, c⁻¹], rfl, by simp⟩
  have h2_le : (([a, a⁻¹] : List G) : Multiset G) ≤ B₆ := by
    rw [show B₆ = (([a, a⁻¹] : List G) : Multiset G) + (([b, b⁻¹, c, c⁻¹] : List G) : Multiset G)
      by simp [B₆]]
    exact Multiset.le_add_right _ _
  have h3_le : (([a, b, c] : List G) : Multiset G) ≤ B₆ := by
    have hsplit3 : (([a, b, c] : List G) : Multiset G) +
        (([a⁻¹, b⁻¹, c⁻¹] : List G) : Multiset G) = B₆ := by
      simp only [B₆, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    rw [← hsplit3]
    exact Multiset.le_add_right _ _
  have h4_le : (([a, a⁻¹, b, b⁻¹] : List G) : Multiset G) ≤ B₆ := by
    rw [show B₆ = (([a, a⁻¹, b, b⁻¹] : List G) : Multiset G) + (([c, c⁻¹] : List G) : Multiset G)
      by simp [B₆]]
    exact Multiset.le_add_right _ _
  have h2_prod : IsProductOne (([a, a⁻¹] : List G) : Multiset G) :=
    ⟨[a, a⁻¹], rfl, by simp⟩
  have h3_prod : IsProductOne (([a, b, c] : List G) : Multiset G) :=
    ⟨[a, b, c], rfl, by simpa [← mul_assoc] using habc⟩
  have h4_prod : IsProductOne (([a, a⁻¹, b, b⁻¹] : List G) : Multiset G) :=
    ⟨[a, a⁻¹, b, b⁻¹], rfl, by simp⟩
  intro k hk
  rcases hk with rfl | ⟨hk2, hkhi⟩ | rfl
  · exact ⟨0, Multiset.zero_le _, rfl, isProductOne_zero⟩
  · by_cases heven : k % 2 = 0
    · by_cases hk2_eq : k = 2
      · subst hk2_eq
        exact ⟨_, h2_le.trans (Multiset.le_add_right _ _), by simp, h2_prod⟩
      · by_cases hk4_eq : k = 4
        · subst hk4_eq
          exact ⟨_, h4_le.trans (Multiset.le_add_right _ _), by simp, h4_prod⟩
        · have hk6 : 6 ≤ k := by omega
          let t := (k - 6) / 2
          have ht_le : t ≤ Vs.length := by
            rw [hBcard] at hkhi
            dsimp [t]
            omega
          let P := Vs.take t
          have hP_le : P.sum ≤ Vs.sum := by
            have h1 : P.sum + (Vs.drop t).sum = Vs.sum := by
              rw [← List.sum_append, List.take_append_drop]
            rw [← h1]
            exact Multiset.le_add_right _ _
          have hP_card : P.sum.card = 2 * t := by
            rw [list_sum_card_eq_mul 2 P fun V hV => (hVs V (List.mem_of_mem_take hV)).1]
            simp [P, ht_le]
          have hP_prod : IsProductOne P.sum :=
            isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
          refine ⟨B₆ + P.sum, add_le_add le_rfl hP_le, ?_, isProductOne_add hB₆_prod hP_prod⟩
          rw [Multiset.card_add, hB₆_card, hP_card]
          dsimp [t]
          omega
    · have hk3 : 3 ≤ k := by omega
      let t := (k - 3) / 2
      have ht_le : t ≤ Vs.length := by
        rw [hBcard] at hkhi
        dsimp [t]
        omega
      let P := Vs.take t
      have hP_le : P.sum ≤ Vs.sum := by
        have h1 : P.sum + (Vs.drop t).sum = Vs.sum := by
          rw [← List.sum_append, List.take_append_drop]
        rw [← h1]
        exact Multiset.le_add_right _ _
      have hP_card : P.sum.card = 2 * t := by
        rw [list_sum_card_eq_mul 2 P fun V hV => (hVs V (List.mem_of_mem_take hV)).1]
        simp [P, ht_le]
      have hP_prod : IsProductOne P.sum :=
        isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
      have h3_card : (([a, b, c] : List G) : Multiset G).card = 3 := by simp
      refine ⟨(([a, b, c] : List G) : Multiset G) + P.sum, add_le_add h3_le hP_le, ?_,
        isProductOne_add h3_prod hP_prod⟩
      rw [Multiset.card_add, h3_card, hP_card]
      dsimp [t]
      omega
  · refine ⟨B₆ + Vs.sum, le_rfl, rfl, isProductOne_add hB₆_prod
      (isProductOne_list_sum fun V hV => (hVs V hV).2)⟩

/-- If `B = {a, a⁻¹, b, b⁻¹, c, c⁻¹} + Vs.sum` (`a * b * c = 1`, `Vs` product-one pairs,
`|B| ≤ |G|`) and `B + R = S`, any product-one `W ≤ R` with `|G| - |B| ≤ |W| ≤ |G|` and
`|W| ∉ {|G| - 1, |G| - |B| + 1}` completes to a length-`|G|` product-one submultiset of `S`. -/
theorem hasLenProductOneSubseq_of_pairs_with_B6 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {a b c : G} (habc : a * b * c = 1) {Vs : List (Multiset G)}
    (hsplit : (([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G) + Vs.sum + R = S)
    (hVs : ∀ V ∈ Vs, V.card = 2 ∧ IsProductOne V)
    (hBle : ((([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G) + Vs.sum).card ≤ Fintype.card G)
    {W : Multiset G} (hWle : W ≤ R) (hWprod : IsProductOne W)
    (hWlo : Fintype.card G -
      ((([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G) + Vs.sum).card ≤ W.card)
    (hWhi : W.card ≤ Fintype.card G)
    (hnot_n1 : W.card ≠ Fintype.card G - 1)
    (hnot_u1 : W.card ≠ Fintype.card G -
      ((([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G) + Vs.sum).card + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let B₆ : Multiset G := (([a, a⁻¹, b, b⁻¹, c, c⁻¹] : List G) : Multiset G)
  let B := B₆ + Vs.sum
  have hVs_card : Vs.sum.card = 2 * Vs.length :=
    list_sum_card_eq_mul 2 Vs fun V hV => (hVs V hV).1
  have hBge : 6 ≤ B.card := by
    dsimp [B, B₆]
    rw [Multiset.card_add]
    simp [hVs_card]
  let k := Fintype.card G - W.card
  have hk_range : k = 0 ∨ (2 ≤ k ∧ k ≤ B.card - 2) ∨ k = B.card := by
    dsimp [k, B, B₆] at hBle hWlo hWhi hnot_n1 hnot_u1 hBge ⊢
    omega
  obtain ⟨U, hUle, hUcard, hUprod⟩ :=
    hasProductOneLengths_pairs_with_B6 habc hVs k hk_range
  refine ⟨U + W, ?_, ?_, isProductOne_add hUprod hWprod⟩
  · rw [← hsplit]
    exact add_le_add hUle hWle
  · rw [Multiset.card_add, hUcard]
    dsimp [k]
    omega

/-- **Maximal `g₀`-Power-Block Extraction**:
Repeatedly extracts nonempty `g₀`-power blocks of size `≤ m` until NO nonempty `g₀`-power
block of size `≤ m` remains in `R`. -/
theorem extract_maximal_powerBlocks {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) (m : ℕ) :
    ∀ (sz : ℕ) (T : Multiset G),
      T.card = sz →
      ∃ (Vs : List (Multiset G)) (R : Multiset G),
        Vs.sum + R = T ∧
        (∀ V ∈ Vs, V ≠ 0 ∧ V.card ≤ m ∧ IsPowerBlock g₀ V) ∧
        (∀ C ≤ R, C ≠ 0 → C.card ≤ m → ¬ IsPowerBlock g₀ C) := by
  classical
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro T hsz
    by_cases hex : ∃ V ≤ T, V ≠ 0 ∧ V.card ≤ m ∧ IsPowerBlock g₀ V
    · rcases hex with ⟨V, hVle, hVne, hVcard, hVpow⟩
      have hVpos : 0 < V.card := Multiset.card_pos.mpr hVne
      have hTV_lt : (T - V).card < sz := by
        rw [Multiset.card_sub hVle, hsz]
        have := Multiset.card_le_card hVle
        omega
      obtain ⟨Vs, R, hsum, hVs, hRavoid⟩ := ih (T - V).card hTV_lt (T - V) rfl
      refine ⟨V :: Vs, R, ?_, ?_, hRavoid⟩
      · rw [List.sum_cons, add_assoc, hsum, add_comm V (T - V), Multiset.sub_add_cancel hVle]
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWmem
        · exact ⟨hVne, hVcard, hVpow⟩
        · exact hVs W hWmem
    · refine ⟨[], T, by simp, fun V hV => by simp at hV, ?_⟩
      intro C hCle hCne hCcard hCpow
      exact hex ⟨C, hCle, hCne, hCcard, hCpow⟩

/-- If `S.card = s(G) + |G| - 1`, `S = Multiset.replicate h g₀ + Vs.sum + R`, each `V ∈ Vs` is
a `g₀`-power block of size `≤ h + 1`, and `R.card ≤ d(G)`, then
`hasLenProductOneSubseq_of_powerBlock_saturation` yields a length-`|G|` product-one submultiset. -/
theorem gao_of_maximal_powerBlocks_rem_le_smallDavenport {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S R : Multiset G} {Vs : List (Multiset G)} {g₀ : G} {h : ℕ}
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hsplit : Multiset.replicate h g₀ + Vs.sum + R = S)
    (hVs : ∀ V ∈ Vs, V.card ≤ h + 1 ∧ IsPowerBlock g₀ V)
    (hRle : R.card ≤ smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  have hS_add : h + Vs.sum.card + R.card = S.card := by
    have hc := congrArg Multiset.card hsplit
    simpa [Multiset.card_add, Multiset.card_replicate] using hc
  have hUge : Fintype.card G - h ≤ Vs.sum.card := by
    rw [hcard, sConst_eq_smallDavenport_add_one] at hS_add
    omega
  exact hasLenProductOneSubseq_of_powerBlock_saturation hsplit (Nat.succ_pos h) le_rfl
    (fun V hV => (hVs V hV).1) (fun V hV => (hVs V hV).2) hUge

/-- Strong induction decomposing an inverse-symmetric multiset `T` without `1` (where every
involution appears with even multiplicity) into product-one pairs `{x, x⁻¹}` or `{x, x}`. -/
private theorem symmetric_even_card_pairs {G : Type*} [Group G] [DecidableEq G] :
    ∀ (sz : ℕ) (T : Multiset G),
      T.card = sz →
      (1 : G) ∉ T →
      (∀ x : G, T.count x = T.count x⁻¹) →
      (∀ x : G, x * x = 1 → T.count x % 2 = 0) →
      ∃ Vs : List (Multiset G), Vs.sum = T ∧ (∀ V ∈ Vs, V.card = 2 ∧ IsProductOne V) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro T hsz h1 hsym heven
    by_cases hT0 : T = 0
    · subst hT0
      exact ⟨[], rfl, fun V hV => by simp at hV⟩
    · obtain ⟨x, hxT⟩ := Multiset.exists_mem_of_ne_zero hT0
      have hx1 : x ≠ 1 := fun heq => h1 (heq ▸ hxT)
      have hxpos : 0 < T.count x := Multiset.count_pos.mpr hxT
      by_cases hxx : x * x = 1
      · have hx2 : 2 ≤ T.count x := by
          have := heven x hxx
          omega
        let P : Multiset G := (([x, x] : List G) : Multiset G)
        have hPle : P ≤ T := by
          rw [Multiset.le_iff_count]
          intro y
          by_cases hy : y = x
          · subst hy
            simpa [P, Multiset.coe_count, List.count_cons] using hx2
          · simp [P, Multiset.coe_count, Ne.symm hy]
        have hsub_lt : (T - P).card < sz := by
          rw [Multiset.card_sub hPle, hsz]
          have : P.card = 2 := by simp [P]
          have := Multiset.card_le_card hPle
          omega
        have h1_rem : (1 : G) ∉ T - P := fun hm =>
          h1 (Multiset.mem_of_le (Multiset.sub_le_self T P) hm)
        have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
        have hsym_rem : ∀ y : G, (T - P).count y = (T - P).count y⁻¹ := by
          intro y
          rw [Multiset.count_sub, Multiset.count_sub, hsym y]
          have hPeq : P.count y = P.count y⁻¹ := by
            by_cases hy : y = x
            · subst hy
              rw [hxinv]
            · have hyi : y⁻¹ ≠ x := fun heq => hy (by rw [← inv_inv y, heq, hxinv])
              simp [P, Multiset.coe_count, Ne.symm hy, Ne.symm hyi]
          rw [hPeq]
        have heven_rem : ∀ y : G, y * y = 1 → (T - P).count y % 2 = 0 := by
          intro y hyy
          rw [Multiset.count_sub]
          have hy_even := heven y hyy
          by_cases hy : y = x
          · subst hy
            have hPc : P.count y = 2 := by simp [P, Multiset.coe_count]
            omega
          · have hPc : P.count y = 0 := by simp [P, Multiset.coe_count, Ne.symm hy]
            omega
        obtain ⟨Vs, hVs_sum, hVs_prop⟩ := ih (T - P).card hsub_lt (T - P) rfl h1_rem hsym_rem heven_rem
        refine ⟨P :: Vs, ?_, ?_⟩
        · rw [List.sum_cons, hVs_sum, add_comm P (T - P), Multiset.sub_add_cancel hPle]
        · intro W hW
          rcases List.mem_cons.mp hW with rfl | hWmem
          · exact ⟨by simp [P], ⟨[x, x], rfl, by simpa using hxx⟩⟩
          · exact hVs_prop W hWmem
      · have hxne : x ≠ x⁻¹ := by
          intro heq
          apply hxx
          calc
            x * x = x * x⁻¹ := by nth_rw 2 [heq]
            _ = 1 := mul_inv_cancel x
        have hxipos : 0 < T.count x⁻¹ := by
          rw [← hsym x]
          exact hxpos
        let P : Multiset G := (([x, x⁻¹] : List G) : Multiset G)
        have hPle : P ≤ T := by
          rw [Multiset.le_iff_count]
          intro y
          by_cases hyx : y = x <;> by_cases hyi : y = x⁻¹
          · exact absurd (hyx.symm.trans hyi) hxne
          · subst hyx
            simpa [P, Multiset.coe_count, List.count_cons, Ne.symm hyi] using Nat.succ_le_of_lt hxpos
          · subst hyi
            simpa [P, Multiset.coe_count, List.count_cons, Ne.symm hyx] using Nat.succ_le_of_lt hxipos
          · simp [P, Multiset.coe_count, Ne.symm hyx, Ne.symm hyi]
        have hsub_lt : (T - P).card < sz := by
          rw [Multiset.card_sub hPle, hsz]
          have : P.card = 2 := by simp [P]
          have := Multiset.card_le_card hPle
          omega
        have h1_rem : (1 : G) ∉ T - P := fun hm =>
          h1 (Multiset.mem_of_le (Multiset.sub_le_self T P) hm)
        have hsym_rem : ∀ y : G, (T - P).count y = (T - P).count y⁻¹ := by
          intro y
          rw [Multiset.count_sub, Multiset.count_sub, hsym y]
          have hPeq : P.count y = P.count y⁻¹ := by
            by_cases hyx : y = x <;> by_cases hyi : y = x⁻¹
            · exact absurd (hyx.symm.trans hyi) hxne
            · subst hyx
              simp [P, Ne.symm hyi, hxne]
            · subst hyi
              simp [P, Ne.symm hyx, hxne.symm]
            · have hyx' : y⁻¹ ≠ x := fun heq => hyi (by rw [← inv_inv y, heq])
              have hyi' : y⁻¹ ≠ x⁻¹ := fun heq => hyx (inv_injective heq)
              simp [P, Multiset.coe_count, Ne.symm hyx, Ne.symm hyi, Ne.symm hyx', Ne.symm hyi']
          rw [hPeq]
        have heven_rem : ∀ y : G, y * y = 1 → (T - P).count y % 2 = 0 := by
          intro y hyy
          rw [Multiset.count_sub]
          have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hyy
          have hyx : y ≠ x := fun heq => hxx (heq ▸ hyy)
          have hyi : y ≠ x⁻¹ := fun heq => hxx (by
            have hxy : x = y := by rw [← inv_inv x, ← heq, hy_inv]
            rw [hxy, hyy])
          have hPc : P.count y = 0 := by simp [P, Multiset.coe_count, Ne.symm hyx, Ne.symm hyi]
          rw [hPc, Nat.sub_zero]
          exact heven y hyy
        obtain ⟨Vs, hVs_sum, hVs_prop⟩ := ih (T - P).card hsub_lt (T - P) rfl h1_rem hsym_rem heven_rem
        refine ⟨P :: Vs, ?_, ?_⟩
        · rw [List.sum_cons, hVs_sum, add_comm P (T - P), Multiset.sub_add_cancel hPle]
        · intro W hW
          rcases List.mem_cons.mp hW with rfl | hWmem
          · exact ⟨by simp [P], ⟨[x, x⁻¹], rfl, by simp⟩⟩
          · exact hVs_prop W hWmem

/-- **Symmetric Even-Order Pair Saturation Theorem**:
Any multiset `S` avoiding `1` of size `≥ |G|` (`|G|` even) that is inverse-symmetric
(`S.count x = S.count x⁻¹`) and even on involutions contains a length-`|G|` product-one
submultiset. -/
theorem gao_of_symmetric_even_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} (h1 : (1 : G) ∉ S)
    (hsym : ∀ x : G, S.count x = S.count x⁻¹)
    (heven : ∀ x : G, x * x = 1 → S.count x % 2 = 0)
    (hcard : Fintype.card G ≤ S.card) (hpar : Fintype.card G % 2 = 0) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  obtain ⟨Vs, hVs_sum, hVs_prop⟩ :=
    symmetric_even_card_pairs S.card S rfl h1 hsym heven
  have hVs_le : Vs.sum.card ≥ Fintype.card G := by rwa [hVs_sum]
  exact hasLenProductOneSubseq_of_pair_blocks_parity (R := 0) (by simpa using hVs_sum) hVs_prop
    le_rfl isProductOne_zero (by omega) (Nat.zero_le _) (by simpa using hpar.symm)

/-- If `|G| < 2 * |Z(G)| + d(G)`, `S.card = s(G) + |G| - 1`, and `∀ x, S.count x ≤ 2`, then `S`
contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_two_of_large_center {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hZ : Fintype.card G < 2 * Fintype.card (Subgroup.center G) + smallDavenport G)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcenter : ∃ z ∈ Subgroup.center G, z ∈ S
  · exact gao_of_max_count_le_two_of_mem_center hcard hmax hcenter
  · exfalso
    let Z_fin : Finset G := (Finset.univ : Finset (Subgroup.center G)).map
      ⟨Subtype.val, Subtype.coe_injective⟩
    have hZcard : Z_fin.card = Fintype.card (Subgroup.center G) := by simp [Z_fin]
    have hZmem : ∀ x : G, x ∈ Z_fin ↔ x ∈ Subgroup.center G := by
      intro x
      simp [Z_fin]
    have hsum_le : S.card ≤ ∑ x ∈ Finset.univ \ Z_fin, (2 : ℕ) := by
      rw [← multiset_sum_count_univ S, ← Finset.sum_sdiff (Finset.subset_univ Z_fin)]
      have hZzero : ∑ x ∈ Z_fin, S.count x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        exact Multiset.count_eq_zero.mpr fun hxS => hcenter ⟨x, (hZmem x).mp hx, hxS⟩
      rw [hZzero, add_zero]
      exact Finset.sum_le_sum fun x _ => hmax x
    rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ Z_fin),
      Finset.card_univ, hZcard] at hsum_le
    rw [hcard, sConst_eq_smallDavenport_add_one] at hsum_le
    have hn : 0 < Fintype.card G := Fintype.card_pos
    omega

/-- If `|G| = 2 * |Z(G)| + d(G)`, `|G|` is even, `S.card = s(G) + |G| - 1`, and
`∀ x, S.count x ≤ 2`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_two_of_eq_large_center_even {G : Type*} [Group G] [Fintype G]
    [DecidableEq G]
    (hZ : Fintype.card G = 2 * Fintype.card (Subgroup.center G) + smallDavenport G)
    (hpar : Fintype.card G % 2 = 0)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcenter : ∃ z ∈ Subgroup.center G, z ∈ S
  · exact gao_of_max_count_le_two_of_mem_center hcard hmax hcenter
  · let Z_fin : Finset G := (Finset.univ : Finset (Subgroup.center G)).map
      ⟨Subtype.val, Subtype.coe_injective⟩
    have hZcard : Z_fin.card = Fintype.card (Subgroup.center G) := by simp [Z_fin]
    have hZmem : ∀ x : G, x ∈ Z_fin ↔ x ∈ Subgroup.center G := fun x => by simp [Z_fin]
    have hZzero : ∀ x : G, x ∈ Subgroup.center G → S.count x = 0 := fun x hx =>
      Multiset.count_eq_zero.mpr fun hxS => hcenter ⟨x, hx, hxS⟩
    have hsdiff : (Finset.univ \ Z_fin).card = Fintype.card G - Fintype.card (Subgroup.center G) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z_fin), Finset.card_univ, hZcard]
    have hsum_eq : ∑ x ∈ Finset.univ \ Z_fin, S.count x = ∑ _x ∈ Finset.univ \ Z_fin, (2 : ℕ) := by
      have h1 : ∑ x ∈ Finset.univ \ Z_fin, S.count x = S.card := by
        have hfull := multiset_sum_count_univ S
        rw [← Finset.sum_sdiff (Finset.subset_univ Z_fin)] at hfull
        have hzsum : ∑ x ∈ Z_fin, S.count x = 0 :=
          Finset.sum_eq_zero fun x hx => hZzero x ((hZmem x).mp hx)
        rw [hzsum, add_zero] at hfull
        exact hfull
      rw [h1, Finset.sum_const, smul_eq_mul, hsdiff, hcard, sConst_eq_smallDavenport_add_one]
      have hn : 0 < Fintype.card G := Fintype.card_pos
      have hZle : Fintype.card (Subgroup.center G) ≤ Fintype.card G := by omega
      omega
    have hconst2 : ∀ x ∈ Finset.univ \ Z_fin, S.count x = 2 := by
      by_contra hex
      push Not at hex
      rcases hex with ⟨x₀, hx₀, hne⟩
      have hx₀_lt : S.count x₀ < 2 := Nat.lt_of_le_of_ne (hmax x₀) hne
      have hlt : ∑ x ∈ Finset.univ \ Z_fin, S.count x <
          ∑ _x ∈ Finset.univ \ Z_fin, (2 : ℕ) := by
        apply Finset.sum_lt_sum (fun x _ => hmax x)
        exact ⟨x₀, hx₀, hx₀_lt⟩
      omega
    have h1_not : (1 : G) ∉ S := fun h1S => hcenter ⟨1, Subgroup.one_mem _, h1S⟩
    have hsym : ∀ x : G, S.count x = S.count x⁻¹ := by
      intro x
      by_cases hxZ : x ∈ Subgroup.center G
      · have hxiZ : x⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hxZ
        rw [hZzero x hxZ, hZzero x⁻¹ hxiZ]
      · have hxiZ : x⁻¹ ∉ Subgroup.center G := fun hi => hxZ (by simpa using Subgroup.inv_mem _ hi)
        have hxS : x ∈ Finset.univ \ Z_fin :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxZ ((hZmem x).mp h)⟩
        have hxiS : x⁻¹ ∈ Finset.univ \ Z_fin :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxiZ ((hZmem x⁻¹).mp h)⟩
        rw [hconst2 x hxS, hconst2 x⁻¹ hxiS]
    have heven : ∀ x : G, x * x = 1 → S.count x % 2 = 0 := by
      intro x _
      by_cases hxZ : x ∈ Subgroup.center G
      · rw [hZzero x hxZ]
      · have hxS : x ∈ Finset.univ \ Z_fin :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxZ ((hZmem x).mp h)⟩
        rw [hconst2 x hxS]
    have hScard_ge : Fintype.card G ≤ S.card := by
      rw [hcard, sConst_eq_smallDavenport_add_one]
      have hn : 0 < Fintype.card G := Fintype.card_pos
      omega
    exact gao_of_symmetric_even_card h1_not hsym heven hScard_ge hpar

end CaseTwo

end GaoNonabelian
