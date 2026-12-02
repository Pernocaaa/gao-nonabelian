import GaoNonabelian.GroupAlgebraGao
import GaoNonabelian.SmallMultiplicity
import GaoNonabelian.DihedralGroups

/-!
# Covering Criteria and Minimal-Counterexample Reduction

Collects product-one reservoir, central near-majority, high-density subgroup, divisor, and
normal-quotient lifting criteria, and packages all proved obstructions into `KnownGaoGroup`,
`CoveredSequence`, and `MinimalUncoveredPair`.
-/

namespace GaoNonabelian

/-! ## Section 1: Core Predicate and Multiset Lifting Helpers -/

section Helpers

/-- Predicate asserting that Gao's equality `s'(G) = s(G) + |G| - 1` holds for `G`. -/
def SatisfiesGao (G : Type*) [Group G] [Fintype G] : Prop :=
  sPrimeConst G = sConst G + Fintype.card G - 1

end Helpers

/-! ## Section 2: Product-One Reservoirs and Generalized DeVos Theorems -/

section ReservoirDeVos

/-- A multiset `B` is a **length-complete product-one reservoir** if for every `k ≤ B.card`,
`B` contains a product-one submultiset of cardinality `k`. -/
def HasAllProductOneLengths {G : Type*} [Group G] (B : Multiset G) : Prop :=
  ∀ k ≤ B.card, HasLenProductOneSubseq k B

theorem hasAllProductOneLengths_zero {G : Type*} [Group G] :
    HasAllProductOneLengths (0 : Multiset G) := by
  intro k hk
  simp only [Multiset.card_zero, Nat.le_zero] at hk
  subst hk
  exact ⟨0, le_rfl, rfl, isProductOne_zero⟩

theorem hasAllProductOneLengths_replicate_one {G : Type*} [Group G] (h : ℕ) :
    HasAllProductOneLengths (Multiset.replicate h (1 : G)) := by
  classical
  intro k hk
  simp only [Multiset.card_replicate] at hk
  refine ⟨Multiset.replicate k (1 : G), ?_, by simp, isProductOne_replicate_one k⟩
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x = 1
  · subst hx
    simpa using hk
  · simp [Multiset.count_replicate, Ne.symm hx]

theorem hasAllProductOneLengths_add_block {G : Type*} [Group G] {B C : Multiset G}
    (hB : HasAllProductOneLengths B) (hCprod : IsProductOne C) (hCcard : C.card ≤ B.card + 1) :
    HasAllProductOneLengths (B + C) := by
  intro k hk
  by_cases hkB : k ≤ B.card
  · exact hasLenProductOneSubseq_mono (Multiset.le_add_right B C) (hB k hkB)
  · have hB_lt : B.card < k := not_le.mp hkB
    have hCk : C.card ≤ k := by omega
    have hk_sub : k - C.card ≤ B.card := by
      rw [Multiset.card_add] at hk
      omega
    obtain ⟨A, hAle, hAcard, hAprod⟩ := hB (k - C.card) hk_sub
    refine ⟨A + C, add_le_add hAle le_rfl, ?_, isProductOne_add hAprod hCprod⟩
    rw [Multiset.card_add, hAcard]
    omega

theorem hasAllProductOneLengths_add_inv_pair {G : Type*} [Group G] {B : Multiset G}
    (hB : HasAllProductOneLengths B) (hpos : 1 ≤ B.card) (x : G) :
    HasAllProductOneLengths (B + ({x, x⁻¹} : Multiset G)) := by
  apply hasAllProductOneLengths_add_block hB
  · refine ⟨[x, x⁻¹], ?_, by simp⟩
    rw [Multiset.insert_eq_cons]
    rfl
  · have h2 : ({x, x⁻¹} : Multiset G).card = 2 := by
      rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    omega

theorem hasAllProductOneLengths_add_order_block {G : Type*} [Group G] [Fintype G]
    {B : Multiset G} (hB : HasAllProductOneLengths B) {x : G}
    (hord : orderOf x ≤ B.card + 1) :
    HasAllProductOneLengths (B + Multiset.replicate (orderOf x) x) := by
  apply hasAllProductOneLengths_add_block hB
  · refine ⟨List.replicate (orderOf x) x, Multiset.coe_replicate _ _, ?_⟩
    simp [pow_orderOf_eq_one]
  · simpa only [Multiset.card_replicate] using hord

/-- If `S : Multiset G` has cardinality `s(G) + |G| - 1` and contains a submultiset `B`
satisfying `HasAllProductOneLengths B` with `d(G) ≤ B.card`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem gao_of_reservoir_ge_smallDavenport {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S B : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hBle : B ≤ S) (hB : HasAllProductOneLengths B) (hd : smallDavenport G ≤ B.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  by_cases hnB : n ≤ B.card
  · exact hasLenProductOneSubseq_mono hBle (hB n hnB)
  · have hBn : B.card < n := not_le.mp hnB
    let T : Multiset G := S - B
    have hTcard : (n - B.card) + smallDavenport G ≤ T.card := by
      dsimp [T]
      rw [Multiset.card_sub hBle, hcard, sConst_eq_smallDavenport_add_one]
      dsimp [n]
      omega
    obtain ⟨W, hWle, hWprod, hWlo, hWhi⟩ := extract_productOne_in_window (n - B.card) T hTcard
    have hWle_n : W.card ≤ n := by
      dsimp [n] at hWhi ⊢
      omega
    have hrem_le : n - W.card ≤ B.card := by omega
    obtain ⟨A, hAle, hAcard, hAprod⟩ := hB (n - W.card) hrem_le
    refine ⟨W + A, ?_, ?_, isProductOne_add hWprod hAprod⟩
    · have hTS : T + B = S := Multiset.sub_add_cancel hBle
      exact (add_le_add hWle hAle).trans_eq hTS
    · rw [Multiset.card_add, hAcard]
      omega

/-- If `S : Multiset G` has cardinality `s(G) + |G| - 1` and `B ≤ S` satisfies
`HasAllProductOneLengths B`, `1 ∉ S - B`, and `(S - B).count g ≤ B.card + 1` for all `g`, then `S`
contains a length-`|G|` product-one submultiset. -/
theorem gao_of_reservoir_max_count {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S B : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hBle : B ≤ S) (hB : HasAllProductOneLengths B)
    (h1T : (1 : G) ∉ S - B) (hmax : ∀ g : G, (S - B).count g ≤ B.card + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  let h := B.card
  let m := h + 1
  have hn_pos : 0 < n := Fintype.card_pos
  have hm_pos : 0 < m := by omega
  by_cases hn_le_h : n ≤ h
  · exact hasLenProductOneSubseq_mono hBle (hB n hn_le_h)
  · have hh_lt_n : h < n := not_le.mp hn_le_h
    let T : Multiset G := S - B
    have hTS : B + T = S := by
      rw [add_comm]
      exact Multiset.sub_add_cancel hBle
    have hTcard : T.card = smallDavenport G + n - h := by
      dsimp [T, h]
      rw [Multiset.card_sub hBle, hcard, sConst_eq_smallDavenport_add_one]
      dsimp [n]
      omega
    obtain ⟨Vs, R, hVsR, hVs, hRlt⟩ :=
      extract_short_blocks m T.card T rfl h1T hmax
    let U := Vs.sum
    have hUT : U ≤ T := by
      rw [← hVsR]
      exact Multiset.le_add_right U R
    have hUR_card : U.card + R.card = T.card := by
      have := congrArg Multiset.card hVsR
      simpa [U] using this
    have hVs_prod : ∀ V ∈ Vs, IsProductOne V := fun V hV => (hVs V hV).2.2
    have hVs_card : ∀ V ∈ Vs, V.card ≤ m := fun V hV => (hVs V hV).2.1
    have pad_to_S : ∀ {M : Multiset G}, M ≤ T → IsProductOne M →
        n - h ≤ M.card → M.card ≤ n → HasLenProductOneSubseq n S := by
      intro M hMT hMprod hMlo hMhi
      have hrem_le : n - M.card ≤ B.card := by
        dsimp [h] at hMlo
        omega
      obtain ⟨A, hAle, hAcard, hAprod⟩ := hB (n - M.card) hrem_le
      refine ⟨A + M, ?_, ?_, isProductOne_add hAprod hMprod⟩
      · rw [← hTS]
        exact add_le_add hAle hMT
      · rw [Multiset.card_add, hAcard]
        omega
    by_cases hUge : n - h ≤ U.card
    · obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
        exists_prefix_multiset_card_in_interval Vs m (n - h) hm_pos hVs_card hUge
      rcases hPpref with ⟨Q, hPQ⟩
      have hPT : P.sum ≤ T := by
        have h1 : P.sum ≤ U := by
          dsimp [U]
          rw [← hPQ, List.sum_append]
          exact Multiset.le_add_right _ _
        exact h1.trans hUT
      have hPprod : IsProductOne P.sum := by
        apply isProductOne_list_sum
        intro V hV
        apply hVs_prod
        rw [← hPQ]
        exact List.mem_append_left Q hV
      exact pad_to_S hPT hPprod hPlo (by dsimp [m] at hPhi; omega)
    · have hUlt : U.card < n - h := not_le.mp hUge
      let target := (n - h) - U.card
      have htarget_card : target + smallDavenport G ≤ R.card := by
        dsimp [target]
        omega
      obtain ⟨W, hWR, hWprod, hWcard⟩ := extract_until_target target R htarget_card
      have hWlt : W.card < n := lt_of_le_of_lt (Multiset.card_le_card hWR) hRlt
      have hUW_sub : U + W ≤ T := by
        rw [← hVsR]
        exact add_le_add le_rfl hWR
      have hUprod : IsProductOne U := isProductOne_list_sum hVs_prod
      by_cases hUW_le : U.card + W.card ≤ n
      · refine pad_to_S hUW_sub (isProductOne_add hUprod hWprod) ?_ ?_
        · rw [Multiset.card_add]
          dsimp [target] at hWcard
          omega
        · rw [Multiset.card_add]
          exact hUW_le
      · have hn_lt_UW : n < U.card + W.card := not_le.mp hUW_le
        let L := U.card + W.card - n
        have hLU : L ≤ U.card := by
          dsimp [L]
          omega
        obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
          exists_prefix_multiset_card_in_interval Vs m L hm_pos hVs_card hLU
        rcases hPpref with ⟨Q, hPQ⟩
        have hUsplit : P.sum + Q.sum = U := by
          dsimp [U]
          rw [← hPQ, List.sum_append]
        have hUcard_split : P.sum.card + Q.sum.card = U.card := by
          have := congrArg Multiset.card hUsplit
          simpa using this
        have hQ_sub : Q.sum ≤ U := by
          rw [← hUsplit]
          exact Multiset.le_add_left _ _
        have hQW_sub : Q.sum + W ≤ T := by
          rw [← hVsR]
          exact add_le_add hQ_sub hWR
        have hQprod : IsProductOne Q.sum := by
          apply isProductOne_list_sum
          intro V hV
          apply hVs_prod
          rw [← hPQ]
          exact List.mem_append_right P hV
        refine pad_to_S hQW_sub (isProductOne_add hQprod hWprod) ?_ ?_
        · rw [Multiset.card_add]
          dsimp [L, m] at hPhi
          omega
        · rw [Multiset.card_add]
          dsimp [L] at hPlo
          omega

theorem hasLenProductOneSubseq_of_center_shift {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hshift : HasLenProductOneSubseq (Fintype.card G) (S.map (z⁻¹ * ·))) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  obtain ⟨T', hT'le, hT'card, hT'prod⟩ := hshift
  let T : Multiset G := T'.map (z * ·)
  have hTle : T ≤ S := by
    have h1 : T ≤ (S.map (z⁻¹ * ·)).map (z * ·) := Multiset.map_le_map hT'le
    have h2 : (S.map (z⁻¹ * ·)).map (z * ·) = S := by
      rw [Multiset.map_map]
      simp
    rwa [h2] at h1
  have hTmap : T.map (z⁻¹ * ·) = T' := by
    dsimp [T]
    rw [Multiset.map_map]
    simp
  have hTcard : T.card = Fintype.card G := by
    simpa [T] using hT'card
  have hTprod : IsProductOne T := by
    have hzinv : z⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hz
    rw [← isProductOne_map_center_mul hzinv hTcard, hTmap]
    exact hT'prod
  exact ⟨T, hTle, hTcard, hTprod⟩

theorem gao_of_central_reservoir_ge_smallDavenport {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S B : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hBle : B ≤ S.map (z⁻¹ * ·)) (hB : HasAllProductOneLengths B) (hd : smallDavenport G ≤ B.card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  apply hasLenProductOneSubseq_of_center_shift hz
  exact gao_of_reservoir_ge_smallDavenport (by simpa using hcard) hBle hB hd

theorem gao_of_central_reservoir_max_count {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S B : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hBle : B ≤ S.map (z⁻¹ * ·)) (hB : HasAllProductOneLengths B)
    (h1T : (1 : G) ∉ S.map (z⁻¹ * ·) - B)
    (hmax : ∀ g : G, (S.map (z⁻¹ * ·) - B).count g ≤ B.card + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  apply hasLenProductOneSubseq_of_center_shift hz
  exact gao_of_reservoir_max_count (by simpa using hcard) hBle hB h1T hmax

/-- Extension of `devos_lemma` from `∀ g, S.count g ≤ S.count 1` to
`∀ g ≠ 1, S.count g ≤ S.count 1 + 1`. -/
theorem devos_lemma_near_majority {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, g ≠ 1 → S.count g ≤ S.count 1 + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let h := S.count (1 : G)
  let B : Multiset G := Multiset.replicate h (1 : G)
  have hBle : B ≤ S := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = 1
    · subst hx
      simp [B, h]
    · simp [B, Multiset.count_replicate, Ne.symm hx]
  have h1T : (1 : G) ∉ S - B := by
    rw [← Multiset.count_pos, not_lt]
    rw [Multiset.count_sub]
    simp [B, h]
  have hmaxT : ∀ g : G, (S - B).count g ≤ B.card + 1 := by
    intro g
    rw [Multiset.card_replicate]
    by_cases hg : g = 1
    · subst hg
      rw [Multiset.count_sub]
      simp [B, h]
    · have hc : (S - B).count g = S.count g := by
        rw [Multiset.count_sub]
        simp [B, Multiset.count_replicate, Ne.symm hg]
      rw [hc]
      exact hmax g hg
  exact gao_of_reservoir_max_count hcard hBle (hasAllProductOneLengths_replicate_one h) h1T hmaxT

/-- If `S : Multiset G` has cardinality `s(G) + |G| - 1` and `z ∈ Subgroup.center G` satisfies
`S.count g ≤ S.count z + 1` for all `g ≠ z`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem central_near_majority_gao {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, g ≠ z → S.count g ≤ S.count z + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  apply hasLenProductOneSubseq_of_center_shift hz
  apply devos_lemma_near_majority (by simpa using hcard)
  intro g hg
  have hcount : ∀ x : G, (S.map (z⁻¹ * ·)).count x = S.count (z * x) := by
    intro x
    rw [Multiset.count_map]
    have hfilt : S.filter (fun a => x = z⁻¹ * a) = S.filter (fun a => z * x = a) := by
      apply Multiset.filter_congr
      intro a _
      constructor
      · intro ha; rw [ha]; group
      · intro ha; rw [← ha]; group
    rw [hfilt]
    simp [Multiset.count_eq_card_filter_eq]
  rw [hcount g, hcount 1, mul_one]
  apply hmax (z * g)
  intro hzg
  apply hg
  calc
    g = z⁻¹ * (z * g) := by group
    _ = z⁻¹ * z := by rw [hzg]
    _ = 1 := inv_mul_cancel z

/-- If `S` has cardinality `s(G) + |G| - 1` with no length-`|G|` product-one submultiset and
`z ∈ Subgroup.center G`, then some `B ≤ S.map (z⁻¹ * ·)` satisfies `HasAllProductOneLengths B`,
`S.count z ≤ B.card < d(G)`, `1 ∉ S.map (z⁻¹ * ·) - B`, no nonempty product-one block of size
`≤ B.card + 1` in `S.map (z⁻¹ * ·) - B`, and an element `g` of multiplicity and order at least
`B.card + 2`. -/
theorem exists_maximal_reservoir_obstruction {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hfail : ¬ HasLenProductOneSubseq (Fintype.card G) S) :
    ∃ B ≤ S.map (z⁻¹ * ·),
      HasAllProductOneLengths B ∧
      S.count z ≤ B.card ∧
      B.card < smallDavenport G ∧
      (1 : G) ∉ S.map (z⁻¹ * ·) - B ∧
      (∀ C ≤ S.map (z⁻¹ * ·) - B, C ≠ 0 → IsProductOne C → B.card + 2 ≤ C.card) ∧
      (∃ g : G, B.card + 2 ≤ (S.map (z⁻¹ * ·) - B).count g ∧ B.card + 2 ≤ orderOf g) := by
  classical
  let S' : Multiset G := S.map (z⁻¹ * ·)
  let K : Finset ℕ := (Finset.range (S'.card + 1)).filter fun k =>
    ∃ B ≤ S', B.card = k ∧ HasAllProductOneLengths B
  have hz_mem_K : S.count z ∈ K := by
    have hcount_one : S'.count (1 : G) = S.count z := multiset_count_map_inv_mul_one S z
    have hrep_le : Multiset.replicate (S.count z) (1 : G) ≤ S' :=
      multiset_replicate_le_iff.mpr hcount_one.ge
    have hcard_le : S.count z ≤ S'.card := by
      simpa using Multiset.card_le_card hrep_le
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hcard_le, Multiset.replicate (S.count z) (1 : G), hrep_le,
      by simp, hasAllProductOneLengths_replicate_one _⟩
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := Finset.exists_max_image K id ⟨S.count z, hz_mem_K⟩
  rw [Finset.mem_filter, Finset.mem_range] at hkmax_mem
  rcases hkmax_mem with ⟨_, B, hBle, hBcard_eq, hBres⟩
  have hB_max : ∀ B' ≤ S', HasAllProductOneLengths B' → B'.card ≤ B.card := by
    intro B' hB'le hB'res
    have hB'K : B'.card ∈ K := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Multiset.card_le_card hB'le), B', hB'le, rfl, hB'res⟩
    have := hkmax_max B'.card hB'K
    dsimp only [id] at this
    omega
  have hcz_le : S.count z ≤ B.card := by
    have := hkmax_max (S.count z) hz_mem_K
    dsimp only [id] at this
    omega
  have hB_lt_d : B.card < smallDavenport G := by
    by_contra hge
    exact hfail (gao_of_central_reservoir_ge_smallDavenport hz hcard hBle hBres (not_lt.mp hge))
  have hBS_add : B + (S' - B) = S' := by
    rw [add_comm]
    exact Multiset.sub_add_cancel hBle
  have hno_short : ∀ C ≤ S' - B, C ≠ 0 → IsProductOne C → B.card + 2 ≤ C.card := by
    intro C hCle hCne hCprod
    by_contra hlt
    have hCle1 : C.card ≤ B.card + 1 := by omega
    have hBC_le : B + C ≤ S' := by
      rw [← hBS_add]
      exact add_le_add le_rfl hCle
    have hBC_res : HasAllProductOneLengths (B + C) :=
      hasAllProductOneLengths_add_block hBres hCprod hCle1
    have hCpos : 0 < C.card := Multiset.card_pos.mpr hCne
    have hle := hB_max (B + C) hBC_le hBC_res
    rw [Multiset.card_add] at hle
    omega
  have h1_not_mem : (1 : G) ∉ S' - B := by
    intro hmem
    have hshort := hno_short ({1} : Multiset G) (Multiset.singleton_le.mpr hmem)
      (Multiset.singleton_ne_zero 1) isProductOne_singleton_one
    simp at hshort
  have hnot_max : ¬ ∀ g : G, (S' - B).count g ≤ B.card + 1 := by
    intro hbound
    exact hfail (gao_of_central_reservoir_max_count hz hcard hBle hBres h1_not_mem hbound)
  push Not at hnot_max
  rcases hnot_max with ⟨g, hgcnt⟩
  have hord_ge : B.card + 2 ≤ orderOf g := by
    by_contra hord_lt
    have hord_le : orderOf g ≤ (S' - B).count g := by omega
    have hrep_le : Multiset.replicate (orderOf g) g ≤ S' - B := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = g
      · subst hx; simpa using hord_le
      · simp [Multiset.count_replicate, Ne.symm hx]
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hrep_ne : Multiset.replicate (orderOf g) g ≠ 0 := by
      intro h0
      have hc := congrArg Multiset.card h0
      simp only [Multiset.card_replicate, Multiset.card_zero] at hc
      omega
    have hrep_prod : IsProductOne (Multiset.replicate (orderOf g) g) := by
      refine ⟨List.replicate (orderOf g) g, Multiset.coe_replicate _ _, ?_⟩
      simp [pow_orderOf_eq_one]
    have hshort := hno_short (Multiset.replicate (orderOf g) g) hrep_le hrep_ne hrep_prod
    simp only [Multiset.card_replicate] at hshort
    omega
  exact ⟨B, hBle, hBres, hcz_le, hB_lt_d, h1_not_mem, hno_short, g, hgcnt, hord_ge⟩

end ReservoirDeVos

/-! ## Section 3: High-Density Subgroup Covering, Divisor Reduction, and Normal-Quotient Lifting -/

section SubgroupAndQuotientReductions

/-- If `H ≤ G` satisfies `SatisfiesGao H` and `S : Multiset G` contains at least `|G| + d(H)`
elements of `H`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_subgroup_high_density {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (hH : SatisfiesGao H) {S : Multiset G}
    (hdense : Fintype.card G + smallDavenport H ≤ (S.filter (· ∈ H)).card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  classical
  have hdvd : Fintype.card H ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  rcases hdvd with ⟨q, hq⟩
  let S_H := S.filter (· ∈ H)
  have hsub : ∀ x ∈ S_H, x ∈ H := fun x hx => (Multiset.mem_filter.mp hx).2
  obtain ⟨SH, hSHmap⟩ := multiset_lift_subtype (· ∈ H) S_H hsub
  have hSH_eq : SH.card = S_H.card := by
    simp [← hSHmap]
  have hSHcard : Fintype.card H * q + smallDavenport H ≤ SH.card := by
    rw [hSH_eq, ← hq]
    exact hdense
  have extract_blocks : ∀ (k : ℕ) (M : Multiset H),
      Fintype.card H * k + smallDavenport H ≤ M.card →
      ∃ U ≤ M, U.card = Fintype.card H * k ∧ IsProductOne U := by
    intro k
    induction k with
    | zero =>
      intro M _
      exact ⟨0, Multiset.zero_le M, by simp, isProductOne_zero⟩
    | succ k ih =>
      intro M hMcard
      have hMprime : sPrimeConst H ≤ M.card := by
        rw [hH, sConst_eq_smallDavenport_add_one]
        have hHpos : 0 < Fintype.card H := Fintype.card_pos
        rw [Nat.mul_succ] at hMcard
        omega
      obtain ⟨B, hBle, hBcard, hBprod⟩ := sPrimeConst_spec hMprime
      have hrem : Fintype.card H * k + smallDavenport H ≤ (M - B).card := by
        rw [Multiset.card_sub hBle, hBcard]
        rw [Nat.mul_succ] at hMcard
        omega
      obtain ⟨U₀, hU₀le, hU₀card, hU₀prod⟩ := ih (M - B) hrem
      refine ⟨B + U₀, ?_, ?_, isProductOne_add hBprod hU₀prod⟩
      · have hMB : B + (M - B) = M := by rw [add_comm, Multiset.sub_add_cancel hBle]
        exact (add_le_add le_rfl hU₀le).trans_eq hMB
      · rw [Multiset.card_add, hBcard, hU₀card, Nat.mul_succ, add_comm]
  obtain ⟨U, hUle, hUcard, hUprod⟩ := extract_blocks q SH hSHcard
  refine ⟨U.map H.subtype, ?_, ?_, isProductOne_map_monoidHom H.subtype hUprod⟩
  · have h1 : U.map Subtype.val ≤ S_H :=
      (Multiset.map_le_map (f := Subtype.val) hUle).trans_eq hSHmap
    exact h1.trans (Multiset.filter_le (· ∈ H) S)
  · simp [hUcard, hq]

/-- If `H ≤ G` is commutative and `|S ∩ H| ≥ |G| + d(H)`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem gao_of_abelian_subgroup_high_density {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (hcomm : ∀ a b : H, a * b = b * a) {S : Multiset G}
    (hdense : Fintype.card G + smallDavenport H ≤ (S.filter (· ∈ H)).card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  exact gao_of_subgroup_high_density H (gao_theorem_abelian H) hdense

/-- If `|S ∩ ⟨g⟩| ≥ |G| + orderOf g - 1`, then `S` contains a length-`|G|` product-one
submultiset. -/
theorem gao_of_cyclic_subgroup_high_density {G : Type*} [Group G] [Fintype G]
    (g : G) [DecidablePred (· ∈ Subgroup.zpowers g)] {S : Multiset G}
    (hdense : Fintype.card G + orderOf g - 1 ≤ (S.filter (· ∈ Subgroup.zpowers g)).card) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let H := Subgroup.zpowers g
  let instFH : Fintype H := Subtype.fintype (· ∈ H)
  have hcomm : ∀ a b : H, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases Subgroup.mem_zpowers_iff.mp ha with ⟨i, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hb with ⟨j, rfl⟩
    apply Subtype.ext
    change g ^ i * g ^ j = g ^ j * g ^ i
    rw [← zpow_add, ← zpow_add, add_comm]
  have hcardH : @Fintype.card H instFH = orderOf g := by
    convert Fintype.card_zpowers (x := g)
  have hd_le : @smallDavenport H _ instFH ≤ orderOf g - 1 := by
    have hs : @sConst H _ instFH ≤ @Fintype.card H instFH := @sConst_le_card H _ instFH
    rw [@sConst_eq_smallDavenport_add_one H _ instFH, hcardH] at hs
    have hpos : 0 < orderOf g := orderOf_pos g
    omega
  have hdense' : Fintype.card G + @smallDavenport H _ instFH ≤ (S.filter (· ∈ H)).card := by
    have hpos : 0 < orderOf g := orderOf_pos g
    have hfilt : (S.filter (· ∈ H)).card = (S.filter (· ∈ Subgroup.zpowers g)).card := rfl
    omega
  exact @gao_of_abelian_subgroup_high_density G _ _ H instFH _ hcomm S hdense'

/-- If `0 < k`, `k ∣ |G|`, and every multiset of cardinality `k + d(G)` has a length-`k`
product-one submultiset, then `SatisfiesGao G`. -/
theorem gao_of_divisor_length_bound {G : Type*} [Group G] [Fintype G]
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Fintype.card G)
    (hsk : ∀ M : Multiset G, M.card = k + smallDavenport G → HasLenProductOneSubseq k M) :
    SatisfiesGao G := by
  classical
  rcases hk_dvd with ⟨r, hr⟩
  have extract_k : ∀ (j : ℕ) (M : Multiset G),
      k * j + smallDavenport G ≤ M.card →
      HasLenProductOneSubseq (k * j) M := by
    intro j
    induction j with
    | zero =>
      intro M _
      exact ⟨0, Multiset.zero_le M, by simp, isProductOne_zero⟩
    | succ j ih =>
      intro M hMcard
      have hk_le : k + smallDavenport G ≤ M.card := by
        rw [Nat.mul_succ] at hMcard
        omega
      obtain ⟨M₀, hM₀le, hM₀card⟩ := multiset_exists_le_of_le_card M hk_le
      obtain ⟨B, hBle_M₀, hBcard, hBprod⟩ := hsk M₀ hM₀card
      have hBle : B ≤ M := hBle_M₀.trans hM₀le
      have hrem : k * j + smallDavenport G ≤ (M - B).card := by
        rw [Multiset.card_sub hBle, hBcard]
        rw [Nat.mul_succ] at hMcard
        omega
      obtain ⟨U, hUle, hUcard, hUprod⟩ := ih (M - B) hrem
      refine ⟨B + U, ?_, ?_, isProductOne_add hBprod hUprod⟩
      · have hMB : B + (M - B) = M := by rw [add_comm, Multiset.sub_add_cancel hBle]
        exact (add_le_add le_rfl hUle).trans_eq hMB
      · rw [Multiset.card_add, hBcard, hUcard, Nat.mul_succ, add_comm]
  apply le_antisymm _ (sPrimeConst_ge G)
  apply sPrimeConst_le_of_forall
  intro S hScard
  rw [hr]
  apply extract_k r S
  rw [hScard, sConst_eq_smallDavenport_add_one, ← hr]
  have hr_pos : 0 < r := by
    have hn : 0 < Fintype.card G := Fintype.card_pos
    rw [hr] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hkr_pos : 0 < k * r := Nat.mul_pos hk_pos hr_pos
  omega

/-- If `0 < k`, `k ∣ |G|`, `∀ g : G, g ^ k = 1`, and `s_k(G) ≤ k + d(G)`,
then `SatisfiesGao G`. -/
theorem gao_of_harborthConst_le {G : Type*} [Group G] [Fintype G]
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Fintype.card G)
    (hk_pow : ∀ g : G, g ^ k = 1)
    (hsk : harborthConst k G ≤ k + smallDavenport G) :
    SatisfiesGao G :=
  gao_of_divisor_length_bound hk_pos hk_dvd fun _ hM =>
    harborthConst_spec hk_pow (by omega)

/-- If `N ⊴ G`, `SatisfiesGao N`, `SatisfiesGao (G ⧸ N)`, and
`|G ⧸ N| * d(N) + d(G ⧸ N) ≤ d(G)`, then `SatisfiesGao G`. -/
theorem gao_of_normal_quotient_lift {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] :
    letI := Classical.decPred (· ∈ N)
    letI : Fintype N := Subtype.fintype (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    SatisfiesGao N →
    SatisfiesGao (G ⧸ N) →
    Fintype.card (G ⧸ N) * smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G →
    SatisfiesGao G := by
  classical
  intro hN hQ hbound
  let q := Fintype.card (G ⧸ N)
  let m := Fintype.card N
  have hcardG : Fintype.card G = q * m := by
    simpa [q, m, Nat.card_eq_fintype_card] using
      Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hq_pos : 0 < q := Fintype.card_pos
  have hm_pos : 0 < m := Fintype.card_pos
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have extract_quotient_blocks : ∀ (k : ℕ) (M : Multiset G),
      k * q + smallDavenport (G ⧸ N) ≤ M.card →
      ∃ Ls : List (List G),
        Ls.length = k ∧
        (∀ L ∈ Ls, L.length = q ∧ L.prod ∈ N) ∧
        (Ls.map (fun (L : List G) => (L : Multiset G))).sum ≤ M := by
    intro k
    induction k with
    | zero =>
      intro M _
      exact ⟨[], rfl, fun L hL => by simp at hL, by simp⟩
    | succ k ih =>
      intro M hMcard
      have hMπ : sPrimeConst (G ⧸ N) ≤ (M.map π).card := by
        rw [Multiset.card_map, hQ, sConst_eq_smallDavenport_add_one]
        change smallDavenport (G ⧸ N) + 1 + q - 1 ≤ M.card
        rw [Nat.succ_mul] at hMcard
        omega
      obtain ⟨U, hUle, hUcard, hUprod⟩ := sPrimeConst_spec hMπ
      obtain ⟨B, hBle, hBmap⟩ := multiset_exists_le_of_map_le π hUle
      rcases hUprod with ⟨Lπ, hLπcoe, hLπprod⟩
      obtain ⟨L, hLcoe, hLmap⟩ := multiset_exists_list_map_eq_of_coe_eq π Lπ B (hBmap.trans hLπcoe.symm)
      have hBcard : B.card = q := by
        have hc := congrArg Multiset.card hBmap
        simpa [Multiset.card_map, hUcard] using hc
      have hLlen : L.length = q := by
        simpa [← hLcoe] using hBcard
      have hLprod : L.prod ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π L.prod = 1
        rw [MonoidHom.map_list_prod π L, hLmap, hLπprod]
      have hrem : k * q + smallDavenport (G ⧸ N) ≤ (M - B).card := by
        rw [Multiset.card_sub hBle, hBcard]
        rw [Nat.succ_mul] at hMcard
        omega
      obtain ⟨Ls, hLs_len, hLs_props, hLs_le⟩ := ih (M - B) hrem
      refine ⟨L :: Ls, by simp [hLs_len], ?_, ?_⟩
      · intro L' hL'
        rcases List.mem_cons.mp hL' with rfl | hL'mem
        · exact ⟨hLlen, hLprod⟩
        · exact hLs_props L' hL'mem
      · change (L : Multiset G) + (Ls.map (fun (L : List G) => (L : Multiset G))).sum ≤ M
        have hBM : B + (M - B) = M := by
          rw [add_comm]
          exact Multiset.sub_add_cancel hBle
        rw [hLcoe]
        exact (add_le_add le_rfl hLs_le).trans_eq hBM
  apply le_antisymm _ (sPrimeConst_ge G)
  apply sPrimeConst_le_of_forall
  intro S hScard
  have hSk : (m + smallDavenport N) * q + smallDavenport (G ⧸ N) ≤ S.card := by
    rw [hScard, sConst_eq_smallDavenport_add_one, hcardG]
    have hmq_pos : 0 < q * m := Nat.mul_pos hq_pos hm_pos
    have hmul : (m + smallDavenport N) * q = q * m + q * smallDavenport N := by
      rw [Nat.add_mul, mul_comm m q, mul_comm (smallDavenport N) q]
    rw [hmul]
    change q * smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G at hbound
    change q * m + q * smallDavenport N + smallDavenport (G ⧸ N) ≤
      smallDavenport G + 1 + q * m - 1
    omega
  obtain ⟨Ls, hLs_len, hLs_props, hLs_le⟩ :=
    extract_quotient_blocks (m + smallDavenport N) S hSk
  let f : Fin Ls.length → N := fun i =>
    ⟨(Ls[i.1]'i.isLt).prod, (hLs_props (Ls[i.1]'i.isLt) (List.getElem_mem i.isLt)).2⟩
  let univI : Multiset (Fin Ls.length) := (List.finRange Ls.length : Multiset (Fin Ls.length))
  let P : Multiset N := univI.map f
  have hPcard : sPrimeConst N ≤ P.card := by
    have hPc : P.card = Ls.length := by simp [P, univI]
    rw [hPc, hLs_len, hN, sConst_eq_smallDavenport_add_one]
    change smallDavenport N + 1 + m - 1 ≤ m + smallDavenport N
    omega
  obtain ⟨W, hWle, hWcard, ⟨LW, hLWcoe, hLWprod⟩⟩ := sPrimeConst_spec hPcard
  obtain ⟨I, hIle, hImap⟩ := multiset_exists_le_of_map_le f hWle
  obtain ⟨idx, hidx_coe, hidx_map⟩ := multiset_exists_list_map_eq_of_coe_eq f LW I (hImap.trans hLWcoe.symm)
  let L_final : List G := idx.flatMap (fun i => Ls[i.1]'i.isLt)
  have hidx_len : idx.length = m := by
    have hc := congrArg Multiset.card hImap
    simpa [← hidx_coe, hWcard] using hc
  have hLfinal_len : L_final.length = Fintype.card G := by
    dsimp [L_final]
    rw [list_flatMap_length]
    have hmapq : idx.map (fun (i : Fin Ls.length) => (Ls[i.1]'i.isLt).length) =
        List.replicate idx.length q := by
      rw [List.eq_replicate_iff]
      refine ⟨List.length_map _, ?_⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (hLs_props (Ls[i.1]'i.isLt) (List.getElem_mem i.isLt)).1
    change (idx.map (fun (i : Fin Ls.length) => (Ls[i.1]'i.isLt).length)).sum = Fintype.card G
    rw [hmapq, List.sum_replicate, smul_eq_mul, hidx_len, hcardG, mul_comm]
  have hLfinal_prod : L_final.prod = 1 := by
    dsimp [L_final]
    rw [list_flatMap_prod]
    have hcoe_prod : idx.map (fun (i : Fin Ls.length) => (Ls[i.1]'i.isLt).prod) =
        LW.map Subtype.val := by
      rw [← hidx_map, List.map_map]
      rfl
    change (idx.map (fun (i : Fin Ls.length) => (Ls[i.1]'i.isLt).prod)).prod = 1
    rw [hcoe_prod]
    change (LW.map N.subtype).prod = 1
    rw [← MonoidHom.map_list_prod N.subtype LW, hLWprod, map_one]
  have hLfinal_sub : (L_final : Multiset G) ≤ S := by
    dsimp [L_final]
    rw [list_flatMap_coe]
    let g : Fin Ls.length → Multiset G := fun i => (Ls[i.1]'i.isLt : Multiset G)
    have hsum1 : ((idx.map g).sum : Multiset G) = (I.map g).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hidx_coe]
    have hsum2 : (I.map g).sum ≤ (univI.map g).sum :=
      multiset_map_sum_le_of_le g hIle
    have hsum3 : (univI.map g).sum = (Ls.map (fun (L : List G) => (L : Multiset G))).sum :=
      finRange_map_getElem_sum Ls (fun (L : List G) => (L : Multiset G))
    exact (hsum1.le.trans hsum2).trans (hsum3.le.trans hLs_le)
  exact ⟨(L_final : Multiset G), hLfinal_sub, by simpa using hLfinal_len,
    ⟨L_final, rfl, hLfinal_prod⟩⟩

end SubgroupAndQuotientReductions

/-! ## Section 4: Minimal-Counterexample Reduction -/

section MinimalCounterexample

/-- Group-level conditions proved in the library to imply `s'(G) = s(G) + |G| - 1`. -/
def KnownGaoGroup (G : Type*) [Group G] [Fintype G] : Prop :=
  (∀ a b : G, a * b = b * a) ∨
  (∃ (p e : ℕ), p.Prime ∧ Fintype.card G = p ^ e ∧
    letI := Classical.decEq G
    AugNilpotent p G (sConst G)) ∨
  (∃ k : ℕ, 0 < k ∧ k < Fintype.card G ∧ k ∣ Fintype.card G ∧
    ∀ M : Multiset G, M.card = k + smallDavenport G → HasLenProductOneSubseq k M) ∨
  (∃ (N : Subgroup G) (_ : N.Normal),
    letI := Classical.decPred (· ∈ N)
    letI : Fintype N := Subtype.fintype (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    N ≠ ⊥ ∧ N ≠ ⊤ ∧ SatisfiesGao N ∧ SatisfiesGao (G ⧸ N) ∧
    Fintype.card (G ⧸ N) * smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G)

/-- Sequence-level conditions proved in the library to force a length-`|G|` product-one
submultiset when `S.card = s(G) + |G| - 1`. -/
def CoveredSequence (G : Type*) [Group G] [Fintype G] (S : Multiset G) : Prop :=
  letI := Classical.decEq G
  (∃ z ∈ Subgroup.center G, ∃ B ≤ S.map (z⁻¹ * ·),
    HasAllProductOneLengths B ∧ smallDavenport G ≤ B.card) ∨
  (∃ z ∈ Subgroup.center G, ∃ B ≤ S.map (z⁻¹ * ·),
    HasAllProductOneLengths B ∧ (1 : G) ∉ S.map (z⁻¹ * ·) - B ∧
    ∀ g : G, (S.map (z⁻¹ * ·) - B).count g ≤ B.card + 1) ∨
  (∃ (g : G) (k₀ : ℕ), 0 < k₀ ∧ k₀ ∣ Fintype.card G ∧ g ^ k₀ ∈ Subgroup.center G ∧
    Fintype.card G + smallDavenport G - Fintype.card G / k₀ ≤ S.count g) ∨
  (∃ H : Subgroup G,
    letI := Classical.decPred (· ∈ H)
    letI : Fintype H := Subtype.fintype (· ∈ H)
    SatisfiesGao H ∧ Fintype.card G + smallDavenport H ≤ (S.filter (· ∈ H)).card) ∨
  (∀ g : G, S.count g ≤ 2) ∨
  ((∀ g : G, S.count g ≤ 3) ∧
    (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G) ∨
  ((∀ g : G, S.count g ≤ 3) ∧ Fintype.card G ≤ 2 * smallDavenport G + 2) ∨
  (∃ t : ℕ, (∀ g : G, S.count g ≤ 3) ∧
    (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G + t ∧
    2 * t + 3 ≤ smallDavenport G ∧ 17 * t + 9 ≤ Fintype.card G) ∨
  (∃ H : Subgroup G,
    letI := Classical.decPred (· ∈ H)
    2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G ∧
    (∀ g : G, S.count g ≤ 3) ∧
    ((∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H)))

/-- Either `KnownGaoGroup G` or `CoveredSequence G S` holds. -/
def CoveredCase (G : Type*) [Group G] [Fintype G] (S : Multiset G) : Prop :=
  KnownGaoGroup G ∨ CoveredSequence G S

/-- Pairs `(G, S)` with `S.card = s(G) + |G| - 1` not covered by `KnownGaoGroup` or
`CoveredSequence`. -/
def UncoveredCriticalPair (G : Type*) [Group G] [Fintype G] (S : Multiset G) : Prop :=
  S.card = sConst G + Fintype.card G - 1 ∧ ¬ KnownGaoGroup G ∧ ¬ CoveredSequence G S

/-- Minimal uncovered pairs `(G, S)`: `UncoveredCriticalPair G S` holds, and every proper subgroup
and nontrivial quotient of `G` satisfies `SatisfiesGao`. -/
def MinimalUncoveredPair (G : Type*) [Group G] [Fintype G] (S : Multiset G) : Prop :=
  UncoveredCriticalPair G S ∧
  (∀ H : Subgroup G, H ≠ ⊤ →
    letI := Classical.decPred (· ∈ H)
    letI : Fintype H := Subtype.fintype (· ∈ H)
    SatisfiesGao H) ∧
  (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    letI := Classical.decPred (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    SatisfiesGao (G ⧸ N))

theorem satisfiesGao_of_knownGaoGroup {G : Type*} [Group G] [Fintype G]
    (hG : KnownGaoGroup G) : SatisfiesGao G := by
  classical
  rcases hG with hcomm | ⟨p, e, hp, hcard, haug⟩ | ⟨k, hkpos, _, hkdvd, hsk⟩ |
    ⟨N, hNorm, _, _, hN, hQ, hbound⟩
  · let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
    exact gao_theorem_abelian G
  · have : Fact p.Prime := ⟨hp⟩
    exact gao_of_augNilpotent_sConst hcard haug
  · exact gao_of_divisor_length_bound hkpos hkdvd hsk
  · exact gao_of_normal_quotient_lift N hN hQ hbound

theorem hasLenProductOneSubseq_of_coveredSequence {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hS : CoveredSequence G S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  classical
  rcases hS with ⟨z, hz, B, hBle, hBres, hBd⟩ |
    ⟨z, hz, B, hBle, hBres, h1T, hmax⟩ |
    ⟨g, k₀, hk₀pos, hk₀dvd, hk₀Z, hcnt⟩ |
    ⟨H, hH, hdense⟩ |
    hmax2 |
    ⟨hmax3, hA3⟩ |
    ⟨hmax3, hle⟩ |
    ⟨t, hmax3, hA3t, hdt, hnt⟩ |
    ⟨H, hH, hmax3, hcoset⟩
  · exact gao_of_central_reservoir_ge_smallDavenport hz hcard hBle hBres hBd
  · exact gao_of_central_reservoir_max_count hz hcard hBle hBres h1T hmax
  · exact center_quotient_multiplicity_gao hk₀pos hk₀dvd hk₀Z hcard hcnt
  · exact gao_of_subgroup_high_density H hH hdense
  · exact gao_of_max_count_le_two S hcard hmax2
  · exact gao_of_max_count_le_three_of_card_three_le_d S hcard hmax3 hA3
  · exact gao_of_max_count_le_three_of_card_le_two_mul_d_add_two S hcard hmax3 hle
  · exact gao_of_max_count_le_three_of_card_three_le_add_slack S hcard hmax3 hA3t hdt hnt
  · let := Classical.decPred (· ∈ H)
    exact gao_of_max_count_le_three_of_subset_index_two_coset H hH S hcard hmax3 hcoset

theorem hasLenProductOneSubseq_of_coveredCase {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hcase : CoveredCase G S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases hcase with hG | hS
  · have hg := satisfiesGao_of_knownGaoGroup hG
    apply sPrimeConst_spec
    rw [hg, hcard]
  · exact hasLenProductOneSubseq_of_coveredSequence hcard hS

/-- Partition of critical-length pairs `(G, S)` into `CoveredCase` and `UncoveredCriticalPair`. -/
theorem coveredCase_or_uncoveredCriticalPair {G : Type*} [Group G] [Fintype G] {S : Multiset G}
    (hcard : S.card = sConst G + Fintype.card G - 1) :
    CoveredCase G S ∨ UncoveredCriticalPair G S := by
  by_cases hcase : CoveredCase G S
  · exact Or.inl hcase
  · refine Or.inr ⟨hcard, ?_, ?_⟩
    · exact fun hG => hcase (Or.inl hG)
    · exact fun hS => hcase (Or.inr hS)

/-- `GaoNonabelianConjecture` holds iff every `UncoveredCriticalPair G S` has a length-`|G|`
product-one submultiset. -/
theorem gao_conjecture_iff_uncoveredCriticalPair :
    GaoNonabelianConjecture ↔
      ∀ (G : Type) [Group G] [Fintype G] (S : Multiset G),
        UncoveredCriticalPair G S → HasLenProductOneSubseq (Fintype.card G) S := by
  constructor
  · intro hconj G _ _ S ⟨hcard, _⟩
    apply sPrimeConst_spec
    rw [hconj G, hcard]
  · intro hcore G _ _
    apply le_antisymm _ (sPrimeConst_ge G)
    apply sPrimeConst_le_of_forall
    intro S hScard
    rcases coveredCase_or_uncoveredCriticalPair hScard with hcase | hhard
    · exact hasLenProductOneSubseq_of_coveredCase hScard hcase
    · exact hcore G S hhard

/-- `GaoNonabelianConjecture` holds iff every `MinimalUncoveredPair G S` has a length-`|G|`
product-one submultiset. -/
theorem gao_conjecture_iff_minimalUncoveredPair :
    GaoNonabelianConjecture ↔
      ∀ (G : Type) [Group G] [Fintype G] (S : Multiset G),
        MinimalUncoveredPair G S → HasLenProductOneSubseq (Fintype.card G) S := by
  constructor
  · intro hconj G _ _ S ⟨⟨hcard, _⟩, _⟩
    apply sPrimeConst_spec
    rw [hconj G, hcard]
  · intro hmin
    by_contra hnot
    have hex : ∃ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = n ∧ ¬ SatisfiesGao G := by
      dsimp [GaoNonabelianConjecture] at hnot
      push Not at hnot
      rcases hnot with ⟨G, instG, instF, hfail⟩
      exact ⟨@Fintype.card G instF, G, instG, instF, rfl, hfail⟩
    classical
    let n₀ := Nat.find hex
    obtain ⟨G, instG, instF, hn₀, hGfail⟩ := Nat.find_spec hex
    have hn₀_min : ∀ {H : Type} [Group H] [Fintype H],
        Fintype.card H < n₀ → SatisfiesGao H := by
      intro H instGH instFH hlt
      by_contra hHfail
      have hbad := Nat.find_min hex hlt
      exact hbad ⟨H, instGH, instFH, rfl, hHfail⟩
    have hG_lt : sConst G + Fintype.card G - 1 < sPrimeConst G := by
      have hge := sPrimeConst_ge G
      have hne : sPrimeConst G ≠ sConst G + Fintype.card G - 1 := hGfail
      omega
    obtain ⟨S, hScard, hSfail⟩ := sPrimeConst_min hG_lt
    have hnot_G : ¬ KnownGaoGroup G := fun hTG => hGfail (satisfiesGao_of_knownGaoGroup hTG)
    have hnot_S : ¬ CoveredSequence G S :=
      fun hTS => hSfail (hasLenProductOneSubseq_of_coveredSequence hScard hTS)
    have hproper : ∀ H : Subgroup G, H ≠ ⊤ →
        let _ := Classical.decPred (· ∈ H)
        let _ : Fintype H := Subtype.fintype (· ∈ H)
        SatisfiesGao H := by
      intro H hHne
      let _ := Classical.decPred (· ∈ H)
      let _ : Fintype H := Subtype.fintype (· ∈ H)
      exact hn₀_min (lt_of_lt_of_eq (subgroup_card_lt_of_ne_top H hHne) hn₀)
    have hquot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
        let _ := Classical.decPred (· ∈ N)
        let _ : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
        SatisfiesGao (G ⧸ N) := by
      intro N hNorm hNne
      let _ := Classical.decPred (· ∈ N)
      let _ : Fintype N := Subtype.fintype (· ∈ N)
      let _ : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
      exact hn₀_min (lt_of_lt_of_eq (quotient_card_lt_of_ne_bot N hNne) hn₀)
    exact hSfail (hmin G S ⟨⟨hScard, hnot_G, hnot_S⟩, hproper, hquot⟩)

/-- Structural necessary conditions for any pair `(G, S)` satisfying `MinimalUncoveredPair G S`. -/
theorem minimalUncoveredPair_structural_bounds {G : Type} [Group G] [Fintype G] [dG : DecidableEq G]
    {S : Multiset G} (hmin : MinimalUncoveredPair G S) :
    (∃ a b : G, a * b ≠ b * a) ∧
    (∀ (H : Subgroup G) (dH : DecidablePred (· ∈ H)), H ≠ ⊤ →
      (@Multiset.filter G (· ∈ H) dH S).card <
        Fintype.card G + @smallDavenport H _ (Subtype.fintype (· ∈ H))) ∧
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → N ≠ ⊤ →
      letI := Classical.decPred (· ∈ N)
      letI : Fintype N := Subtype.fintype (· ∈ N)
      letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
      smallDavenport G <
        Fintype.card (G ⧸ N) * smallDavenport N + smallDavenport (G ⧸ N)) ∧
    (∀ z ∈ Subgroup.center G,
      S.count z < smallDavenport G ∧ ∃ g : G, g ≠ z ∧ S.count z + 2 ≤ S.count g) ∧
    (∀ (g : G) (k₀ : ℕ), 0 < k₀ → k₀ ∣ Fintype.card G → g ^ k₀ ∈ Subgroup.center G →
      S.count g < Fintype.card G + smallDavenport G - Fintype.card G / k₀) ∧
    (∃ g : G, 3 ≤ S.count g) ∧
    ((∀ g : G, S.count g ≤ 3) →
      2 * smallDavenport G + 3 ≤ Fintype.card G ∧
      smallDavenport G + 1 ≤ (Finset.univ.filter (fun g : G => S.count g = 3)).card ∧
      (∀ t : ℕ, 2 * t + 3 ≤ smallDavenport G → 17 * t + 9 ≤ Fintype.card G →
        smallDavenport G + t + 1 ≤ (Finset.univ.filter (fun g : G => S.count g = 3)).card) ∧
      (∀ (H : Subgroup G) [DecidablePred (· ∈ H)],
        2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G →
        (∃ x ∈ S, x ∉ H) ∧ (∃ x ∈ S, x ∈ H)) ∧
      (∀ z ∈ Subgroup.center G,
        S.count z ≤ 1 ∧
        (z ∈ S → ∀ V₀ ≤ (S.map (z⁻¹ * ·)).erase 1,
          V₀.card = 2 → ¬ IsProductOne V₀))) := by
  have hdec : dG = Classical.decEq G := decidableEq_eq_classical G dG
  subst hdec
  let _ : DecidableEq G := Classical.decEq G
  rcases hmin with ⟨⟨hcard, hnotG, hnotS⟩, hproper, hquot⟩
  have hcentral : ∀ z ∈ Subgroup.center G,
      S.count z < smallDavenport G ∧ ∃ g : G, g ≠ z ∧ S.count z + 2 ≤ S.count g := by
    intro z hz
    have hshift_one : (S.map (z⁻¹ * ·)).count (1 : G) = S.count z :=
      multiset_count_map_inv_mul_one S z
    have hrep_le : Multiset.replicate (S.count z) (1 : G) ≤ S.map (z⁻¹ * ·) :=
      multiset_replicate_le_iff.mpr hshift_one.ge
    constructor
    · by_contra hge
      apply hnotS
      exact Or.inl ⟨z, hz, Multiset.replicate (S.count z) (1 : G), hrep_le,
        hasAllProductOneLengths_replicate_one _, by simpa using not_lt.mp hge⟩
    · by_contra hnone
      push Not at hnone
      apply hnotS
      refine Or.inr (Or.inl ⟨z, hz, Multiset.replicate (S.count z) (1 : G), hrep_le,
        hasAllProductOneLengths_replicate_one _, ?_, ?_⟩)
      · rw [← Multiset.count_pos, not_lt, Multiset.count_sub, Multiset.count_replicate]
        simp only [↓reduceIte, hshift_one]
        omega
      · intro g
        rw [Multiset.card_replicate, Multiset.count_sub]
        by_cases hg : g = 1
        · subst hg
          simp only [Multiset.count_replicate, ↓reduceIte, hshift_one]
          omega
        · have hcnt : (S.map (z⁻¹ * ·)).count g = S.count (z * g) :=
            multiset_count_map_inv_mul S z g
          have hzg : z * g ≠ z := by
            intro h
            apply hg
            calc
              g = z⁻¹ * (z * g) := by group
              _ = z⁻¹ * z := by rw [h]
              _ = 1 := inv_mul_cancel z
          have hle := hnone (z * g) hzg
          simp only [Multiset.count_replicate, Ne.symm hg, ↓reduceIte, hcnt]
          omega
  refine ⟨?_, ?_, ?_, hcentral, ?_, ?_, ?_⟩
  · by_contra hcomm
    push Not at hcomm
    exact hnotG (Or.inl hcomm)
  · intro H dH hHne
    by_contra hge
    apply hnotS
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨H, hproper H hHne, ?_⟩)))
    have hfilt : @Multiset.filter G (· ∈ H) dH S =
        @Multiset.filter G (· ∈ H) (Classical.decPred (· ∈ H)) S :=
      filter_congr_decidable S (· ∈ H) dH (Classical.decPred (· ∈ H))
    rw [← hfilt]
    exact not_lt.mp hge
  · intro N hNorm hNbot hNtop
    let _ : DecidablePred (· ∈ N) := Classical.decPred (· ∈ N)
    let _ : Fintype N := Subtype.fintype (· ∈ N)
    let _ : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    by_contra hle
    apply hnotG
    refine Or.inr (Or.inr (Or.inr ⟨N, hNorm, hNbot, hNtop, hproper N hNtop, hquot N hNbot, ?_⟩))
    exact not_lt.mp hle
  · intro g k₀ hk₀pos hk₀dvd hk₀Z
    by_contra hge
    apply hnotS
    exact Or.inr (Or.inr (Or.inl ⟨g, k₀, hk₀pos, hk₀dvd, hk₀Z, not_lt.mp hge⟩))
  · by_contra hle2
    push Not at hle2
    have hmax2 : ∀ g : G, S.count g ≤ 2 := fun g => Nat.lt_succ_iff.mp (hle2 g)
    exact hnotS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmax2)))))
  · intro hmax3
    let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
    have hA3_gt : smallDavenport G + 1 ≤ A₃.card := by
      by_contra hlt
      exact hnotS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmax3, (by omega : A₃.card ≤ smallDavenport G)⟩))))))
    have hcard_ge : 2 * smallDavenport G + 3 ≤ Fintype.card G := by
      by_contra hle
      exact hnotS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmax3, by omega⟩)))))))
    have hslack_gt : ∀ t : ℕ, 2 * t + 3 ≤ smallDavenport G → 17 * t + 9 ≤ Fintype.card G →
        smallDavenport G + t + 1 ≤ A₃.card := by
      intro t hdt hnt
      by_contra hlt
      exact hnotS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨t, hmax3, (by omega : A₃.card ≤ smallDavenport G + t), hdt, hnt⟩))))))))
    have hidx2 : ∀ (H : Subgroup G) [DecidablePred (· ∈ H)],
        2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G →
        (∃ x ∈ S, x ∉ H) ∧ (∃ x ∈ S, x ∈ H) := by
      intro H decH hH2
      by_contra hnot
      have hcoset : (∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H) := by
        by_cases hall : ∀ x ∈ S, x ∈ H
        · exact Or.inl hall
        · by_cases hnone : ∀ x ∈ S, x ∉ H
          · exact Or.inr hnone
          · push Not at hall hnone
            exact False.elim (hnot ⟨hall, hnone⟩)
      let decC := Classical.decPred (· ∈ H)
      have hfeq : @Finset.filter G (· ∈ H) decC Finset.univ =
          @Finset.filter G (· ∈ H) decH Finset.univ :=
        congrArg (fun d => @Finset.filter G (· ∈ H) d Finset.univ) (Subsingleton.elim _ _)
      refine hnotS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨H, ?_, hmax3, hcoset⟩))))))))
      change 2 * (@Finset.filter G (· ∈ H) decC Finset.univ).card = Fintype.card G
      rw [hfeq]
      exact hH2
    have hcenter_pairfree : ∀ z ∈ Subgroup.center G,
        S.count z ≤ 1 ∧
        (z ∈ S → ∀ V₀ ≤ (S.map (z⁻¹ * ·)).erase 1, V₀.card = 2 → ¬ IsProductOne V₀) := by
      intro z hz
      obtain ⟨_, g, _, hg_cnt⟩ := hcentral z hz
      have hgz : S.count g ≤ 3 := hmax3 g
      have hz1 : S.count z ≤ 1 := by omega
      refine ⟨hz1, fun hzS V₀ hV₀le hV₀card hV₀prod => ?_⟩
      let S' : Multiset G := S.map (z⁻¹ * ·)
      have h1S' : (1 : G) ∈ S' := by
        rw [← Multiset.count_pos, multiset_count_map_inv_mul_one]
        exact Multiset.count_pos.mpr hzS
      let B : Multiset G := ({1} : Multiset G) + V₀
      have hBle : B ≤ S' := by
        rw [← Multiset.cons_erase h1S', ← Multiset.singleton_add]
        exact add_le_add le_rfl hV₀le
      have hB : HasAllProductOneLengths B := by
        have h1 : HasAllProductOneLengths ({1} : Multiset G) := by
          simpa using hasAllProductOneLengths_replicate_one (G := G) 1
        exact hasAllProductOneLengths_add_block h1 hV₀prod (by simp [hV₀card])
      have h1T : (1 : G) ∉ S' - B := by
        rw [← Multiset.count_pos, not_lt, Multiset.count_sub]
        have hc1 : S'.count (1 : G) = 1 := by
          rw [multiset_count_map_inv_mul_one]
          have hpos : 0 < S.count z := Multiset.count_pos.mpr hzS
          omega
        have hB1 : 1 ≤ B.count (1 : G) := by simp [B]
        omega
      have hmaxT : ∀ x : G, (S' - B).count x ≤ B.card + 1 := by
        intro x
        have hc_le : (S' - B).count x ≤ S'.count x :=
          Multiset.le_iff_count.mp (Multiset.sub_le_self S' B) x
        have hS'x : S'.count x ≤ 3 := by
          rw [multiset_count_map_inv_mul]
          exact hmax3 (z * x)
        have hBcard : B.card = 3 := by simp [B, hV₀card]
        omega
      exact hnotS (Or.inr (Or.inl ⟨z, hz, B, hBle, hB, h1T, hmaxT⟩))
    exact ⟨hcard_ge, hA3_gt, hslack_gt, hidx2, hcenter_pairfree⟩

/-- No `MinimalUncoveredPair` satisfies `|G| ≤ 2 * d(G) + 2` and `∀ g, S.count g ≤ 3`. -/
theorem not_minimalUncoveredPair_of_max_count_le_three_of_card_le_two_mul_d_add_two
    {G : Type} [Group G] [Fintype G] [dG : DecidableEq G] {S : Multiset G}
    (hmin : MinimalUncoveredPair G S) (hle : Fintype.card G ≤ 2 * smallDavenport G + 2)
    (hmax3 : ∀ g : G, S.count g ≤ 3) : False := by
  have hdec : dG = Classical.decEq G := decidableEq_eq_classical G dG
  subst hdec
  let _ : DecidableEq G := Classical.decEq G
  have hge := ((minimalUncoveredPair_structural_bounds hmin).2.2.2.2.2.2 hmax3).1
  omega

/-- No `MinimalUncoveredPair` satisfies `|G| ≤ 2 * d(G)` and `∀ g, S.count g ≤ 3`. -/
theorem not_minimalUncoveredPair_of_max_count_le_three_of_card_le_two_mul_d {G : Type} [Group G]
    [Fintype G] [dG : DecidableEq G] {S : Multiset G} (hmin : MinimalUncoveredPair G S)
    (hle : Fintype.card G ≤ 2 * smallDavenport G)
    (hmax3 : ∀ g : G, S.count g ≤ 3) : False :=
  not_minimalUncoveredPair_of_max_count_le_three_of_card_le_two_mul_d_add_two hmin (by omega) hmax3

/-- A `MinimalUncoveredPair` satisfies Gao's target conclusion whenever `harborthConst k G ≤ k + d(G)`
for some divisor `k` of `|G|` annihilating every element of `G`. -/
theorem hasLenProductOneSubseq_of_minimalUncoveredPair_of_harborthConst_le {G : Type} [Group G]
    [Fintype G] {S : Multiset G} (hmin : MinimalUncoveredPair G S)
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Fintype.card G)
    (hk_pow : ∀ g : G, g ^ k = 1)
    (hsk : harborthConst k G ≤ k + smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  apply sPrimeConst_spec
  rw [gao_of_harborthConst_le hk_pos hk_dvd hk_pow hsk, hmin.1.1]

section MinimalProdLayersCollapse

open scoped Pointwise

/-- Layer product-set collapse for any uncovered `MinimalUncoveredPair` with `∀ g, S.count g ≤ 3`. -/
theorem minimalUncoveredPair_prod_layers_collapse {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {S : Multiset G} (hmin : MinimalUncoveredPair G S)
    (hmax3 : ∀ g : G, S.count g ≤ 3)
    (hnone : ¬ HasLenProductOneSubseq (Fintype.card G) S) :
    let A₁ : Finset G := S.toFinset
    let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
    let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
    let t : ℕ := A₃.card - smallDavenport G
    let P₁ : Finset G := distinctProdSet (A₁.card - 1) A₁
    let Q₁ : Finset G := distinctProdSet (A₂.card - 1) A₂
    let R₃ : Finset G := distinctProdSet (t + 2) A₃
    1 ≤ t ∧
    t + 3 ≤ R₃.card ∧
    (P₁ * Q₁).card + t + 3 ≤ Fintype.card G ∧
    (P₁ * Q₁).card + 3 ≤ P₁.card + Q₁.card ∧
    2 * t + smallDavenport G + 3 ≤ Fintype.card G ∧
    ∀ p₀ ∈ P₁, ∀ q₀ ∈ Q₁,
      ¬ (∀ p ∈ P₁, ∀ q ∈ Q₁, p * q = p₀ * q₀ → p = p₀ ∧ q = q₀) :=
  prod_layers_collapse_of_not_hasLenProductOne_max_count_le_three S hmin.1.1 hmax3 hnone

end MinimalProdLayersCollapse

/-- Every multiset `S` of cardinality `s(D_n) + |D_n| - 1` over `DihedralGroup n` with maximum
multiplicity at most `3` contains a product-one submultiset of length `2 * n`. -/
theorem gao_of_max_count_le_three_dihedral (n : ℕ) [NeZero n] [DecidableEq (DihedralGroup n)]
    (S : Multiset (DihedralGroup n))
    (hlen : S.card = sConst (DihedralGroup n) + Fintype.card (DihedralGroup n) - 1)
    (hmax3 : ∀ g : DihedralGroup n, S.count g ≤ 3) :
    HasLenProductOneSubseq (Fintype.card (DihedralGroup n)) S := by
  have hcard2d : Fintype.card (DihedralGroup n) = 2 * smallDavenport (DihedralGroup n) := by
    rw [DihedralGroup.card, smallDavenport_dihedral n]
  exact gao_of_max_count_le_three_of_card_eq_two_mul_d S hlen hmax3 hcard2d

end MinimalCounterexample

end GaoNonabelian
