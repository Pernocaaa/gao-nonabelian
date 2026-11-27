import GaoNonabelian.Kemperman

/-!
# DeVos's Lemma, Central-Majority Criterion, and Abelian Case

Proves DeVos's multiplicity-`1` dominance lemma via short Kemperman blocks, yielding the
central-majority criterion and Gao's theorem `s'(G) = s(G) + |G| - 1` for finite abelian groups.
-/

namespace GaoNonabelian

section PrefixInterval

/-- If a list of naturals bounded by `h > 0` sums to at least `L`, some prefix sums into
`[L, L + h)`. -/
theorem exists_prefix_sum_in_interval :
    ∀ (ds : List ℕ) (h L : ℕ), 0 < h → (∀ d ∈ ds, d ≤ h) → L ≤ ds.sum →
      ∃ P : List ℕ, P <+: ds ∧ L ≤ P.sum ∧ P.sum < L + h
  | [], h, L, hh, _, hL => by
    simp only [List.sum_nil, Nat.le_zero] at hL
    subst hL
    exact ⟨[], List.nil_prefix, le_rfl, by simpa using hh⟩
  | d :: rest, h, L, hh, hds, hL => by
    by_cases hLd : L ≤ d
    · by_cases hL0 : L = 0
      · subst hL0
        exact ⟨[], List.nil_prefix, le_rfl, by simpa using hh⟩
      · refine ⟨[d], ?_, by simp [hLd], ?_⟩
        · exact ⟨rest, rfl⟩
        · have hd : d ≤ h := hds d List.mem_cons_self
          simp only [List.sum_singleton]
          omega
    · have hdlt : d < L := lt_of_not_ge hLd
      have hrest : L - d ≤ rest.sum := by
        simp only [List.sum_cons] at hL
        omega
      have hds_rest : ∀ x ∈ rest, x ≤ h := fun x hx => hds x (List.mem_cons_of_mem d hx)
      obtain ⟨P, hPpref, hPL, hPh⟩ :=
        exists_prefix_sum_in_interval rest h (L - d) hh hds_rest hrest
      refine ⟨d :: P, ?_, ?_, ?_⟩
      · rcases hPpref with ⟨Q, hQ⟩
        exact ⟨Q, by simp [hQ]⟩
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega

/-- Multiset-list version of `exists_prefix_sum_in_interval`. -/
theorem exists_prefix_multiset_card_in_interval {G : Type*} (Vs : List (Multiset G))
    (h L : ℕ) (hh : 0 < h) (hVs : ∀ V ∈ Vs, V.card ≤ h) (hL : L ≤ Vs.sum.card) :
    ∃ P : List (Multiset G), P <+: Vs ∧ L ≤ P.sum.card ∧ P.sum.card < L + h := by
  have hsum : (Vs.map Multiset.card).sum = Vs.sum.card := by
    clear hVs hL
    induction Vs with
    | nil => simp
    | cons V rest ih => simp [ih]
  have hds : ∀ d ∈ Vs.map Multiset.card, d ≤ h := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨V, hV, rfl⟩
    exact hVs V hV
  obtain ⟨P_cards, hPpref, hPL, hPh⟩ :=
    exists_prefix_sum_in_interval (Vs.map Multiset.card) h L hh hds (hsum ▸ hL)
  rcases hPpref with ⟨Q_cards, hPQ⟩
  let k := P_cards.length
  let P := Vs.take k
  have hk_le : k ≤ Vs.length := by
    have := congrArg List.length hPQ
    simp only [List.length_append, List.length_map] at this
    dsimp [k]
    omega
  have hPmap : P.map Multiset.card = P_cards := by
    dsimp [P, k]
    rw [List.map_take]
    have h1 := congrArg (List.take P_cards.length) hPQ
    rw [List.take_left] at h1
    exact h1.symm
  have hPsum_card : P.sum.card = P_cards.sum := by
    have hsumP : (P.map Multiset.card).sum = P.sum.card := by
      clear hPQ hPmap hPL hPh hL hsum hds hVs
      induction P with
      | nil => simp
      | cons V rest ih => simp [ih]
    rw [← hsumP, hPmap]
  refine ⟨P, List.take_prefix k Vs, ?_, ?_⟩
  · rwa [hPsum_card]
  · rwa [hPsum_card]

end PrefixInterval

section GreedyPhases

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Repeatedly extracts nonempty product-one submultisets of size `≤ h` via
`exists_short_productOne_of_max_count`, leaving a remainder of cardinality `< |G|`. -/
theorem extract_short_blocks (h : ℕ) :
    ∀ (m : ℕ) (T : Multiset G), T.card = m → (1 : G) ∉ T → (∀ g : G, T.count g ≤ h) →
      ∃ (Vs : List (Multiset G)) (R : Multiset G),
        Vs.sum + R = T ∧
        (∀ V ∈ Vs, V ≠ 0 ∧ V.card ≤ h ∧ IsProductOne V) ∧
        R.card < Fintype.card G := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm h1T hmaxT
    by_cases hlt : T.card < Fintype.card G
    · exact ⟨[], T, by simp, fun V hV => by simp at hV, hlt⟩
    · have hge : Fintype.card G ≤ T.card := not_lt.mp hlt
      obtain ⟨V, hVle, hVne, hVcard, hVprod⟩ :=
        exists_short_productOne_of_max_count T h h1T hmaxT hge
      have hVpos : 0 < V.card := Multiset.card_pos.mpr hVne
      have hTV_card : (T - V).card < m := by
        rw [Multiset.card_sub hVle, hm]
        have := Multiset.card_le_card hVle
        omega
      have h1TV : (1 : G) ∉ T - V := fun hmem => h1T (Multiset.mem_of_le (Multiset.sub_le_self T V) hmem)
      have hmaxTV : ∀ g : G, (T - V).count g ≤ h := fun g =>
        (Multiset.le_iff_count.mp (Multiset.sub_le_self T V) g).trans (hmaxT g)
      obtain ⟨Vs, R, hsum, hVs, hRlt⟩ :=
        ih (T - V).card hTV_card (T - V) rfl h1TV hmaxTV
      refine ⟨V :: Vs, R, ?_, ?_, hRlt⟩
      · rw [List.sum_cons, add_assoc, hsum, add_comm V (T - V), Multiset.sub_add_cancel hVle]
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWmem
        · exact ⟨hVne, hVcard, hVprod⟩
        · exact hVs W hWmem

/-- Repeatedly extracts nonempty product-one submultisets from `R` until their sum `W ≤ R`
reaches cardinality at least `target`. -/
theorem extract_until_target :
    ∀ (target : ℕ) (R : Multiset G),
      target + smallDavenport G ≤ R.card →
      ∃ W ≤ R, IsProductOne W ∧ target ≤ W.card := by
  intro target
  induction target using Nat.strong_induction_on with
  | ind target ih =>
    intro R hR
    by_cases ht0 : target = 0
    · subst ht0
      exact ⟨0, Multiset.zero_le R, isProductOne_zero, le_rfl⟩
    · have hpos : 0 < target := Nat.pos_of_ne_zero ht0
      have hs : sConst G ≤ R.card := by
        rw [sConst_eq_smallDavenport_add_one]
        omega
      obtain ⟨W₁, hW₁le, hW₁ne, hW₁prod⟩ := sConst_spec hs
      by_cases hdone : target ≤ W₁.card
      · exact ⟨W₁, hW₁le, hW₁prod, hdone⟩
      · have hW₁lt : W₁.card < target := not_le.mp hdone
        have hW₁pos : 0 < W₁.card := Multiset.card_pos.mpr hW₁ne
        have hnew_lt : target - W₁.card < target := by omega
        have hrem_card : (target - W₁.card) + smallDavenport G ≤ (R - W₁).card := by
          rw [Multiset.card_sub hW₁le]
          omega
        obtain ⟨W₂, hW₂le, hW₂prod, hW₂card⟩ :=
          ih (target - W₁.card) hnew_lt (R - W₁) hrem_card
        refine ⟨W₁ + W₂, ?_, isProductOne_add hW₁prod hW₂prod, ?_⟩
        · have hRW : W₁ + (R - W₁) = R := by rw [add_comm, Multiset.sub_add_cancel hW₁le]
          exact (add_le_add le_rfl hW₂le).trans_eq hRW
        · rw [Multiset.card_add]
          omega

end GreedyPhases

section DeVosMainLemma

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- If `S : Multiset G` has cardinality `s(G) + |G| - 1` and `∀ g, S.count g ≤ S.count 1`,
then `S` contains a product-one submultiset of size `|G|`. -/
theorem devos_lemma {S : Multiset G}
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, S.count g ≤ S.count 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  let h := S.count (1 : G)
  have hn_pos : 0 < n := Fintype.card_pos
  have hs_pos : 0 < sConst G := sConst_pos
  by_cases hn_le_h : n ≤ h
  · refine ⟨Multiset.replicate n (1 : G), ?_, by simp [n], isProductOne_replicate_one n⟩
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = 1
    · subst hx
      simpa using hn_le_h
    · simp [Multiset.count_replicate, Ne.symm hx]
  · have hh_lt_n : h < n := not_le.mp hn_le_h
    have hh_pos : 0 < h := by
      by_contra h0
      have hh0 : h = 0 := by omega
      have hall0 : ∀ g : G, S.count g = 0 := by
        intro g
        have := hmax g
        omega
      have hS0 : S = 0 := by
        ext g
        simp [hall0 g]
      rw [hS0, Multiset.card_zero] at hcard
      omega
    let T : Multiset G := S.filter (· ≠ 1)
    have hS_split : Multiset.replicate h (1 : G) + T = S := by
      ext g
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hg : g = 1
      · subst hg; simp [h]
      · simp [hg, Ne.symm hg]
    have h1T : (1 : G) ∉ T := by
      simp [T]
    have hmaxT : ∀ g : G, T.count g ≤ h := by
      intro g
      by_cases hg : g = 1
      · subst hg
        simp [T]
      · simpa [T, Multiset.count_filter, hg] using hmax g
    have hTcard : T.card = smallDavenport G + n - h := by
      have h1 := congrArg Multiset.card hS_split
      rw [Multiset.card_add, Multiset.card_replicate] at h1
      rw [sConst_eq_smallDavenport_add_one] at hcard
      omega
    obtain ⟨Vs, R, hVsR, hVs, hRlt⟩ :=
      extract_short_blocks h T.card T rfl h1T hmaxT
    let U := Vs.sum
    have hUT : U ≤ T := by
      rw [← hVsR]
      exact Multiset.le_add_right U R
    have hUR_card : U.card + R.card = T.card := by
      have := congrArg Multiset.card hVsR
      simpa [U] using this
    have hVs_prod : ∀ V ∈ Vs, IsProductOne V := fun V hV => (hVs V hV).2.2
    have hVs_card : ∀ V ∈ Vs, V.card ≤ h := fun V hV => (hVs V hV).2.1
    have pad_to_S : ∀ {M : Multiset G}, M ≤ T → IsProductOne M →
        n - h ≤ M.card → M.card ≤ n → HasLenProductOneSubseq n S := by
      intro M hMT hMprod hMlo hMhi
      refine ⟨M + Multiset.replicate (n - M.card) (1 : G), ?_, ?_, ?_⟩
      · rw [← hS_split, add_comm (Multiset.replicate h (1 : G)) T]
        refine add_le_add hMT ?_
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_replicate]
        split_ifs with hx1
        · subst hx1
          simp only [Multiset.count_replicate, ite_eq_left]
          omega
        · exact Nat.zero_le _
      · simp only [Multiset.card_add, Multiset.card_replicate]
        omega
      · exact isProductOne_add hMprod (isProductOne_replicate_one _)
    by_cases hUge : n - h ≤ U.card
    · obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
        exists_prefix_multiset_card_in_interval Vs h (n - h) hh_pos hVs_card hUge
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
      exact pad_to_S hPT hPprod hPlo (by omega)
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
          exists_prefix_multiset_card_in_interval Vs h L hh_pos hVs_card hLU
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
          dsimp [L] at hPhi
          omega
        · rw [Multiset.card_add]
          dsimp [L] at hPlo
          omega

end DeVosMainLemma

section CentralAndAbelian

/-- **Central-Majority Theorem for Nonabelian Groups**:
If `S : Multiset G` has length `s(G) + |G| - 1` and its most frequently occurring element `z`
lies in `Subgroup.center G`, then `S` contains a product-one submultiset of size `|G|`. -/
theorem central_majority_gao {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, S.count g ≤ S.count z) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let S' : Multiset G := S.map (z⁻¹ * ·)
  have hS'card : S'.card = sConst G + Fintype.card G - 1 := by
    simpa [S'] using hcard
  have hcount : ∀ g : G, S'.count g = S.count (z * g) :=
    fun g => multiset_count_map_inv_mul S z g
  have hS'max : ∀ g : G, S'.count g ≤ S'.count 1 := by
    intro g
    rw [hcount g, hcount 1, mul_one]
    exact hmax (z * g)
  obtain ⟨T', hT'le, hT'card, hT'prod⟩ := devos_lemma hS'card hS'max
  let T : Multiset G := T'.map (z * ·)
  have hTle : T ≤ S := by
    have h1 : T ≤ S'.map (z * ·) := Multiset.map_le_map hT'le
    have h2 : S'.map (z * ·) = S := by
      dsimp [S']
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

/-- **Gao's Theorem for Finite Abelian Groups (1996)**:
For every finite abelian group `G`, `s'(G) = s(G) + |G| - 1`. -/
theorem gao_theorem_abelian (G : Type*) [CommGroup G] [Fintype G] :
    sPrimeConst G = sConst G + Fintype.card G - 1 := by
  classical
  apply le_antisymm
  · apply sPrimeConst_le_of_forall
    intro S hScard
    obtain ⟨z, _, hzmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset G) (fun g => S.count g) Finset.univ_nonempty
    have hz : z ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact mul_comm g z
    exact central_majority_gao hz hScard fun g => hzmax g (Finset.mem_univ g)
  · exact sPrimeConst_ge G

end CentralAndAbelian

end GaoNonabelian
