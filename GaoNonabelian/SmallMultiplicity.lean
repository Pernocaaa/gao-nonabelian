import GaoNonabelian.Defs
import GaoNonabelian.DeVosLemma
import GaoNonabelian.DistinctProdPredBound

/-!
# Low-Multiplicity Product-One Submultisets (`max count ≤ 2` and `≤ 3`)

Uses `card_distinctProdSet_pred_ge` and `freiman_three_halves_nonabelian` to prove Gao's
equality at critical length for `max count ≤ 2` and for `max count ≤ 3` under `|A₃| ≤ d(G)`,
`|G| ≤ 2 * d(G) + 2`, single-coset support of an index-`2` subgroup, or linear slack
`2 * t + 3 ≤ d(G)` and `17 * t + 9 ≤ |G|`.
-/

namespace GaoNonabelian

private lemma d3Triple_card_eq_three {G : Type*} [Group G] [DecidableEq G] {A : Finset G}
    (hA : IsD3Triple A) : A.card = 3 := by
  rcases hA with ⟨a, h, hh1, hh3, _, rfl⟩
  have h1 : h ≠ h ^ 2 := by
    intro heq
    apply hh1
    calc h = h * h * h⁻¹ := by group
      _ = h ^ 2 * h⁻¹ := by rw [sq]
      _ = h * h⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel h
  have h2 : (1 : G) ≠ h ^ 2 := by
    intro heq
    apply hh1
    calc h = h ^ 3 * (h ^ 2)⁻¹ := by group
      _ = 1 := by rw [hh3, ← heq, inv_one, mul_one]
  have hd1 : a ≠ a * h := fun heq => hh1 (mul_left_cancel (a := a) (by simpa using heq.symm))
  have hd2 : a ≠ a * h ^ 2 := fun heq => h2 (mul_left_cancel (a := a) (by simpa using heq.symm))
  have hd3 : a * h ≠ a * h ^ 2 := fun heq => h1 (mul_left_cancel heq)
  rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]), Finset.card_pair hd3]

private lemma distinct_three_of_d3Triple_card {G : Type*} [Group G] [DecidableEq G] {A : Finset G}
    (hA : IsD3Triple A) : (distinctProdSet 3 A).card = 3 := by
  rcases hA with ⟨a, h, hh1, hh3, hhc, rfl⟩
  rw [distinctProdSet_three_of_isD3Triple hh1 hh3 hhc]
  have h1 : h ≠ h ^ 2 := by
    intro heq
    apply hh1
    calc h = h * h * h⁻¹ := by group
      _ = h ^ 2 * h⁻¹ := by rw [sq]
      _ = h * h⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel h
  have h2 : (1 : G) ≠ h ^ 2 := by
    intro heq
    apply hh1
    calc h = h ^ 3 * (h ^ 2)⁻¹ := by group
      _ = 1 := by rw [hh3, ← heq, inv_one, mul_one]
  have hd1 : a ^ 3 ≠ a ^ 3 * h := fun heq => hh1 (mul_left_cancel (a := a ^ 3) (by simpa using heq.symm))
  have hd2 : a ^ 3 ≠ a ^ 3 * h ^ 2 := fun heq => h2 (mul_left_cancel (a := a ^ 3) (by simpa using heq.symm))
  have hd3 : a ^ 3 * h ≠ a ^ 3 * h ^ 2 := fun heq => h1 (mul_left_cancel heq)
  rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]), Finset.card_pair hd3]

private lemma gao_of_comm_le_five {G : Type*} [Group G] [Fintype G]
    (hcomm : ∀ x y : G, x * y = y * x)
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let cg : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hgao : @sPrimeConst G cg.toGroup _ = @sConst G cg.toGroup _ + Fintype.card G - 1 :=
    @gao_theorem_abelian G cg _
  exact @sPrimeConst_spec_eq G cg.toGroup _ S (hlen.trans hgao.symm)

/-- Every multiset `S` over `G` of cardinality `|G| + 2` with maximum multiplicity at most `2`
contains a length-`|G|` submultiset whose ordered product equals any prescribed `g : G`. -/
theorem exists_len_card_prod_eq_of_max_count_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = Fintype.card G + 2)
    (hcnt : ∀ g : G, S.count g ≤ 2) :
    ∀ g : G, ∃ T ≤ S, T.card = Fintype.card G ∧ ∃ L : List G, (L : Multiset G) = T ∧ L.prod = g := by
  intro g
  let A₁ : Finset G := S.toFinset
  let A₂ : Finset G := Finset.univ.filter (fun x : G => S.count x = 2)
  have hsplit : A₁.val + A₂.val = S := sum_split_toFinset_filter_two S hcnt
  have hcard_sum : A₁.card + A₂.card = Fintype.card G + 2 := by
    have h1 := congrArg Multiset.card hsplit
    rw [Multiset.card_add, ← Finset.card_def, ← Finset.card_def, hlen] at h1
    exact h1
  have hA₁_le : A₁.card ≤ Fintype.card G := Finset.card_le_univ A₁
  have hA₂_sub : A₂ ⊆ A₁ := fun x hx => by
    have h2 : S.count x = 2 := (Finset.mem_filter.mp hx).2
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  have hA₂_ge2 : 2 ≤ A₂.card := by omega
  have hA₁_ge2 : 2 ≤ A₁.card := hA₂_ge2.trans (Finset.card_le_card hA₂_sub)
  have hnot_both_d3 : ¬ (IsD3Triple A₁ ∧ IsD3Triple A₂) := by
    rintro ⟨hd1, hd2⟩
    have hc1 : A₁.card = 3 := d3Triple_card_eq_three hd1
    have hc2 : A₂.card = 3 := d3Triple_card_eq_three hd2
    have hG4 : Fintype.card G = 4 := by omega
    rcases hd1 with ⟨_, h, hh1, hh3, _, _⟩
    have hdvd3 : orderOf h ∣ 3 := orderOf_dvd_of_pow_eq_one hh3
    have hne1 : orderOf h ≠ 1 := fun h1 => hh1 (orderOf_eq_one_iff.mp h1)
    have hord3 : orderOf h = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left hne1
    have hdvdG : orderOf h ∣ Fintype.card G := orderOf_dvd_card
    rw [hord3, hG4] at hdvdG
    omega
  let P₁ := distinctProdSet (A₁.card - 1) A₁
  let P₂ := distinctProdSet (A₂.card - 1) A₂
  have hP_sum : Fintype.card G + 1 ≤ P₁.card + P₂.card := by
    by_cases h1 : IsD3Triple A₁
    · have h2 : ¬ IsD3Triple A₂ := fun h2 => hnot_both_d3 ⟨h1, h2⟩
      have hb1 := card_distinctProdSet_pred_ge_sub_one A₁ (by omega)
      have hb2 := card_distinctProdSet_pred_ge A₂ (by omega) h2
      dsimp only [P₁, P₂]
      omega
    · have hb1 := card_distinctProdSet_pred_ge A₁ (by omega) h1
      have hb2 := card_distinctProdSet_pred_ge_sub_one A₂ (by omega)
      dsimp only [P₁, P₂]
      omega
  let P₂' := P₂.image (fun y => g * y⁻¹)
  have hP₂'_card : P₂'.card = P₂.card :=
    Finset.card_image_of_injective P₂ (fun y₁ y₂ heq => inv_inj.mp (mul_left_cancel heq))
  have hinter_ne : (P₁ ∩ P₂').Nonempty := by
    rw [← Finset.card_pos]
    have hub : (P₁ ∪ P₂').card ≤ Fintype.card G := Finset.card_le_univ _
    have hsum := Finset.card_union_add_card_inter P₁ P₂'
    rw [hP₂'_card] at hsum
    omega
  rcases hinter_ne with ⟨p₁, hp₁_mem⟩
  rw [Finset.mem_inter] at hp₁_mem
  rcases hp₁_mem with ⟨hp₁P₁, hp₁P₂'⟩
  rcases Finset.mem_image.mp hp₁P₂' with ⟨p₂, hp₂P₂, hp₁_eq⟩
  have hprod_eq : p₁ * p₂ = g := by
    calc p₁ * p₂ = (g * p₂⁻¹) * p₂ := by rw [hp₁_eq]
      _ = g := by group
  rcases mem_distinctProdSet.mp hp₁P₁ with ⟨L₁, hL₁nd, hL₁A, hL₁len, rfl⟩
  rcases mem_distinctProdSet.mp hp₂P₂ with ⟨L₂, hL₂nd, hL₂A, hL₂len, rfl⟩
  refine ⟨((L₁ ++ L₂ : List G) : Multiset G), ?_, ?_, L₁ ++ L₂, rfl, by
    simpa [List.prod_append] using hprod_eq⟩
  · rw [← Multiset.coe_add, ← hsplit]
    exact add_le_add (nodup_list_le_finset_val hL₁nd hL₁A) (nodup_list_le_finset_val hL₂nd hL₂A)
  · rw [Multiset.coe_card, List.length_append, hL₁len, hL₂len]
    omega

/-- Every finite group of order at most `5` is commutative. -/
theorem comm_of_card_le_five {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G ≤ 5) : ∀ x y : G, x * y = y * x := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  rcases (by omega : Fintype.card G = 1 ∨ Fintype.card G = 2 ∨
      Fintype.card G = 3 ∨ Fintype.card G = 4 ∨ Fintype.card G = 5) with
      h1 | h2 | h3 | h4 | h5
  · intro x y
    have hsub := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card G ≤ 1)
    rw [Subsingleton.elim x y]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (isCyclic_of_prime_card (p := 2) (by rw [Nat.card_eq_fintype_card, h2])).commGroup.mul_comm
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (isCyclic_of_prime_card (p := 3) (by rw [Nat.card_eq_fintype_card, h3])).commGroup.mul_comm
  · by_cases hex4 : ∃ g : G, orderOf g = 4
    · rcases hex4 with ⟨g, hg⟩
      have hcard_nat : Nat.card G = 4 := by rw [Nat.card_eq_fintype_card, h4]
      have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hg, hcard_nat])
      intro x y
      have hx : x ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top x
      have hy : y ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top y
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨a, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hy with ⟨b, rfl⟩
      rw [← zpow_add, add_comm a b, zpow_add]
    · have hsq1 : ∀ g : G, g ^ 2 = 1 := fun g => by
        have hdvd : orderOf g ∣ 4 := h4 ▸ orderOf_dvd_card
        have hne4 : orderOf g ≠ 4 := fun heq => hex4 ⟨g, heq⟩
        have hpos_ord : 0 < orderOf g := orderOf_pos g
        have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        have hdvd2 : orderOf g ∣ 2 := by
          rcases (by omega : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4) with
            h | h | h | h
          · simp [h]
          · simp [h]
          · exfalso; rw [h] at hdvd; omega
          · exact False.elim (hne4 h)
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      intro x y
      have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq1 z)
      calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hinv y, hinv x]
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (isCyclic_of_prime_card (p := 5) (by rw [Nat.card_eq_fintype_card, h5])).commGroup.mul_comm

/-- Every finite group of order at least `6` has `d(G) ≥ 2`. -/
theorem two_le_smallDavenport_of_six_le_card (G : Type*) [Group G] [Fintype G]
    (hcard : 6 ≤ Fintype.card G) : 2 ≤ smallDavenport G := by
  classical
  by_cases hsq : ∃ g : G, g ≠ 1 ∧ g ^ 2 ≠ 1
  · rcases hsq with ⟨g, hg1, hg2⟩
    have hfree : ¬ HasNonemptyProductOneSubseq (g ::ₘ g ::ₘ 0) := by
      rintro ⟨x, hxle, hxne, L, hLcoe, hLprod⟩
      have hx_le : (L : Multiset G) ≤ g ::ₘ g ::ₘ 0 := hLcoe ▸ hxle
      have hLne : L ≠ [] := fun hnil => hxne (by rw [← hLcoe, hnil, Multiset.coe_nil])
      have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
      have hlen_le : L.length ≤ 2 := by
        simpa [Multiset.coe_card] using Multiset.card_le_card hx_le
      have hmem : ∀ z ∈ L, z = g := fun z hz => by
        have hzm : z ∈ g ::ₘ g ::ₘ (0 : Multiset G) := Multiset.mem_of_le hx_le (Multiset.mem_coe.mpr hz)
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzm
        rcases hzm with rfl | rfl <;> rfl
      rcases (by omega : L.length = 1 ∨ L.length = 2) with h1 | h2
      · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
        have hzg := hmem z List.mem_cons_self
        rw [List.prod_singleton] at hLprod
        exact hg1 (hzg ▸ hLprod)
      · obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.mp h2
        have hz1 := hmem z₁ (by simp)
        have hz2 := hmem z₂ (by simp)
        rw [hz1, hz2, List.prod_cons, List.prod_singleton, ← sq] at hLprod
        exact hg2 hLprod
    simpa using le_smallDavenport_of_exists hfree
  · push Not at hsq
    have hinv : ∀ z : G, z⁻¹ = z := fun z => by
      by_cases hz1 : z = 1
      · simp [hz1]
      · exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq z hz1)
    have hdiff1 : (Finset.univ \ ({1} : Finset G)).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
      omega)
    rcases hdiff1 with ⟨a, ha⟩
    have ha1 : a ≠ 1 := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr h)
    have hdiff2 : (Finset.univ \ ({1, a} : Finset G)).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair ha1.symm]
      omega)
    rcases hdiff2 with ⟨b, hb⟩
    have hb1 : b ≠ 1 := fun h => (Finset.mem_sdiff.mp hb).2 (by simp [h])
    have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp hb).2 (by simp [h])
    have hab1 : a * b ≠ 1 := fun h => hba (by
      calc b = a⁻¹ := eq_inv_of_mul_eq_one_right h
        _ = a := hinv a)
    have hba1 : b * a ≠ 1 := fun h => hba (by
      calc b = a⁻¹ := eq_inv_of_mul_eq_one_left h
        _ = a := hinv a)
    have hfree : ¬ HasNonemptyProductOneSubseq (a ::ₘ b ::ₘ 0) := by
      rintro ⟨x, hxle, hxne, L, hLcoe, hLprod⟩
      have hsub_sub : (L : Multiset G) ≤ a ::ₘ b ::ₘ 0 := hLcoe ▸ hxle
      have hnot_nil : L ≠ [] := fun hnil => hxne (by rw [← hLcoe, hnil, Multiset.coe_nil])
      have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hnot_nil
      have hL_le2 : L.length ≤ 2 := by
        simpa [Multiset.coe_card] using Multiset.card_le_card hsub_sub
      rcases (by omega : L.length = 1 ∨ L.length = 2) with h1 | h2
      · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
        have hzm : z ∈ a ::ₘ b ::ₘ (0 : Multiset G) := Multiset.mem_of_le hsub_sub (by simp)
        rw [List.prod_singleton] at hLprod
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzm
        rcases hzm with rfl | rfl
        · exact ha1 hLprod
        · exact hb1 hLprod
      · obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.mp h2
        have hca := Multiset.le_iff_count.mp hsub_sub a
        have hcb := Multiset.le_iff_count.mp hsub_sub b
        have hz1m : z₁ ∈ a ::ₘ b ::ₘ (0 : Multiset G) := Multiset.mem_of_le hsub_sub (by simp)
        have hz2m : z₂ ∈ a ::ₘ b ::ₘ (0 : Multiset G) := Multiset.mem_of_le hsub_sub (by simp)
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz1m hz2m
        rw [List.prod_cons, List.prod_singleton] at hLprod
        rcases hz1m with rfl | rfl <;> rcases hz2m with rfl | rfl
        · exfalso
          simp [hba.symm] at hca
        · exact hab1 hLprod
        · exact hba1 hLprod
        · exfalso
          simp [hba] at hcb
    simpa using le_smallDavenport_of_exists hfree

/-- Every finite group of order at least `6` has `d(G) ≥ 3`. -/
theorem three_le_smallDavenport_of_six_le_card (G : Type*) [Group G] [Fintype G]
    (hcard : 6 ≤ Fintype.card G) : 3 ≤ smallDavenport G := by
  classical
  by_cases hord4 : ∃ g : G, 4 ≤ orderOf g
  · rcases hord4 with ⟨g, hg4⟩
    have hfree : ¬ HasNonemptyProductOneSubseq (g ::ₘ g ::ₘ g ::ₘ 0) := by
      rintro ⟨x, hxle, hxne, L, hLcoe, hLprod⟩
      have hx_le : (L : Multiset G) ≤ g ::ₘ g ::ₘ g ::ₘ 0 := hLcoe ▸ hxle
      have hLne : L ≠ [] := fun hnil => hxne (by rw [← hLcoe, hnil, Multiset.coe_nil])
      have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
      have hlen_le : L.length ≤ 3 := by
        simpa [Multiset.coe_card] using Multiset.card_le_card hx_le
      have hL_eq : L = List.replicate L.length g := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun z hz => ?_⟩
        have hzm : z ∈ g ::ₘ g ::ₘ g ::ₘ (0 : Multiset G) :=
          Multiset.mem_of_le hx_le (Multiset.mem_coe.mpr hz)
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzm
        rcases hzm with rfl | rfl | rfl <;> rfl
      rw [hL_eq, List.prod_replicate] at hLprod
      have hdvd : orderOf g ∣ L.length := orderOf_dvd_of_pow_eq_one hLprod
      have hle : orderOf g ≤ L.length := Nat.le_of_dvd hlen_pos hdvd
      omega
    simpa using le_smallDavenport_of_exists hfree
  · push Not at hord4
    by_cases hord3 : ∃ a : G, orderOf a = 3
    · rcases hord3 with ⟨a, ha3⟩
      have ha1 : a ≠ 1 := fun h => by
        rw [h, orderOf_one] at ha3
        omega
      have ha2 : a ^ 2 ≠ 1 := fun h => by
        have hdvd := orderOf_dvd_of_pow_eq_one h
        rw [ha3] at hdvd
        omega
      have ha2_ne_a : a ^ 2 ≠ a := fun h => ha1 (by
        calc a = a ^ 2 * a⁻¹ := by rw [sq, mul_inv_cancel_right]
          _ = a * a⁻¹ := by rw [h]
          _ = 1 := mul_inv_cancel a)
      have ha_inv : a⁻¹ = a ^ 2 := inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ', show (2 + 1 : ℕ) = 3 from rfl, ← ha3, pow_orderOf_eq_one])
      have ha2_inv : (a ^ 2)⁻¹ = a := inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ, show (2 + 1 : ℕ) = 3 from rfl, ← ha3, pow_orderOf_eq_one])
      let S3 : Finset G := {1, a, a ^ 2}
      have hS3_card : S3.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_pair ha2_ne_a.symm).le)
      have hdiff : (Finset.univ \ S3).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega)
      rcases hdiff with ⟨b, hb⟩
      have hb_not : b ∉ S3 := (Finset.mem_sdiff.mp hb).2
      have hb1 : b ≠ 1 := fun h => hb_not (by simp [S3, h])
      have hba : b ≠ a := fun h => hb_not (by simp [S3, h])
      have hba2 : b ≠ a ^ 2 := fun h => hb_not (by simp [S3, h])
      have hfree : ¬ HasNonemptyProductOneSubseq (a ::ₘ a ::ₘ b ::ₘ 0) := by
        rintro ⟨x, hxle, hxne, L, hLcoe, hLprod⟩
        have hx_le : (L : Multiset G) ≤ a ::ₘ a ::ₘ b ::ₘ 0 := hLcoe ▸ hxle
        have hLne : L ≠ [] := fun hnil => hxne (by rw [← hLcoe, hnil, Multiset.coe_nil])
        have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
        have hlen_le : L.length ≤ 3 := by
          simpa [Multiset.coe_card] using Multiset.card_le_card hx_le
        have hmem : ∀ z ∈ L, z = a ∨ z = b := fun z hz => by
          have hzm : z ∈ a ::ₘ a ::ₘ b ::ₘ (0 : Multiset G) :=
            Multiset.mem_of_le hx_le (Multiset.mem_coe.mpr hz)
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzm
          rcases hzm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hcnt_b : L.count b ≤ 1 := by
          have hle := Multiset.le_iff_count.mp hx_le b
          simpa [Multiset.coe_count, hba] using hle
        rcases (by omega : L.length = 1 ∨ L.length = 2 ∨ L.length = 3) with h1 | h2 | h3
        · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
          rw [List.prod_singleton] at hLprod
          rcases hmem z List.mem_cons_self with hz | hz
          · rw [hz] at hLprod; exact ha1 hLprod
          · rw [hz] at hLprod; exact hb1 hLprod
        · obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.mp h2
          rw [List.prod_cons, List.prod_singleton] at hLprod
          rcases hmem z₁ (by simp) with hz1 | hz1 <;>
          rcases hmem z₂ (by simp) with hz2 | hz2 <;>
          rw [hz1, hz2] at hLprod
          · exact ha2 (by simpa [sq] using hLprod)
          · exact hba2 (by rw [eq_inv_of_mul_eq_one_right hLprod, ha_inv])
          · exact hba2 (by rw [eq_inv_of_mul_eq_one_left hLprod, ha_inv])
          · rw [hz1, hz2] at hcnt_b
            simp at hcnt_b
        · have heq : (L : Multiset G) = ([a, a, b] : List G) := by
            apply Multiset.eq_of_le_of_card_le hx_le
            simp [Multiset.coe_card, h3]
          have hperm : L.Perm [a, a, b] := Multiset.coe_eq_coe.mp heq
          have hcb : L.count b = 1 := by
            rw [hperm.count_eq]
            simp [hba.symm]
          obtain ⟨z₁, z₂, z₃, rfl⟩ := List.length_eq_three.mp h3
          rw [List.prod_cons, List.prod_cons, List.prod_singleton] at hLprod
          rcases hmem z₁ (by simp) with hz1 | hz1 <;>
          rcases hmem z₂ (by simp) with hz2 | hz2 <;>
          rcases hmem z₃ (by simp) with hz3 | hz3 <;>
          rw [hz1, hz2, hz3] at hLprod hcb
          · simp [hba.symm] at hcb
          · exact hba (by
              have h1' : a ^ 2 * b = 1 := by simpa [sq, mul_assoc] using hLprod
              rw [eq_inv_of_mul_eq_one_right h1', ha2_inv])
          · exact hba (by
              have h1' : a * b * a = 1 := by simpa [mul_assoc] using hLprod
              have hb' : b = a⁻¹ * a⁻¹ := by
                calc b = a⁻¹ * (a * b * a) * a⁻¹ := by group
                  _ = a⁻¹ * 1 * a⁻¹ := by rw [h1']
                  _ = a⁻¹ * a⁻¹ := by simp
              rw [hb', ha_inv, ← sq, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add,
                ← ha3, pow_orderOf_eq_one, one_mul, pow_one])
          · simp [hba.symm] at hcb
          · exact hba (by
              have h1' : b * a ^ 2 = 1 := by simpa [sq, mul_assoc] using hLprod
              rw [eq_inv_of_mul_eq_one_left h1', ha2_inv])
          · simp [hba.symm] at hcb
          · simp [hba.symm] at hcb
          · simp at hcb
      simpa using le_smallDavenport_of_exists hfree
    · push Not at hord3
      have hsq1 : ∀ g : G, g ^ 2 = 1 := fun g => by
        have hpos : 0 < orderOf g := orderOf_pos g
        have hle3 : orderOf g ≤ 3 := by
          have := hord4 g
          omega
        have hne3 : orderOf g ≠ 3 := hord3 g
        have hdvd2 : orderOf g ∣ 2 := by
          rcases (by omega : orderOf g = 1 ∨ orderOf g = 2) with h | h <;> simp [h]
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hinv : ∀ g : G, g⁻¹ = g := fun g =>
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq1 g)
      have hcomm : ∀ x y : G, x * y = y * x := fun x y => by
        calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hinv y, hinv x]
      have hprod_perm : ∀ {L₁ L₂ : List G}, L₁.Perm L₂ → L₁.prod = L₂.prod := by
        intro L₁ L₂ hp
        induction hp with
        | nil => rfl
        | cons _ _ ih => simp [ih]
        | swap x y l => simp [List.prod_cons, ← mul_assoc, hcomm x y]
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have hdiff1 : (Finset.univ \ ({1} : Finset G)).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_singleton]
        omega)
      rcases hdiff1 with ⟨a, ha⟩
      have ha1 : a ≠ 1 := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr h)
      have hdiff2 : (Finset.univ \ ({1, a} : Finset G)).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair ha1.symm]
        omega)
      rcases hdiff2 with ⟨b, hb⟩
      have hb_not : b ∉ ({1, a} : Finset G) := (Finset.mem_sdiff.mp hb).2
      have hb1 : b ≠ 1 := fun h => hb_not (by simp [h])
      have hba : b ≠ a := fun h => hb_not (by simp [h])
      let S4 : Finset G := {1, a, b, a * b}
      have hS4_card : S4.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            (Finset.card_insert_le _ _))))
      have hdiff3 : (Finset.univ \ S4).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega)
      rcases hdiff3 with ⟨c, hc⟩
      have hc_not : c ∉ S4 := (Finset.mem_sdiff.mp hc).2
      have hc1 : c ≠ 1 := fun h => hc_not (by simp [S4, h])
      have hca : c ≠ a := fun h => hc_not (by simp [S4, h])
      have hcb : c ≠ b := fun h => hc_not (by simp [S4, h])
      have hcab : c ≠ a * b := fun h => hc_not (by simp [S4, h])
      have hfree : ¬ HasNonemptyProductOneSubseq (a ::ₘ b ::ₘ c ::ₘ 0) := by
        rintro ⟨x, hxle, hxne, L, hLcoe, hLprod⟩
        have hx_le : (L : Multiset G) ≤ a ::ₘ b ::ₘ c ::ₘ 0 := hLcoe ▸ hxle
        have hLne : L ≠ [] := fun hnil => hxne (by rw [← hLcoe, hnil, Multiset.coe_nil])
        have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
        have hlen_le : L.length ≤ 3 := by
          simpa [Multiset.coe_card] using Multiset.card_le_card hx_le
        have hnd : L.Nodup := by
          rw [← Multiset.coe_nodup]
          refine Multiset.nodup_of_le hx_le ?_
          simp [hba.symm, hca.symm, hcb.symm]
        have hmem : ∀ z ∈ L, z = a ∨ z = b ∨ z = c := fun z hz => by
          have hzm : z ∈ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset G) :=
            Multiset.mem_of_le hx_le (Multiset.mem_coe.mpr hz)
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hzm
          exact hzm
        rcases (by omega : L.length = 1 ∨ L.length = 2 ∨ L.length = 3) with h1 | h2 | h3
        · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
          rw [List.prod_singleton] at hLprod
          rcases hmem z List.mem_cons_self with rfl | rfl | rfl
          · exact ha1 hLprod
          · exact hb1 hLprod
          · exact hc1 hLprod
        · obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.mp h2
          have hne : z₁ ≠ z₂ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
          rw [List.prod_cons, List.prod_singleton] at hLprod
          exact hne (by rw [eq_inv_of_mul_eq_one_right hLprod, hinv])
        · have heq : (L : Multiset G) = ([a, b, c] : List G) := by
            apply Multiset.eq_of_le_of_card_le hx_le
            simp [Multiset.coe_card, h3]
          have hperm : L.Perm [a, b, c] := Multiset.coe_eq_coe.mp heq
          have hprod_abc : a * (b * c) = 1 := by
            have := hprod_perm hperm
            rw [hLprod] at this
            simpa using this.symm
          exact hcab (by
            have : (a * b) * c = 1 := by simpa [mul_assoc] using hprod_abc
            rw [eq_inv_of_mul_eq_one_right this, hinv])
      simpa using le_smallDavenport_of_exists hfree

/-- If `S : Multiset G` has cardinality `s(G) + |G| - 1` and maximum multiplicity at most `2`,
then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcard5 : Fintype.card G ≤ 5
  · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
  · have hcard6 : 6 ≤ Fintype.card G := by omega
    have hd2 : 2 ≤ smallDavenport G := two_le_smallDavenport_of_six_le_card G hcard6
    have hs : S.card = Fintype.card G + smallDavenport G := by
      rw [hlen, sConst_eq_smallDavenport_add_one]
      omega
    obtain ⟨S', hS'le, hS'card⟩ := multiset_exists_le_of_le_card S (k := Fintype.card G + 2) (by omega)
    have hcnt' : ∀ g : G, S'.count g ≤ 2 := fun g =>
      (Multiset.le_iff_count.mp hS'le g).trans (hcnt g)
    obtain ⟨T, hTS', hTcard, L, hLT, hLprod⟩ :=
      exists_len_card_prod_eq_of_max_count_le_two S' hS'card hcnt' 1
    exact ⟨T, hTS'.trans hS'le, hTcard, L, hLT, hLprod⟩

/-- If `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and the set `A₃` of multiplicity-`3`
elements satisfies `|A₃| + 1 ≤ d(G)`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (h3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card + 1 ≤ smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcard5 : Fintype.card G ≤ 5
  · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
  · have hcard6 : 6 ≤ Fintype.card G := by omega
    have hd2 : 2 ≤ smallDavenport G := two_le_smallDavenport_of_six_le_card G hcard6
    have hs : S.card = Fintype.card G + smallDavenport G := by
      rw [hlen, sConst_eq_smallDavenport_add_one]
      omega
    let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
    have hA₃_le : A₃.val ≤ S := by
      rw [Multiset.le_iff_count]
      intro g
      by_cases hg : S.count g = 3
      · have hm : g ∈ A₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
        rw [finset_val_count_of_mem A₃ hm, hg]
        decide
      · have hm : g ∉ A₃ := fun h => hg (Finset.mem_filter.mp h).2
        rw [finset_val_count_of_notMem A₃ hm]
        exact Nat.zero_le _
    let S' := S - A₃.val
    have hS'le : S' ≤ S := Multiset.sub_le_self S A₃.val
    have hS'card : S'.card = Fintype.card G + smallDavenport G - A₃.card := by
      rw [Multiset.card_sub hA₃_le, hs, Finset.card_def]
    have hcnt' : ∀ g : G, S'.count g ≤ 2 := fun g => by
      rw [Multiset.count_sub]
      by_cases hg : S.count g = 3
      · have hm : g ∈ A₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
        rw [finset_val_count_of_mem A₃ hm, hg]
      · have := hcnt g
        omega
    by_cases hA3_lt : A₃.card + 2 ≤ smallDavenport G
    · obtain ⟨S'', hS''le, hS''card⟩ := multiset_exists_le_of_le_card S' (k := Fintype.card G + 2) (by omega)
      have hcnt'' : ∀ g : G, S''.count g ≤ 2 := fun g =>
        (Multiset.le_iff_count.mp hS''le g).trans (hcnt' g)
      obtain ⟨T, hTS'', hTcard, L, hLT, hLprod⟩ :=
        exists_len_card_prod_eq_of_max_count_le_two S'' hS''card hcnt'' 1
      exact ⟨T, hTS''.trans (hS''le.trans hS'le), hTcard, L, hLT, hLprod⟩
    · have hA3_eq : A₃.card + 1 = smallDavenport G := by change A₃.card + 1 ≤ smallDavenport G at h3; omega
      have hA3_pos : 0 < A₃.card := by omega
      obtain ⟨c, hcA₃⟩ := Finset.card_pos.mp hA3_pos
      have hc_cnt : S.count c = 3 := (Finset.mem_filter.mp hcA₃).2
      have hS'c_le : S' + {c} ≤ S := by
        rw [Multiset.le_iff_count]
        intro g
        rw [Multiset.count_add]
        by_cases hgc : g = c
        · subst hgc
          rw [Multiset.count_singleton_self, Multiset.count_sub, finset_val_count_of_mem A₃ hcA₃, hc_cnt]
        · rw [(Multiset.count_eq_zero (s := {c})).mpr (by simp [hgc]), add_zero]
          exact Multiset.le_iff_count.mp hS'le g
      have hS'card_eq : S'.card = Fintype.card G + 1 := by omega
      let A₁ : Finset G := S'.toFinset
      let A₂ : Finset G := Finset.univ.filter (fun x : G => S'.count x = 2)
      have hsplit : A₁.val + A₂.val = S' := sum_split_toFinset_filter_two S' hcnt'
      have hcard_sum : A₁.card + A₂.card = Fintype.card G + 1 := by
        have h1 := congrArg Multiset.card hsplit
        rw [Multiset.card_add, ← Finset.card_def, ← Finset.card_def, hS'card_eq] at h1
        exact h1
      have hA₁_le : A₁.card ≤ Fintype.card G := Finset.card_le_univ A₁
      have hA₂_sub : A₂ ⊆ A₁ := fun x hx => by
        have h2 : S'.count x = 2 := (Finset.mem_filter.mp hx).2
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hA₂_pos : 1 ≤ A₂.card := by omega
      have hA₁_ge4 : 4 ≤ A₁.card := by
        have := Finset.card_le_card hA₂_sub
        omega
      have hA₁_not_d3 : ¬ IsD3Triple A₁ := fun hd => by
        have := d3Triple_card_eq_three hd
        omega
      let P₁ := distinctProdSet (A₁.card - 1) A₁
      have hP₁_ge : A₁.card ≤ P₁.card := card_distinctProdSet_pred_ge A₁ (by omega) hA₁_not_d3
      by_cases hA₂_d3 : IsD3Triple A₂
      · have hA₂_card : A₂.card = 3 := d3Triple_card_eq_three hA₂_d3
        let Q₂ := distinctProdSet 3 A₂
        have hQ₂_card : Q₂.card = 3 := distinct_three_of_d3Triple_card hA₂_d3
        let Q₂' := Q₂.image (·⁻¹)
        have hQ₂'_card : Q₂'.card = 3 := by
          rw [Finset.card_image_of_injective _ inv_injective, hQ₂_card]
        have hinter_ne : (P₁ ∩ Q₂').Nonempty := by
          rw [← Finset.card_pos]
          have hub : (P₁ ∪ Q₂').card ≤ Fintype.card G := Finset.card_le_univ _
          have hsum := Finset.card_union_add_card_inter P₁ Q₂'
          omega
        rcases hinter_ne with ⟨p₁, hp₁_mem⟩
        rw [Finset.mem_inter] at hp₁_mem
        rcases Finset.mem_image.mp hp₁_mem.2 with ⟨q₂, hq₂Q₂, hp₁_eq⟩
        rcases mem_distinctProdSet.mp hp₁_mem.1 with ⟨L₁, hL₁nd, hL₁A, hL₁len, rfl⟩
        rcases mem_distinctProdSet.mp hq₂Q₂ with ⟨L₂, hL₂nd, hL₂A, hL₂len, rfl⟩
        refine ⟨((L₁ ++ L₂ : List G) : Multiset G), ?_, ?_, L₁ ++ L₂, rfl, ?_⟩
        · have hleS' : ((L₁ ++ L₂ : List G) : Multiset G) ≤ S' := by
            rw [← Multiset.coe_add, ← hsplit]
            exact add_le_add (nodup_list_le_finset_val hL₁nd hL₁A) (nodup_list_le_finset_val hL₂nd hL₂A)
          exact hleS'.trans hS'le
        · rw [Multiset.coe_card, List.length_append, hL₁len, hL₂len]
          omega
        · rw [List.prod_append, ← hp₁_eq, inv_mul_cancel]
      · let P₂ := distinctProdSet (A₂.card - 1) A₂
        have hP₂_ge : A₂.card ≤ P₂.card := card_distinctProdSet_pred_ge A₂ hA₂_pos hA₂_d3
        let P₂' := P₂.image (fun y => c⁻¹ * y⁻¹)
        have hP₂'_card : P₂'.card = P₂.card :=
          Finset.card_image_of_injective P₂ (fun y₁ y₂ heq => inv_inj.mp (mul_left_cancel heq))
        have hinter_ne : (P₁ ∩ P₂').Nonempty := by
          rw [← Finset.card_pos]
          have hub : (P₁ ∪ P₂').card ≤ Fintype.card G := Finset.card_le_univ _
          have hsum := Finset.card_union_add_card_inter P₁ P₂'
          rw [hP₂'_card] at hsum
          omega
        rcases hinter_ne with ⟨p₁, hp₁_mem⟩
        rw [Finset.mem_inter] at hp₁_mem
        rcases Finset.mem_image.mp hp₁_mem.2 with ⟨p₂, hp₂P₂, hp₁_eq⟩
        rcases mem_distinctProdSet.mp hp₁_mem.1 with ⟨L₁, hL₁nd, hL₁A, hL₁len, rfl⟩
        rcases mem_distinctProdSet.mp hp₂P₂ with ⟨L₂, hL₂nd, hL₂A, hL₂len, rfl⟩
        refine ⟨((L₁ ++ L₂ ++ [c] : List G) : Multiset G), ?_, ?_, L₁ ++ L₂ ++ [c], rfl, ?_⟩
        · have hleS' : ((L₁ ++ L₂ ++ [c] : List G) : Multiset G) ≤ S' + {c} := by
            rw [← Multiset.coe_add, ← Multiset.coe_add, show ([c] : Multiset G) = {c} from rfl, ← hsplit]
            exact add_le_add
              (add_le_add (nodup_list_le_finset_val hL₁nd hL₁A) (nodup_list_le_finset_val hL₂nd hL₂A)) le_rfl
          exact hleS'.trans hS'c_le
        · rw [Multiset.coe_card, List.length_append, List.length_append, List.length_singleton,
            hL₁len, hL₂len]
          omega
        · rw [List.prod_append, List.prod_append, List.prod_singleton, ← hp₁_eq]
          group

/-- If `|G| < 2 * d(G)`, `|S| = s(G) + |G| - 1`, and `∀ g, S.count g ≤ 3`, then
`|A₃| + 1 ≤ d(G)` and `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_two_mul_d_gt {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hd : Fintype.card G < 2 * smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hs : S.card = Fintype.card G + smallDavenport G := by
    rw [hlen, sConst_eq_smallDavenport_add_one]
    omega
  let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
  have hsum_count : ∑ g : G, S.count g = S.card := multiset_sum_count_univ S
  have h3_le : 3 * A₃.card ≤ S.card := by
    have hsub : A₃.card * 3 ≤ ∑ g ∈ A₃, S.count g := by
      have h1 : ∑ _ ∈ A₃, 3 ≤ ∑ g ∈ A₃, S.count g :=
        Finset.sum_le_sum fun g hg => by rw [(Finset.mem_filter.mp hg).2]
      simpa [Finset.sum_const, smul_eq_mul] using h1
    have hle_univ : ∑ g ∈ A₃, S.count g ≤ ∑ g : G, S.count g :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [hsum_count] at hle_univ
    omega
  have h3 : A₃.card + 1 ≤ smallDavenport G := by omega
  exact gao_of_max_count_le_three_of_card_three_le S hlen hcnt h3

/-- If `|G| = 2 * d(G)`, `|S| = s(G) + |G| - 1`, and `d(G) ≤ |A₃|`, then `|A₃| = d(G)`,
every element of `G` has multiplicity `3` or `0` in `S`, and `S = 3 • A₃.val`. -/
theorem exact_count_three_of_card_eq_two_mul_d {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcard2d : Fintype.card G = 2 * smallDavenport G)
    (hA3_ge : smallDavenport G ≤ (Finset.univ.filter (fun g : G => S.count g = 3)).card) :
    let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
    A₃.card = smallDavenport G ∧
    (∀ g : G, S.count g = 3 ∨ S.count g = 0) ∧
    S = 3 • A₃.val := by
  intro A₃
  change smallDavenport G ≤ A₃.card at hA3_ge
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hs : S.card = 3 * smallDavenport G := by
    rw [hlen, sConst_eq_smallDavenport_add_one]
    omega
  have hsplit : ∑ g ∈ A₃, S.count g + ∑ g ∈ A₃ᶜ, S.count g = S.card := by
    rw [Finset.sum_add_sum_compl, multiset_sum_count_univ S]
  have hsum_A3 : ∑ g ∈ A₃, S.count g = 3 * A₃.card := by
    have h1 : ∑ g ∈ A₃, S.count g = ∑ _ ∈ A₃, 3 :=
      Finset.sum_congr rfl fun g hg => (Finset.mem_filter.mp hg).2
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hA3_eq : A₃.card = smallDavenport G := by omega
  have hcompl_zero : ∑ g ∈ A₃ᶜ, S.count g = 0 := by omega
  have hzero : ∀ g ∈ A₃ᶜ, S.count g = 0 := fun g hg =>
    (Finset.sum_eq_zero_iff.mp hcompl_zero) g hg
  have h3_or_0 : ∀ g : G, S.count g = 3 ∨ S.count g = 0 := by
    intro g
    by_cases hg : g ∈ A₃
    · exact Or.inl (Finset.mem_filter.mp hg).2
    · exact Or.inr (hzero g (Finset.mem_compl.mpr hg))
  refine ⟨hA3_eq, h3_or_0, Multiset.ext.mpr fun g => ?_⟩
  rw [Multiset.count_nsmul]
  by_cases hg : g ∈ A₃
  · rw [finset_val_count_of_mem A₃ hg, (Finset.mem_filter.mp hg).2, mul_one]
  · rw [finset_val_count_of_notMem A₃ hg, mul_zero]
    exact hzero g (Finset.mem_compl.mpr hg)

/-- When `|G| = 2 * d(G)`, `|S| = s(G) + |G| - 1`, and `∀ g, S.count g ≤ 3`, either `S` has a
length-`|G|` product-one submultiset or `S = 3 • A₃.val` with `A₃.card = d(G)`. -/
theorem gao_or_exact_three_of_max_count_le_three_of_card_eq_two_mul_d {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] (S : Multiset G)
    (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hcard2d : Fintype.card G = 2 * smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S ∨
      (let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
       A₃.card = smallDavenport G ∧
       (∀ g : G, S.count g = 3 ∨ S.count g = 0) ∧
       S = 3 • A₃.val) := by
  let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
  by_cases hlt : A₃.card + 1 ≤ smallDavenport G
  · exact Or.inl (gao_of_max_count_le_three_of_card_three_le S hlen hcnt hlt)
  · exact Or.inr (exact_count_three_of_card_eq_two_mul_d S hlen hcard2d
      (by omega : smallDavenport G ≤ A₃.card))

private lemma exists_nodup_list_of_le_card {α : Type*} [DecidableEq α] (A : Finset α)
    {r : ℕ} (hr : r ≤ A.card) :
    ∃ L : List α, L.Nodup ∧ (∀ x ∈ L, x ∈ A) ∧ L.length = r := by
  refine ⟨A.toList.take r, A.nodup_toList.take, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_toList.mp (List.mem_of_mem_take hx)
  · rw [List.length_take, Finset.length_toList, Nat.min_eq_left hr]

private lemma sum_split_layers_three {α : Type*} [Fintype α] [DecidableEq α]
    (S : Multiset α) (hcnt : ∀ x : α, S.count x ≤ 3) :
    let A₁ : Finset α := S.toFinset
    let A₂ : Finset α := Finset.univ.filter (fun x : α => 2 ≤ S.count x)
    let A₃ : Finset α := Finset.univ.filter (fun x : α => S.count x = 3)
    A₁.val + A₂.val + A₃.val = S ∧ A₃ ⊆ A₂ ∧ A₂ ⊆ A₁ := by
  intro A₁ A₂ A₃
  refine ⟨Multiset.ext.mpr fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Multiset.count_add, Multiset.count_add]
    have hcx := hcnt x
    rcases (by omega : S.count x = 0 ∨ S.count x = 1 ∨ S.count x = 2 ∨ S.count x = 3) with
      h0 | h1 | h2 | h3
    · have hm1 : x ∉ A₁ := by simp [A₁, Multiset.mem_toFinset, ← Multiset.count_pos, h0]
      have hm2 : x ∉ A₂ := by simp [A₂, h0]
      have hm3 : x ∉ A₃ := by simp [A₃, h0]
      rw [finset_val_count_of_notMem _ hm1, finset_val_count_of_notMem _ hm2,
        finset_val_count_of_notMem _ hm3, h0]
    · have hm1 : x ∈ A₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hm2 : x ∉ A₂ := by simp [A₂, h1]
      have hm3 : x ∉ A₃ := by simp [A₃, h1]
      rw [finset_val_count_of_mem _ hm1, finset_val_count_of_notMem _ hm2,
        finset_val_count_of_notMem _ hm3, h1]
    · have hm1 : x ∈ A₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hm2 : x ∈ A₂ := by simp [A₂, h2]
      have hm3 : x ∉ A₃ := by simp [A₃, h2]
      rw [finset_val_count_of_mem _ hm1, finset_val_count_of_mem _ hm2,
        finset_val_count_of_notMem _ hm3, h2]
    · have hm1 : x ∈ A₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hm2 : x ∈ A₂ := by simp [A₂, h3]
      have hm3 : x ∈ A₃ := by simp [A₃, h3]
      rw [finset_val_count_of_mem _ hm1, finset_val_count_of_mem _ hm2,
        finset_val_count_of_mem _ hm3, h3]
  · simp only [A₃, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  · simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))

private lemma hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one {G : Type*} [Group G]
    [DecidableEq G] {S : Multiset G} {A₁ A₂ A₃ : Finset G}
    (hsplit : A₁.val + A₂.val + A₃.val ≤ S)
    {r₁ r₂ : ℕ} {p₁ p₂ : G}
    (hp₁ : p₁ ∈ distinctProdSet r₁ A₁) (hp₂ : p₂ ∈ distinctProdSet r₂ A₂)
    {L₃ : List G} (hL₃nd : L₃.Nodup) (hL₃A : ∀ x ∈ L₃, x ∈ A₃)
    (hprod : p₁ * p₂ * L₃.prod = 1) :
    HasLenProductOneSubseq (r₁ + r₂ + L₃.length) S := by
  rcases mem_distinctProdSet.mp hp₁ with ⟨L₁, hL₁nd, hL₁A, hL₁len, rfl⟩
  rcases mem_distinctProdSet.mp hp₂ with ⟨L₂, hL₂nd, hL₂A, hL₂len, rfl⟩
  refine ⟨((L₁ ++ L₂ ++ L₃ : List G) : Multiset G), ?_, ?_, L₁ ++ L₂ ++ L₃, rfl, ?_⟩
  · have hsub : ((L₁ ++ L₂ ++ L₃ : List G) : Multiset G) ≤ A₁.val + A₂.val + A₃.val := by
      rw [← Multiset.coe_add, ← Multiset.coe_add]
      exact add_le_add
        (add_le_add (nodup_list_le_finset_val hL₁nd hL₁A) (nodup_list_le_finset_val hL₂nd hL₂A))
        (nodup_list_le_finset_val hL₃nd hL₃A)
    exact hsub.trans hsplit
  · rw [Multiset.coe_card, List.length_append, List.length_append, hL₁len, hL₂len]
  · simpa [List.prod_append, mul_assoc] using hprod

private lemma exists_mul_eq_of_subset_card_add_gt {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {P Q C : Finset G} (g : G)
    (hP : P ⊆ C) (hQ : ∀ q ∈ Q, g * q⁻¹ ∈ C) (hcard : C.card < P.card + Q.card) :
    ∃ p ∈ P, ∃ q ∈ Q, p * q = g := by
  let Q' := Q.image (fun q => g * q⁻¹)
  have hQ'_card : Q'.card = Q.card :=
    Finset.card_image_of_injective Q (fun q₁ q₂ heq => inv_inj.mp (mul_left_cancel heq))
  have hQ'_sub : Q' ⊆ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact hQ q hq
  have hinter : (P ∩ Q').Nonempty := by
    rw [← Finset.card_pos]
    have hub : (P ∪ Q').card ≤ C.card := Finset.card_le_card (Finset.union_subset hP hQ'_sub)
    have hsum := Finset.card_union_add_card_inter P Q'
    omega
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  rcases Finset.mem_image.mp hp.2 with ⟨q, hq, hp_eq⟩
  refine ⟨p, hp.1, q, hq, ?_⟩
  calc p * q = (g * q⁻¹) * q := by rw [hp_eq]
    _ = g := by group

private lemma exists_mul_eq_of_card_add_gt {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {P Q : Finset G} (g : G) (hcard : Fintype.card G < P.card + Q.card) :
    ∃ p ∈ P, ∃ q ∈ Q, p * q = g :=
  exists_mul_eq_of_subset_card_add_gt g (Finset.subset_univ _) (fun _ _ => Finset.mem_univ _)
    (by rw [Finset.card_univ]; exact hcard)

private lemma index_two_mul_mem_of_notMem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : 2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G) :
    ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H := by
  intro x y hx hy
  let H_fin : Finset G := Finset.univ.filter (· ∈ H)
  change 2 * H_fin.card = Fintype.card G at hH
  let S₁ : Finset G := H_fin.image (x⁻¹ * ·)
  have hS₁_sub : S₁ ⊆ H_finᶜ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
    have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
    rw [Finset.mem_compl, Finset.mem_filter, not_and]
    intro _ hwH
    exact hx (by simpa [mul_inv_cancel_right] using H.mul_mem hhH (H.inv_mem hwH))
  have hS₁_card : S₁.card = H_fin.card :=
    Finset.card_image_of_injective H_fin (fun a b h => mul_left_cancel h)
  have hHc_card : H_finᶜ.card = H_fin.card := by
    rw [Finset.card_compl]
    omega
  have hS₁_eq : S₁ = H_finᶜ :=
    Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
  have hyc : y ∈ S₁ := by
    rw [hS₁_eq]
    exact Finset.mem_compl.mpr (by rw [Finset.mem_filter, not_and]; exact fun _ => hy)
  rcases Finset.mem_image.mp hyc with ⟨h, hh, hxy⟩
  have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
  have heq : x * y = h := by
    calc x * y = x * (x⁻¹ * h) := by rw [← hxy]
      _ = h := by group
  rwa [heq]

private lemma index_two_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : 2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G) :
    H.Normal := by
  have hmul : ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H :=
    fun hx hy => index_two_mul_mem_of_notMem H hH hx hy
  constructor
  intro n hn g
  by_cases hg : g ∈ H
  · exact H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
  · have hgn : g * n ∉ H := fun hmem =>
      hg (by simpa using H.mul_mem hmem (H.inv_mem hn))
    have hginv : g⁻¹ ∉ H := fun hmem => hg (by simpa using H.inv_mem hmem)
    exact hmul hgn hginv

private lemma index_two_list_prod_mem_of_mem {G : Type*} [Group G] (H : Subgroup G) :
    ∀ L : List G, (∀ x ∈ L, x ∈ H) → L.prod ∈ H
  | [], _ => H.one_mem
  | a :: rest, h =>
    H.mul_mem (h a List.mem_cons_self)
      (index_two_list_prod_mem_of_mem H rest (fun x hx => h x (List.mem_cons_of_mem a hx)))

private lemma index_two_list_prod_mem_iff_even {G : Type*} [Group G] {H : Subgroup G}
    (hmul : ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H) :
    ∀ L : List G, (∀ x ∈ L, x ∉ H) → (L.prod ∈ H ↔ L.length % 2 = 0)
  | [], _ => by simp [H.one_mem]
  | [a], h => by
    have ha : a ∉ H := h a List.mem_cons_self
    simp [ha]
  | a :: b :: rest, h => by
    have ha : a ∉ H := h a List.mem_cons_self
    have hb : b ∉ H := h b (List.mem_cons_of_mem a List.mem_cons_self)
    have hab : a * b ∈ H := hmul ha hb
    have ih := index_two_list_prod_mem_iff_even hmul rest
      (fun x hx => h x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    have hprod : (a :: b :: rest).prod ∈ H ↔ rest.prod ∈ H := by
      simp only [List.prod_cons, ← mul_assoc]
      exact Subgroup.mul_mem_cancel_left H hab
    rw [hprod, ih]
    simp only [List.length_cons]
    omega

/-- **Small-Doubling Classification for `distinctProdSet 2 A`**:
If `3 ≤ A.card` and `(distinctProdSet 2 A).card < A.card`, then `A` is a right coset `H * a₀`
of a subgroup `H ≤ G` of cardinality `A.card`. -/
theorem isRightCoset_of_card_distinctProdSet_two_lt {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {A : Finset G} (h3 : 3 ≤ A.card)
    (hlt : (distinctProdSet 2 A).card < A.card) :
    ∃ (H : Subgroup G) (a₀ : G),
      letI := Classical.decPred (· ∈ H)
      a₀ ∈ A ∧
      (Finset.univ.filter (· ∈ H)).card = A.card ∧
      (∀ x : G, x ∈ A ↔ x * a₀⁻¹ ∈ H) := by
  classical
  let Q := distinctProdSet 2 A
  change Q.card < A.card at hlt
  have hleft_sub : ∀ a ∈ A, (A.erase a).image (a * ·) ⊆ Q := by
    intro a ha w hw
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    exact mem_distinctProdSet.mpr
      ⟨[a, b], by simp [hne], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
        rfl, by simp⟩
  have hright_sub : ∀ a ∈ A, (A.erase a).image (· * a) ⊆ Q := by
    intro a ha w hw
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    exact mem_distinctProdSet.mpr
      ⟨[b, a], by simp [hne], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
        rfl, by simp⟩
  have hQ_ge : A.card - 1 ≤ Q.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    calc A.card - 1 = (A.erase a).card := (Finset.card_erase_of_mem ha).symm
      _ = ((A.erase a).image (a * ·)).card :=
          (Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h)).symm
      _ ≤ Q.card := Finset.card_le_card (hleft_sub a ha)
  have hQ_card : Q.card = A.card - 1 := by omega
  have hleft_eq : ∀ a ∈ A, (A.erase a).image (a * ·) = Q := fun a ha => by
    refine Finset.eq_of_subset_of_card_le (hleft_sub a ha) ?_
    rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h),
      Finset.card_erase_of_mem ha, hQ_card]
  have hright_eq : ∀ a ∈ A, (A.erase a).image (· * a) = Q := fun a ha => by
    refine Finset.eq_of_subset_of_card_le (hright_sub a ha) ?_
    rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h),
      Finset.card_erase_of_mem ha, hQ_card]
  let H : Subgroup G :=
    { carrier := { g : G | ∀ x ∈ A, g * x ∈ A }
      one_mem' := fun x hx => by simpa using hx
      mul_mem' := fun ha hb x hx => by simpa [mul_assoc] using ha _ (hb x hx)
      inv_mem' := by
        intro g hg y hy
        have himg_sub : A.image (g * ·) ⊆ A := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          exact hg x hx
        have himg_eq : A.image (g * ·) = A := Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)])
        rw [← himg_eq] at hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, hgx⟩
        have heq : g⁻¹ * y = x := by
          calc g⁻¹ * y = g⁻¹ * (g * x) := by rw [← hgx]
            _ = x := by group
        rwa [heq] }
  let := Classical.decPred (· ∈ H)
  have hquot_mem : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₂ * q₁⁻¹ ∈ H := by
    intro q₁ hq₁ q₂ hq₂ x hx
    rw [← hleft_eq x hx] at hq₁
    rcases Finset.mem_image.mp hq₁ with ⟨y, hy_er, rfl⟩
    have hyA : y ∈ A := Finset.mem_of_mem_erase hy_er
    rw [← hright_eq y hyA] at hq₂
    rcases Finset.mem_image.mp hq₂ with ⟨z, hz_er, rfl⟩
    have hzA : z ∈ A := Finset.mem_of_mem_erase hz_er
    have heq : (z * y) * (x * y)⁻¹ * x = z := by group
    rwa [heq]
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  let H_fin : Finset G := Finset.univ.filter (· ∈ H)
  have hQ_to_H : Q.image (· * q₁⁻¹) ⊆ H_fin := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨q₂, hq₂, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquot_mem q₁ hq₁ q₂ hq₂⟩
  have hH_ge : A.card - 1 ≤ H_fin.card := by
    calc A.card - 1 = Q.card := hQ_card.symm
      _ = (Q.image (· * q₁⁻¹)).card :=
          (Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h)).symm
      _ ≤ H_fin.card := Finset.card_le_card hQ_to_H
  have hH_to_A : H_fin.image (· * a₀) ⊆ A := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
    exact (Finset.mem_filter.mp hh).2 a₀ ha₀
  have hH_le : H_fin.card ≤ A.card := by
    calc H_fin.card = (H_fin.image (· * a₀)).card :=
          (Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h)).symm
      _ ≤ A.card := Finset.card_le_card hH_to_A
  have hH_card : H_fin.card = A.card := by
    by_contra hne
    have hH_eq_sub : H_fin.card = A.card - 1 := by omega
    have himg_lt : (H_fin.image (· * a₀)).card < A.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h)]
      omega
    have hex_b : (A \ H_fin.image (· * a₀)).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hH_to_A]
      omega)
    rcases hex_b with ⟨b, hb⟩
    have hbA : b ∈ A := (Finset.mem_sdiff.mp hb).1
    have hb_not : b ∉ H_fin.image (· * a₀) := (Finset.mem_sdiff.mp hb).2
    have hHb_to_A : H_fin.image (· * b) ⊆ A := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
      exact (Finset.mem_filter.mp hh).2 b hbA
    have hdisj : Disjoint (H_fin.image (· * a₀)) (H_fin.image (· * b)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨h₂, hh₂, heq⟩
      have hh₁H : h₁ ∈ H := (Finset.mem_filter.mp hh₁).2
      have hh₂H : h₂ ∈ H := (Finset.mem_filter.mp hh₂).2
      apply hb_not
      refine Finset.mem_image.mpr ⟨h₂⁻¹ * h₁, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, H.mul_mem (H.inv_mem hh₂H) hh₁H⟩, ?_⟩
      calc (h₂⁻¹ * h₁) * a₀ = h₂⁻¹ * (h₁ * a₀) := by group
        _ = h₂⁻¹ * (h₂ * b) := by rw [heq]
        _ = b := by group
    have hsum_le : (H_fin.image (· * a₀)).card + (H_fin.image (· * b)).card ≤ A.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hH_to_A hHb_to_A)
    rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h),
      Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)] at hsum_le
    omega
  have hH_eq_A : H_fin.image (· * a₀) = A := Finset.eq_of_subset_of_card_le hH_to_A
    (by rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h), hH_card])
  refine ⟨H, a₀, ha₀, hH_card, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [← hH_eq_A] at hx
    rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
    simpa [mul_inv_cancel_right] using (Finset.mem_filter.mp hh).2
  · have hmem : x * a₀⁻¹ ∈ H_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    simpa [mul_inv_cancel_right] using hH_to_A (Finset.mem_image.mpr ⟨x * a₀⁻¹, hmem, rfl⟩)

/-- If `|G| = 2 * k` with `3 ≤ k` and `A : Finset G` has cardinality `k`, then `3 • A.val`
contains a length-`|G|` product-one submultiset. -/
theorem gao_of_exact_three_half_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (hcard : Fintype.card G = 2 * k)
    (A : Finset G) (hAcard : A.card = k) :
    HasLenProductOneSubseq (Fintype.card G) (3 • A.val) := by
  have hsplit3 : A.val + A.val + A.val ≤ 3 • A.val := by
    have heq : A.val + A.val + A.val = 3 • A.val := by
      simp [succ_nsmul, add_assoc]
    exact heq.le
  by_cases hd3 : IsD3Triple A
  · rcases hd3 with ⟨a, h, hh1, hh3, hconj, rfl⟩
    have hne1 : h ≠ h ^ 2 := fun heq => hh1 (by
      calc h = h * h * h⁻¹ := by group
        _ = h ^ 2 * h⁻¹ := by rw [sq]
        _ = h * h⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel h)
    have hne2 : (1 : G) ≠ h ^ 2 := fun heq => hh1 (by
      calc h = h ^ 3 * (h ^ 2)⁻¹ := by group
        _ = 1 := by rw [hh3, ← heq, inv_one, mul_one])
    have hd1 : a ≠ a * h := fun heq => hh1 (mul_left_cancel (a := a) (by simpa using heq.symm))
    have hd2 : a ≠ a * h ^ 2 := fun heq => hne2 (mul_left_cancel (a := a) (by simpa using heq.symm))
    have hd3' : a * h ≠ a * h ^ 2 := fun heq => hne1 (mul_left_cancel heq)
    have hA3 : ({a, a * h, a * h ^ 2} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]), Finset.card_pair hd3']
    have hk3 : k = 3 := by omega
    have hG6 : Fintype.card G = 6 := by omega
    let H3 : Finset G := {1, h, h ^ 2}
    have hH3_card : H3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hh1.symm, hne2]), Finset.card_pair hne1]
    have ha_not_H3 : a ∉ H3 := by
      intro haH
      have hcomm : a⁻¹ * h * a = h := by
        simp only [H3, Finset.mem_insert, Finset.mem_singleton] at haH
        rcases haH with rfl | rfl | rfl <;> group
      rw [hconj] at hcomm
      exact hne2 (by
        calc (1 : G) = h * h⁻¹ := (mul_inv_cancel h).symm
          _ = h * h := by rw [hcomm]
          _ = h ^ 2 := (sq h).symm)
    have hdisj : Disjoint H3 {a, a * h, a * h ^ 2} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [H3, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      apply ha_not_H3
      simp only [H3, Finset.mem_insert, Finset.mem_singleton]
      rcases hx1 with hx1 | hx1 | hx1 <;> rcases hx2 with heq | heq | heq <;> rw [hx1] at heq
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr (by
          calc a = (a * h) * h ^ 2 * (h ^ 3)⁻¹ := by group
            _ = 1 * h ^ 2 * 1⁻¹ := by rw [← heq, hh3]
            _ = h ^ 2 := by simp))
      · exact Or.inr (Or.inl (by
          calc a = (a * h ^ 2) * h * (h ^ 3)⁻¹ := by group
            _ = 1 * h * 1⁻¹ := by rw [← heq, hh3]
            _ = h := by simp))
      · exact Or.inr (Or.inl heq.symm)
      · exact Or.inl (mul_right_cancel (b := h) (by simpa using heq.symm))
      · exact Or.inr (Or.inr (by
          calc a = (a * h ^ 2) * h * (h ^ 3)⁻¹ := by group
            _ = h * h * 1⁻¹ := by rw [← heq, hh3]
            _ = h ^ 2 := by simp [sq]))
      · exact Or.inr (Or.inr heq.symm)
      · exact Or.inr (Or.inl (by
          calc a = (a * h) * h ^ 2 * (h ^ 3)⁻¹ := by group
            _ = h ^ 2 * h ^ 2 * 1⁻¹ := by rw [← heq, hh3]
            _ = h ^ 3 * h := by group
            _ = h := by rw [hh3, one_mul]))
      · exact Or.inl (mul_right_cancel (b := h ^ 2) (by simpa using heq.symm))
    have hunion : H3 ∪ {a, a * h, a * h ^ 2} = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hH3_card, hA3, hG6]
    have ha2_not_A : a ^ 2 ∉ ({a, a * h, a * h ^ 2} : Finset G) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      apply ha_not_H3
      simp only [H3, Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with heq | heq | heq
      · exact Or.inl (mul_left_cancel (a := a) (by simpa [sq] using heq))
      · exact Or.inr (Or.inl (mul_left_cancel (a := a) (by simpa [sq] using heq)))
      · exact Or.inr (Or.inr (mul_left_cancel (a := a) (by simpa [sq] using heq)))
    have ha2_in_H3 : a ^ 2 ∈ H3 := by
      have hu : a ^ 2 ∈ H3 ∪ {a, a * h, a * h ^ 2} := by
        rw [hunion]
        exact Finset.mem_univ _
      exact (Finset.mem_union.mp hu).resolve_right ha2_not_A
    have ha2_eq1 : a ^ 2 = 1 := by
      simp only [H3, Finset.mem_insert, Finset.mem_singleton] at ha2_in_H3
      rcases ha2_in_H3 with h1 | h2 | h3
      · exact h1
      · exfalso
        have hfix : a⁻¹ * h * a = h := by
          calc a⁻¹ * h * a = a⁻¹ * a ^ 2 * a := by rw [h2]
            _ = a ^ 2 := by group
            _ = h := h2
        rw [hconj] at hfix
        exact hne2 (by
          calc (1 : G) = h * h⁻¹ := (mul_inv_cancel h).symm
            _ = h * h := by rw [hfix]
            _ = h ^ 2 := (sq h).symm)
      · exfalso
        have hconj2 : a⁻¹ * h ^ 2 * a = h := by
          calc a⁻¹ * h ^ 2 * a = (a⁻¹ * h * a) * (a⁻¹ * h * a) := by rw [sq]; group
            _ = h⁻¹ * h⁻¹ := by rw [hconj]
            _ = h ^ 3 * (h⁻¹ * h⁻¹) := by rw [hh3, one_mul]
            _ = h := by group
        have hfix : a⁻¹ * h ^ 2 * a = h ^ 2 := by
          calc a⁻¹ * h ^ 2 * a = a⁻¹ * a ^ 2 * a := by rw [h3]
            _ = a ^ 2 := by group
            _ = h ^ 2 := h3
        exact hne1 (hconj2.symm.trans hfix)
    let L : List G := [a, a, a * h, a * h, a * h ^ 2, a * h ^ 2]
    refine ⟨(L : Multiset G), ?_, ?_, L, rfl, ?_⟩
    · rw [Multiset.le_iff_count]
      intro m
      rw [Multiset.coe_count, Multiset.count_nsmul]
      have hcntL : L.count m ≤ 2 := by
        simp only [L, List.count_cons, List.count_nil, beq_iff_eq]
        by_cases hma : m = a <;> by_cases hmh : m = a * h <;> by_cases hmh2 : m = a * h ^ 2
        · exact absurd (hma.symm.trans hmh) hd1
        · exact absurd (hma.symm.trans hmh) hd1
        · exact absurd (hma.symm.trans hmh2) hd2
        · subst hma; simp [hd1.symm, hd2.symm]
        · exact absurd (hmh.symm.trans hmh2) hd3'
        · subst hmh; simp [hd1, hd3'.symm]
        · subst hmh2; simp [hd2, hd3']
        · simp [Ne.symm hma, Ne.symm hmh, Ne.symm hmh2]
      by_cases hmA : m ∈ ({a, a * h, a * h ^ 2} : Finset G)
      · rw [finset_val_count_of_mem _ hmA, mul_one]
        omega
      · have h0 : L.count m = 0 := List.count_eq_zero.mpr fun hmL => by
          apply hmA
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmL
          rcases hmL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        omega
    · simp [L, hG6]
    · have hah : (a * h) * (a * h) = 1 := by
        calc (a * h) * (a * h) = a * (a * (a⁻¹ * h * a)) * h := by group
          _ = a ^ 2 * h⁻¹ * h := by rw [hconj, sq]; group
          _ = 1 := by rw [ha2_eq1, one_mul, inv_mul_cancel]
      have hah2 : (a * h ^ 2) * (a * h ^ 2) = 1 := by
        calc (a * h ^ 2) * (a * h ^ 2) = a ^ 2 * (a⁻¹ * h * a) * (a⁻¹ * h * a) * h ^ 2 := by
              rw [sq]; group
          _ = 1 * h⁻¹ * h⁻¹ * h ^ 2 := by rw [ha2_eq1, hconj]
          _ = 1 := by rw [sq]; group
      calc L.prod = (a * a) * ((a * h) * (a * h)) * ((a * h ^ 2) * (a * h ^ 2)) := by
            simp only [L, List.prod_cons, List.prod_nil]
            group
        _ = 1 := by rw [← sq, ha2_eq1, hah, hah2]; simp
  · let P := distinctProdSet (k - 1) A
    have hP_ge : k ≤ P.card := by
      simpa [P, hAcard] using card_distinctProdSet_pred_ge A (by omega) hd3
    by_cases hP_gt : k + 1 ≤ P.card
    · obtain ⟨L₀, hL₀nd, hL₀A, hL₀len⟩ := exists_nodup_list_of_le_card A (by omega : 2 ≤ A.card)
      obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ := exists_mul_eq_of_card_add_gt (L₀.prod)⁻¹
        (by omega : Fintype.card G < P.card + P.card)
      have hprod : p₁ * p₂ * L₀.prod = 1 := by
        rw [hmul, inv_mul_cancel]
      have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit3 hp₁ hp₂ hL₀nd hL₀A hprod
      rwa [show (k - 1) + (k - 1) + L₀.length = Fintype.card G by omega] at hres
    · have hP_card : P.card = k := by omega
      let PP : Finset G := (P ×ˢ P).image (fun q => q.1 * q.2)
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hPP_ge : k ≤ PP.card := by
        have hsub : P.image (p₀ * ·) ⊆ PP := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨(p₀, x), Finset.mem_product.mpr ⟨hp₀, hx⟩, rfl⟩
        calc k = P.card := hP_card.symm
          _ = (P.image (p₀ * ·)).card :=
              (Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)).symm
          _ ≤ PP.card := Finset.card_le_card hsub
      by_cases hPP_gt : k + 1 ≤ PP.card
      · let Q := distinctProdSet 2 A
        by_cases hQ_ge : k ≤ Q.card
        · obtain ⟨pp, hpp, q, hq, hmul⟩ := exists_mul_eq_of_card_add_gt (1 : G)
            (by omega : Fintype.card G < PP.card + Q.card)
          rcases Finset.mem_image.mp hpp with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
          rw [Finset.mem_product] at hp₁₂
          rcases mem_distinctProdSet.mp hq with ⟨L₀, hL₀nd, hL₀A, hL₀len, rfl⟩
          have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit3
            hp₁₂.1 hp₁₂.2 hL₀nd hL₀A hmul
          rwa [show (k - 1) + (k - 1) + L₀.length = Fintype.card G by omega] at hres
        · obtain ⟨H, a₀, _, hH_card, hH_iff⟩ :=
            isRightCoset_of_card_distinctProdSet_two_lt (by omega : 3 ≤ A.card) (by omega : Q.card < A.card)
          let := Classical.decPred (· ∈ H)
          rw [hAcard] at hH_card
          have hH_two : 2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G := by omega
          have hHm : ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H :=
            fun hx hy => index_two_mul_mem_of_notMem H hH_two hx hy
          let H_fin : Finset G := Finset.univ.filter (· ∈ H)
          have hP_parity : ∀ p ∈ P, p ∈ H ∨ (∀ p' ∈ P, p' ∉ H) := by
            by_cases ha₀H : a₀ ∈ H
            · have hAH : ∀ x ∈ A, x ∈ H := fun x hx => by
                have hxa := (hH_iff x).mp hx
                simpa using H.mul_mem hxa ha₀H
              intro p hp
              left
              rcases mem_distinctProdSet.mp hp with ⟨L, _, hLA, _, rfl⟩
              exact index_two_list_prod_mem_of_mem H L (fun x hx => hAH x (hLA x hx))
            · have hAHc : ∀ x ∈ A, x ∉ H := fun x hx hxH => by
                have hxa := (hH_iff x).mp hx
                exact ha₀H (by simpa using H.mul_mem (H.inv_mem hxa) hxH)
              intro p hp
              by_cases hev : (k - 1) % 2 = 0
              · left
                rcases mem_distinctProdSet.mp hp with ⟨L, _, hLA, hLlen, rfl⟩
                exact (index_two_list_prod_mem_iff_even hHm L (fun x hx => hAHc x (hLA x hx))).mpr
                  (by rw [hLlen]; exact hev)
              · right
                intro p' hp' hp'H
                rcases mem_distinctProdSet.mp hp' with ⟨L', _, hL'A, hL'len, rfl⟩
                have hL'ev := (index_two_list_prod_mem_iff_even hHm L'
                  (fun x hx => hAHc x (hL'A x hx))).mp hp'H
                rw [hL'len] at hL'ev
                exact hev hL'ev
          have hPP_sub : PP ⊆ H_fin := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
            rw [Finset.mem_product] at hp₁₂
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hP_parity p₁ hp₁₂.1 with hp₁H | hPall_not
            · rcases hP_parity p₂ hp₁₂.2 with hp₂H | hPall_not
              · exact H.mul_mem hp₁H hp₂H
              · exact False.elim (hPall_not p₁ hp₁₂.1 hp₁H)
            · exact hHm (hPall_not p₁ hp₁₂.1) (hPall_not p₂ hp₁₂.2)
          have hPP_le : PP.card ≤ k := by
            calc PP.card ≤ H_fin.card := Finset.card_le_card hPP_sub
              _ = k := hH_card
          omega
      · have hPP_card : PP.card = k := by omega
        have hP_left : ∀ p ∈ P, P.image (p * ·) = PP := fun p hp => by
          have hsub : P.image (p * ·) ⊆ PP := fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
            exact Finset.mem_image.mpr ⟨(p, x), Finset.mem_product.mpr ⟨hp, hx⟩, rfl⟩
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h), hP_card, hPP_card]
        let H : Subgroup G :=
          { carrier := { g : G | ∀ x ∈ P, g * x ∈ P }
            one_mem' := fun x hx => by simpa using hx
            mul_mem' := fun ha hb x hx => by simpa [mul_assoc] using ha _ (hb x hx)
            inv_mem' := by
              intro g hg y hy
              have himg_sub : P.image (g * ·) ⊆ P := fun w hw => by
                rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
                exact hg x hx
              have himg_eq : P.image (g * ·) = P := Finset.eq_of_subset_of_card_le himg_sub
                (by rw [Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)])
              rw [← himg_eq] at hy
              rcases Finset.mem_image.mp hy with ⟨x, hx, hgx⟩
              have heq : g⁻¹ * y = x := by
                calc g⁻¹ * y = g⁻¹ * (g * x) := by rw [← hgx]
                  _ = x := by group
              rwa [heq] }
        let := Classical.decPred (· ∈ H)
        let H_fin : Finset G := Finset.univ.filter (· ∈ H)
        have hP_to_H : P.image (p₀⁻¹ * ·) ⊆ H_fin := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
          have hpx : p * x ∈ P.image (p * ·) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
          rw [hP_left p hp, ← hP_left p₀ hp₀] at hpx
          rcases Finset.mem_image.mp hpx with ⟨y, hy, hpy⟩
          have heq : (p₀⁻¹ * p) * x = y := by
            calc (p₀⁻¹ * p) * x = p₀⁻¹ * (p * x) := by group
              _ = p₀⁻¹ * (p₀ * y) := by rw [← hpy]
              _ = y := by group
          rwa [heq]
        have hH_to_P : H_fin.image (· * p₀) ⊆ P := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
          exact (Finset.mem_filter.mp hh).2 p₀ hp₀
        have hH_card : H_fin.card = k := by
          have hle1 : k ≤ H_fin.card := by
            calc k = P.card := hP_card.symm
              _ = (P.image (p₀⁻¹ * ·)).card :=
                  (Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)).symm
              _ ≤ H_fin.card := Finset.card_le_card hP_to_H
          have hle2 : H_fin.card ≤ k := by
            calc H_fin.card = (H_fin.image (· * p₀)).card :=
                  (Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h)).symm
              _ ≤ P.card := Finset.card_le_card hH_to_P
              _ = k := hP_card
          omega
        have hP_to_H_left : P.image (· * p₀⁻¹) ⊆ H_fin := by
          have himg_eq : H_fin.image (· * p₀) = P := Finset.eq_of_subset_of_card_le hH_to_P
            (by rw [Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h), hH_card, hP_card])
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
          rw [← himg_eq] at hp
          rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
          simpa [mul_inv_cancel_right] using hh
        have hP_mem_H : ∀ p ∈ P, p * p₀⁻¹ ∈ H := fun p hp =>
          (Finset.mem_filter.mp (hP_to_H_left (Finset.mem_image.mpr ⟨p, hp, rfl⟩))).2
        have hH_two : 2 * H_fin.card = Fintype.card G := by omega
        have hHm : ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H :=
          fun hx hy => index_two_mul_mem_of_notMem H hH_two hx hy
        have hHn := index_two_normal H hH_two
        have hPP_eq_H : PP = H_fin := by
          refine Finset.eq_of_subset_of_card_le ?_ (by omega)
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
          rw [Finset.mem_product] at hp₁₂
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hh₁ : p₁ * p₀⁻¹ ∈ H := hP_mem_H p₁ hp₁₂.1
          have hh₂ : p₂ * p₀⁻¹ ∈ H := hP_mem_H p₂ hp₁₂.2
          have hconj_h₂ : p₀ * (p₂ * p₀⁻¹) * p₀⁻¹ ∈ H := hHn.conj_mem _ hh₂ p₀
          have hp₀_sq : p₀ * p₀ ∈ H := by
            by_cases hp₀H : p₀ ∈ H
            · exact H.mul_mem hp₀H hp₀H
            · exact hHm hp₀H hp₀H
          have heq : p₁ * p₂ = (p₁ * p₀⁻¹) * (p₀ * (p₂ * p₀⁻¹) * p₀⁻¹) * (p₀ * p₀) := by group
          rw [heq]
          exact H.mul_mem (H.mul_mem hh₁ hconj_h₂) hp₀_sq
        have hA_coset : (∀ x ∈ A, x ∈ H) ∨ (∀ x ∈ A, x ∉ H) := by
          by_contra hmix
          push Not at hmix
          rcases hmix with ⟨⟨a, haA, ha_not⟩, ⟨b, hbA, hbH⟩⟩
          have hab : a ≠ b := fun heq => ha_not (heq ▸ hbH)
          let A' := (A.erase a).erase b
          have hb_er : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA⟩
          have hA'_card : A'.card = k - 2 := by
            dsimp [A']
            rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haA, hAcard]
            omega
          obtain ⟨L₀, hL₀nd, hL₀A', hL₀len⟩ := exists_nodup_list_of_le_card A' hA'_card.ge
          have ha_not_L₀ : a ∉ L₀ := fun hm =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hL₀A' a hm))).1 rfl
          have hb_not_L₀ : b ∉ L₀ := fun hm => (Finset.mem_erase.mp (hL₀A' b hm)).1 rfl
          have hL₀A : ∀ x ∈ L₀, x ∈ A := fun x hx =>
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hL₀A' x hx))
          have hpa : L₀.prod * a ∈ P := mem_distinctProdSet.mpr
            ⟨L₀ ++ [a], List.nodup_append.mpr ⟨hL₀nd, List.nodup_singleton a,
              fun x hx y hy => by simp at hy; subst hy; exact fun heq => ha_not_L₀ (heq ▸ hx)⟩,
              fun x hx => by
                rcases List.mem_append.mp hx with hm | hm
                · exact hL₀A x hm
                · simp at hm; subst hm; exact haA,
              by simp [hL₀len]; omega, by simp⟩
          have hpb : L₀.prod * b ∈ P := mem_distinctProdSet.mpr
            ⟨L₀ ++ [b], List.nodup_append.mpr ⟨hL₀nd, List.nodup_singleton b,
              fun x hx y hy => by simp at hy; subst hy; exact fun heq => hb_not_L₀ (heq ▸ hx)⟩,
              fun x hx => by
                rcases List.mem_append.mp hx with hm | hm
                · exact hL₀A x hm
                · simp at hm; subst hm; exact hbA,
              by simp [hL₀len]; omega, by simp⟩
          have hpaH := hP_mem_H _ hpa
          have hpbH := hP_mem_H _ hpb
          have hdiff_H : (L₀.prod * a * p₀⁻¹)⁻¹ * (L₀.prod * b * p₀⁻¹) ∈ H :=
            H.mul_mem (H.inv_mem hpaH) hpbH
          have hdiff_eq : (L₀.prod * a * p₀⁻¹)⁻¹ * (L₀.prod * b * p₀⁻¹) =
              p₀ * (a⁻¹ * b) * p₀⁻¹ := by group
          rw [hdiff_eq] at hdiff_H
          have habH : a⁻¹ * b ∈ H := by
            have h1 := hHn.conj_mem _ hdiff_H p₀⁻¹
            simpa [mul_assoc] using h1
          exact ha_not (by simpa using H.mul_mem hbH (H.inv_mem habH))
        obtain ⟨L₀, hL₀nd, hL₀A, hL₀len⟩ := exists_nodup_list_of_le_card A (by omega : 2 ≤ A.card)
        obtain ⟨x, y, hL₀eq⟩ := List.length_eq_two.mp hL₀len
        have hxA : x ∈ A := hL₀A x (by simp [hL₀eq])
        have hyA : y ∈ A := hL₀A y (by simp [hL₀eq])
        have hxyH : (L₀.prod)⁻¹ ∈ H := H.inv_mem (by
          rw [hL₀eq, List.prod_cons, List.prod_singleton]
          rcases hA_coset with hAH | hAHc
          · exact H.mul_mem (hAH x hxA) (hAH y hyA)
          · exact hHm (hAHc x hxA) (hAHc y hyA))
        have hxy_PP : (L₀.prod)⁻¹ ∈ PP := by
          rw [hPP_eq_H]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyH⟩
        rcases Finset.mem_image.mp hxy_PP with ⟨⟨p₁, p₂⟩, hp₁₂, hmul⟩
        rw [Finset.mem_product] at hp₁₂
        have hprod : p₁ * p₂ * L₀.prod = 1 := by
          rw [hmul, inv_mul_cancel]
        have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit3
          hp₁₂.1 hp₁₂.2 hL₀nd hL₀A hprod
        rwa [show (k - 1) + (k - 1) + L₀.length = Fintype.card G by omega] at hres

/-- If `|G| = 2 * d(G)`, `|S| = s(G) + |G| - 1`, and `∀ g, S.count g ≤ 3`, then `S` contains a
length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_eq_two_mul_d {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G)
    (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hcard2d : Fintype.card G = 2 * smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcard5 : Fintype.card G ≤ 5
  · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
  · have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G (by omega)
    rcases gao_or_exact_three_of_max_count_le_three_of_card_eq_two_mul_d S hlen hcnt hcard2d with
      hwin | ⟨hA3_card, _, hSeq⟩
    · exact hwin
    · rw [hSeq]
      exact gao_of_exact_three_half_card hd3 hcard2d _ hA3_card

/-- If `|G| ≤ 2 * d(G)`, `|S| = s(G) + |G| - 1`, and `∀ g, S.count g ≤ 3`, then `S` contains a
length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_le_two_mul_d {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G)
    (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hle : Fintype.card G ≤ 2 * smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact gao_of_max_count_le_three_of_two_mul_d_gt S hlen hcnt hlt
  · exact gao_of_max_count_le_three_of_card_eq_two_mul_d S hlen hcnt heq

/-- If `H ≤ G` has index `2`, `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and `S` is supported
entirely in `H` or entirely in `G \ H`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_subset_index_two_coset {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : 2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G)
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hcoset : (∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H)) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcard5 : Fintype.card G ≤ 5
  · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
  · by_cases hle2d : Fintype.card G ≤ 2 * smallDavenport G
    · exact gao_of_max_count_le_three_of_card_le_two_mul_d S hlen hcnt hle2d
    · have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G (by omega)
      have hgt2d : 2 * smallDavenport G < Fintype.card G := by omega
      let H_fin : Finset G := Finset.univ.filter (· ∈ H)
      change 2 * H_fin.card = Fintype.card G at hH
      have hk4 : 4 ≤ H_fin.card := by omega
      let A₁ : Finset G := S.toFinset
      let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
      let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
      obtain ⟨hsplit, hA32, hA21⟩ := sum_split_layers_three S hcnt
      have hcard_sum : A₁.card + A₂.card + A₃.card = 2 * H_fin.card + smallDavenport G := by
        have hc := congrArg Multiset.card hsplit
        rw [Multiset.card_add, Multiset.card_add, ← Finset.card_def, ← Finset.card_def,
          ← Finset.card_def, hlen, sConst_eq_smallDavenport_add_one] at hc
        change A₁.card + A₂.card + A₃.card = smallDavenport G + 1 + Fintype.card G - 1 at hc
        have hpos : 0 < Fintype.card G := Fintype.card_pos
        omega
      have hA₁_le : A₁.card ≤ H_fin.card := by
        rcases hcoset with hH_all | hHc_all
        · exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, hH_all x (Multiset.mem_toFinset.mp hx)⟩
        · have hsub : A₁ ⊆ H_finᶜ := fun x hx => Finset.mem_compl.mpr (by
            rw [Finset.mem_filter, not_and]
            exact fun _ => hHc_all x (Multiset.mem_toFinset.mp hx))
          have hc := Finset.card_le_card hsub
          rw [Finset.card_compl] at hc
          omega
      have hA₂_le_A₁ : A₂.card ≤ A₁.card := Finset.card_le_card hA21
      have hA₃_le_A₂ : A₃.card ≤ A₂.card := Finset.card_le_card hA32
      have hA₃_ge_d : smallDavenport G ≤ A₃.card := by omega
      have hA₁₂_ge : H_fin.card + smallDavenport G ≤ A₁.card + A₂.card := by omega
      have hA₁_ge4 : 4 ≤ A₁.card := by omega
      have hA₂_ge3 : 3 ≤ A₂.card := by omega
      have hA₁_not_d3 : ¬ IsD3Triple A₁ := fun hd => by
        have := d3Triple_card_eq_three hd
        omega
      let P₁ := distinctProdSet (A₁.card - 1) A₁
      let P₂ := distinctProdSet (A₂.card - 1) A₂
      have hP₁_ge : A₁.card ≤ P₁.card := card_distinctProdSet_pred_ge A₁ (by omega) hA₁_not_d3
      have hP₂_ge : A₂.card - 1 ≤ P₂.card := card_distinctProdSet_pred_ge_sub_one A₂ (by omega)
      have hPsum_gt : H_fin.card < P₁.card + P₂.card := by omega
      let r := A₃.card - smallDavenport G + 2
      have hr_le : r ≤ A₃.card := by omega
      obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ hr_le
      have hlen_sum : (A₁.card - 1) + (A₂.card - 1) + r = 2 * H_fin.card := by omega
      have hHm : ∀ {x y : G}, x ∉ H → y ∉ H → x * y ∈ H :=
        fun hx hy => index_two_mul_mem_of_notMem H hH hx hy
      have hlist_parity : ∀ (B : Finset G) (hBA : B ⊆ A₁) (m : ℕ),
          ∀ L : List G, (∀ x ∈ L, x ∈ B) → L.length = m →
          (L.prod ∈ H ↔ (∀ x ∈ S, x ∈ H) ∨ m % 2 = 0) := by
        intro B hBA m L hLB hLlen
        rcases hcoset with hHall | hHc_all
        · refine iff_of_true ?_ (Or.inl hHall)
          exact index_two_list_prod_mem_of_mem H L fun x hx =>
            hHall x (Multiset.mem_toFinset.mp (hBA (hLB x hx)))
        · have hnot : ¬ ∀ x ∈ S, x ∈ H := by
            intro hbad
            obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
            have hx₀S := Multiset.mem_toFinset.mp hx₀
            exact hHc_all x₀ hx₀S (hbad x₀ hx₀S)
          simp only [hnot, false_or]
          rw [index_two_list_prod_mem_iff_even hHm L fun x hx =>
            hHc_all x (Multiset.mem_toFinset.mp (hBA (hLB x hx))), hLlen]
      have hL₃_H : L₃.prod ∈ H ↔ (∀ x ∈ S, x ∈ H) ∨ r % 2 = 0 :=
        hlist_parity A₃ (hA32.trans hA21) r L₃ hL₃A hL₃len
      by_cases hC₁_in : (∀ x ∈ S, x ∈ H) ∨ (A₁.card - 1) % 2 = 0
      · have hP₁_sub : P₁ ⊆ H_fin := by
          intro p₁ hp₁
          rcases mem_distinctProdSet.mp hp₁ with ⟨L₁, _, hL₁A, hL₁len, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hlist_parity A₁ Finset.Subset.rfl (A₁.card - 1) L₁ hL₁A hL₁len).mpr hC₁_in⟩
        have hP₂_to_H : ∀ p₂ ∈ P₂, (L₃.prod)⁻¹ * p₂⁻¹ ∈ H_fin := by
          intro p₂ hp₂
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases mem_distinctProdSet.mp hp₂ with ⟨L₂, _, hL₂A, hL₂len, rfl⟩
          have hL₂_H : L₂.prod ∈ H ↔ (∀ x ∈ S, x ∈ H) ∨ (A₂.card - 1) % 2 = 0 :=
            hlist_parity A₂ hA21 (A₂.card - 1) L₂ hL₂A hL₂len
          rcases hcoset with hHall | hHc_all
          · have h2 : L₂.prod ∈ H := hL₂_H.mpr (Or.inl hHall)
            have h3 : L₃.prod ∈ H := hL₃_H.mpr (Or.inl hHall)
            exact H.mul_mem (H.inv_mem h3) (H.inv_mem h2)
          · have hpar1 : (A₁.card - 1) % 2 = 0 := hC₁_in.resolve_left (by
              intro hbad
              obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
              have hx₀S := Multiset.mem_toFinset.mp hx₀
              exact hHc_all x₀ hx₀S (hbad x₀ hx₀S))
            by_cases hpar2 : (A₂.card - 1) % 2 = 0
            · have hpar3 : r % 2 = 0 := by omega
              have h2 : L₂.prod ∈ H := hL₂_H.mpr (Or.inr hpar2)
              have h3 : L₃.prod ∈ H := hL₃_H.mpr (Or.inr hpar3)
              exact H.mul_mem (H.inv_mem h3) (H.inv_mem h2)
            · have hpar3 : r % 2 ≠ 0 := by omega
              have h2 : L₂.prod ∉ H := fun hm => hpar2 (by
                rcases hL₂_H.mp hm with hbad | hok
                · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
                  exact False.elim (hHc_all x₀ (Multiset.mem_toFinset.mp hx₀)
                    (hbad x₀ (Multiset.mem_toFinset.mp hx₀)))
                · exact hok)
              have h3 : L₃.prod ∉ H := fun hm => hpar3 (by
                rcases hL₃_H.mp hm with hbad | hok
                · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
                  exact False.elim (hHc_all x₀ (Multiset.mem_toFinset.mp hx₀)
                    (hbad x₀ (Multiset.mem_toFinset.mp hx₀)))
                · exact hok)
              exact hHm (fun hm => h3 (by simpa using H.inv_mem hm))
                (fun hm => h2 (by simpa using H.inv_mem hm))
        obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ :=
          exists_mul_eq_of_subset_card_add_gt (L₃.prod)⁻¹ hP₁_sub hP₂_to_H hPsum_gt
        have hprod : p₁ * p₂ * L₃.prod = 1 := by
          rw [hmul, inv_mul_cancel]
        have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
          hp₁ hp₂ hL₃nd hL₃A hprod
        rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
      · have hnot_all : ¬ ∀ x ∈ S, x ∈ H := fun h => hC₁_in (Or.inl h)
        have hpar1 : (A₁.card - 1) % 2 ≠ 0 := fun h => hC₁_in (Or.inr h)
        have hP₁_sub : P₁ ⊆ H_finᶜ := by
          intro p₁ hp₁
          rw [Finset.mem_compl, Finset.mem_filter, not_and]
          intro _ hp₁H
          rcases mem_distinctProdSet.mp hp₁ with ⟨L₁, _, hL₁A, hL₁len, rfl⟩
          have h := (hlist_parity A₁ Finset.Subset.rfl (A₁.card - 1) L₁ hL₁A hL₁len).mp hp₁H
          rcases h with hbad | hok
          · exact hnot_all hbad
          · exact hpar1 hok
        have hP₂_to_Hc : ∀ p₂ ∈ P₂, (L₃.prod)⁻¹ * p₂⁻¹ ∈ H_finᶜ := by
          intro p₂ hp₂
          rw [Finset.mem_compl, Finset.mem_filter, not_and]
          intro _ hmem
          rcases mem_distinctProdSet.mp hp₂ with ⟨L₂, _, hL₂A, hL₂len, rfl⟩
          have hL₂_H : L₂.prod ∈ H ↔ (∀ x ∈ S, x ∈ H) ∨ (A₂.card - 1) % 2 = 0 :=
            hlist_parity A₂ hA21 (A₂.card - 1) L₂ hL₂A hL₂len
          have hpar23 : ((A₂.card - 1) % 2 = 0 ∧ r % 2 ≠ 0) ∨
              ((A₂.card - 1) % 2 ≠ 0 ∧ r % 2 = 0) := by omega
          rcases hpar23 with ⟨hp2, hp3⟩ | ⟨hp2, hp3⟩
          · have h2 : L₂.prod ∈ H := hL₂_H.mpr (Or.inr hp2)
            have h3 : L₃.prod ∉ H := fun hm => hp3 ((hL₃_H.mp hm).resolve_left hnot_all)
            exact h3 (by
              have hinv2 : L₂.prod ∈ H := h2
              simpa using H.inv_mem (H.mul_mem hmem hinv2))
          · have h2 : L₂.prod ∉ H := fun hm => hp2 ((hL₂_H.mp hm).resolve_left hnot_all)
            have h3 : L₃.prod ∈ H := hL₃_H.mpr (Or.inr hp3)
            exact h2 (by
              have hinv3 : L₃.prod ∈ H := h3
              simpa [mul_assoc] using H.inv_mem (H.mul_mem hinv3 hmem))
        have hHc_card : H_finᶜ.card = H_fin.card := by
          rw [Finset.card_compl]
          omega
        obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ :=
          exists_mul_eq_of_subset_card_add_gt (L₃.prod)⁻¹ hP₁_sub hP₂_to_Hc
            (by rw [hHc_card]; exact hPsum_gt)
        have hprod : p₁ * p₂ * L₃.prod = 1 := by
          rw [hmul, inv_mul_cancel]
        have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
          hp₁ hp₂ hL₃nd hL₃A hprod
        rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres

/-- Double counting pairs `(a, u) ∈ A × Π_{k-2}(A)` whose product avoids `Π_{k-1}(A)` forces
`|Π_{k-2}(A)| ≥ |A| + 1` when `|G| = |A| + m` (`3 ≤ m`, `m + 2 ≤ |A|`) and `|Π_{k-1}(A)| ≤ |A|`. -/
private theorem card_distinctProdSet_sub_two_gt {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A : Finset G} {m : ℕ} (hm : 3 ≤ m) (hkm : m + 2 ≤ A.card)
    (hG : Fintype.card G = A.card + m)
    (hP1 : (distinctProdSet (A.card - 1) A).card ≤ A.card) :
    A.card + 1 ≤ (distinctProdSet (A.card - 2) A).card := by
  by_contra hlt
  let k := A.card
  let P₁ := distinctProdSet (k - 1) A
  let P' := distinctProdSet (k - 2) A
  have hP'_le : P'.card ≤ k := not_lt.mp hlt
  change P₁.card ≤ k at hP1
  have hk5 : 5 ≤ k := by dsimp [k]; omega
  have hP₁_not_d3 : ¬ IsD3Triple A := fun hd => by
    have := d3Triple_card_eq_three hd
    omega
  have hP₁_ge : k ≤ P₁.card := card_distinctProdSet_pred_ge A (by omega) hP₁_not_d3
  have hP₁_eq : P₁.card = k := by omega
  let U : G → Finset G := fun a => distinctProdSet (k - 2) (A.erase a)
  have hU_sub : ∀ a ∈ A, U a ⊆ P' := fun a _ =>
    distinctProdSet_mono (Finset.erase_subset a A)
  have hU_ge : ∀ a ∈ A, k - 1 ≤ (U a).card := fun a ha => by
    have hcard_er : (A.erase a).card = k - 1 := Finset.card_erase_of_mem ha
    have hnot : ¬ IsD3Triple (A.erase a) := fun hd => by
      have := d3Triple_card_eq_three hd
      omega
    have hb := card_distinctProdSet_pred_ge (A.erase a) (by omega) hnot
    rwa [hcard_er, show k - 1 - 1 = k - 2 by omega] at hb
  have hU_mul : ∀ a ∈ A, ∀ u ∈ U a, a * u ∈ P₁ := fun a ha u hu => by
    rcases mem_distinctProdSet.mp hu with ⟨L, hLnd, hLA, hLlen, rfl⟩
    have ha_not : a ∉ L := fun hmem => (Finset.mem_erase.mp (hLA a hmem)).1 rfl
    exact mem_distinctProdSet.mpr ⟨a :: L, List.nodup_cons.mpr ⟨ha_not, hLnd⟩,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact ha
        · exact Finset.mem_of_mem_erase (hLA x hxm),
      by simp [hLlen]; omega, by simp⟩
  have hP'_ge : k - 1 ≤ P'.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact (hU_ge a ha).trans (Finset.card_le_card (hU_sub a ha))
  have hP₁c_pos : 0 < P₁ᶜ.card := by
    rw [Finset.card_compl, hG, hP₁_eq]
    omega
  by_cases hP'_eq : P'.card = k - 1
  · obtain ⟨g, hg⟩ := Finset.card_pos.mp hP₁c_pos
    have hg_not : g ∉ P₁ := Finset.mem_compl.mp hg
    have hcard_gt : Fintype.card G < A.card + P'.card := by
      rw [hG, hP'_eq]
      change k + m < k + (k - 1)
      omega
    obtain ⟨a, ha, u, hu, hmul⟩ := exists_mul_eq_of_card_add_gt g hcard_gt
    have hU_eq : U a = P' := Finset.eq_of_subset_of_card_le (hU_sub a ha) (by
      rw [hP'_eq]
      exact hU_ge a ha)
    rw [← hU_eq] at hu
    exact hg_not (hmul ▸ hU_mul a ha u hu)
  · have hP'_card : P'.card = k := by omega
    let E : Finset (G × G) := (A ×ˢ P').filter (fun q => q.1 * q.2 ∉ P₁)
    have hE_ub : E.card ≤ k := by
      have hsub : E ⊆ A.biUnion (fun a => (P' \ U a).image (fun u => (a, u))) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        refine Finset.mem_biUnion.mpr ⟨q.1, hq.1.1, Finset.mem_image.mpr ⟨q.2, ?_, rfl⟩⟩
        rw [Finset.mem_sdiff]
        exact ⟨hq.1.2, fun hmem => hq.2 (hU_mul q.1 hq.1.1 q.2 hmem)⟩
      calc E.card ≤ (A.biUnion (fun a => (P' \ U a).image (fun u => (a, u)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ a ∈ A, ((P' \ U a).image (fun u => (a, u))).card := Finset.card_biUnion_le
        _ ≤ ∑ a ∈ A, (P' \ U a).card := Finset.sum_le_sum fun a _ => Finset.card_image_le
        _ ≤ ∑ _ ∈ A, 1 := Finset.sum_le_sum fun a ha => by
            rw [Finset.card_sdiff_of_subset (hU_sub a ha), hP'_card]
            have := hU_ge a ha
            omega
        _ = k := by simp [k]
    let Fg : G → Finset (G × G) := fun g =>
      (A ∩ P'.image (fun u => g * u⁻¹)).image (fun a => (a, a⁻¹ * g))
    have hFg_ge : ∀ g : G, k - m ≤ (Fg g).card := fun g => by
      have hinj : Function.Injective (fun a : G => (a, a⁻¹ * g)) := fun a₁ a₂ h =>
        (Prod.ext_iff.mp h).1
      rw [Finset.card_image_of_injective _ hinj]
      have hub : (A ∪ P'.image (fun u => g * u⁻¹)).card ≤ Fintype.card G := Finset.card_le_univ _
      have hsum := Finset.card_union_add_card_inter A (P'.image (fun u => g * u⁻¹))
      have himg : (P'.image (fun u => g * u⁻¹)).card = P'.card :=
        Finset.card_image_of_injective _ (fun u₁ u₂ h => inv_inj.mp (mul_left_cancel h))
      omega
    have hFg_sub : P₁ᶜ.biUnion Fg ⊆ E := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨g, hg, hqF⟩
      rcases Finset.mem_image.mp hqF with ⟨a, ha_inter, rfl⟩
      rw [Finset.mem_inter] at ha_inter
      rcases Finset.mem_image.mp ha_inter.2 with ⟨u, hu, heq_u⟩
      have hu_eq : a⁻¹ * g = u := by
        calc a⁻¹ * g = (g * u⁻¹)⁻¹ * g := by rw [heq_u]
          _ = u := by group
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha_inter.1, hu_eq ▸ hu⟩, ?_⟩
      simpa [mul_inv_cancel_left] using Finset.mem_compl.mp hg
    have hFg_disj : ((P₁ᶜ : Finset G) : Set G).PairwiseDisjoint Fg := by
      intro g₁ _ g₂ _ hne
      change Disjoint (Fg g₁) (Fg g₂)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨a₂, _, hqeq⟩
      apply hne
      have h2 : a₂ * (a₂⁻¹ * g₂) = a₁ * (a₁⁻¹ * g₁) := congrArg (fun p : G × G => p.1 * p.2) hqeq
      simpa using h2.symm
    have hbi_eq : (P₁ᶜ.biUnion Fg).card = ∑ g ∈ P₁ᶜ, (Fg g).card :=
      Finset.card_biUnion hFg_disj
    have hP₁c_eq : P₁ᶜ.card = m := by
      rw [Finset.card_compl, hG, hP₁_eq]
      omega
    have hE_lb : m * (k - m) ≤ E.card := by
      calc m * (k - m) = ∑ _ ∈ P₁ᶜ, (k - m) := by simp [hP₁c_eq]
        _ ≤ ∑ g ∈ P₁ᶜ, (Fg g).card := Finset.sum_le_sum fun g _ => hFg_ge g
        _ = (P₁ᶜ.biUnion Fg).card := hbi_eq.symm
        _ ≤ E.card := Finset.card_le_card hFg_sub
    have hprod_le : m * (k - m) ≤ k := hE_lb.trans hE_ub
    have hsq_eq : m * (k - m) + m * m = m * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith

/-- If `|P₁| + |P₂| = |G|` and `PP = P₁ * P₂ ≠ univ`, any missed element places `PPᶜ` inside a
single left coset of the right stabilizer `K` of `P₂`, while `K` partitions `P₂` and `G`. -/
private theorem card_compl_mul_le_stabilizer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P₁ P₂ : Finset G) (hsum : P₁.card + P₂.card = Fintype.card G) (hpos : 0 < P₂.card) :
    let PP := (P₁ ×ˢ P₂).image (fun q => q.1 * q.2)
    PPᶜ.Nonempty →
    ∃ K : Subgroup G,
      letI := Classical.decPred (· ∈ K)
      PPᶜ.card ≤ (Finset.univ.filter (· ∈ K)).card ∧
      (Finset.univ.filter (· ∈ K)).card ∣ P₂.card ∧
      (Finset.univ.filter (· ∈ K)).card ∣ Fintype.card G := by
  intro PP hne
  let K : Subgroup G :=
    { carrier := { x : G | ∀ p ∈ P₂, p * x ∈ P₂ }
      one_mem' := fun p hp => by simpa using hp
      mul_mem' := fun hx hy p hp => by simpa [mul_assoc] using hy _ (hx p hp)
      inv_mem' := by
        intro x hx p hp
        have himg_sub : P₂.image (· * x) ⊆ P₂ := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
          exact hx q hq
        have himg_eq : P₂.image (· * x) = P₂ := Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ (fun a b h => mul_right_cancel h)])
        rw [← himg_eq] at hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, hqx⟩
        have heq : p * x⁻¹ = q := by
          calc p * x⁻¹ = (q * x) * x⁻¹ := by rw [hqx]
            _ = q := by group
        rwa [heq] }
  let := Classical.decPred (· ∈ K)
  let : Fintype K := Subtype.fintype (· ∈ K)
  let K_fin : Finset G := Finset.univ.filter (· ∈ K)
  have hK_dvd_G : K_fin.card ∣ Fintype.card G := by
    have hd := Subgroup.card_subgroup_dvd_card K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd
    have hKc : Fintype.card K = K_fin.card := by
      simpa [K_fin] using Fintype.card_subtype (· ∈ K)
    rwa [hKc] at hd
  have hK_dvd_inv : ∀ (n : ℕ) (S : Finset G), S.card = n →
      (∀ p ∈ S, ∀ x ∈ K, p * x ∈ S) → K_fin.card ∣ S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSc hS_inv
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        let C := K_fin.image (p * ·)
        have hC_sub : C ⊆ S := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          exact hS_inv p hp x (Finset.mem_filter.mp hx).2
        have hC_card : C.card = K_fin.card :=
          Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)
        have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨p * 1, Finset.mem_image.mpr
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, K.one_mem⟩, rfl⟩⟩
        have hSdiff_lt : (S \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hC_sub, hSc]
          have := Finset.card_le_card hC_sub
          omega
        have hSdiff_inv : ∀ q ∈ S \ C, ∀ x ∈ K, q * x ∈ S \ C := fun q hq x hx => by
          rw [Finset.mem_sdiff] at hq ⊢
          refine ⟨hS_inv q hq.1 x hx, fun hqC => hq.2 ?_⟩
          rcases Finset.mem_image.mp hqC with ⟨k, hk, hqk⟩
          have hkK : k ∈ K := (Finset.mem_filter.mp hk).2
          have hkx : k * x⁻¹ ∈ K_fin := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, K.mul_mem hkK (K.inv_mem hx)⟩
          have heq : p * (k * x⁻¹) = q := by
            calc p * (k * x⁻¹) = (p * k) * x⁻¹ := by group
              _ = (q * x) * x⁻¹ := by rw [hqk]
              _ = q := by group
          exact Finset.mem_image.mpr ⟨k * x⁻¹, hkx, heq⟩
        have hdvd_diff := ih (S \ C).card hSdiff_lt (S \ C) rfl hSdiff_inv
        have hsplit_card : S.card = C.card + (S \ C).card := by
          rw [Finset.card_sdiff_of_subset hC_sub]
          have := Finset.card_le_card hC_sub
          omega
        rw [hsplit_card, hC_card]
        exact Nat.dvd_add dvd_rfl hdvd_diff
  have hK_dvd_P₂ : K_fin.card ∣ P₂.card :=
    hK_dvd_inv P₂.card P₂ rfl (fun p hp x hx => hx p hp)
  rcases hne with ⟨g₀, hg₀⟩
  have hcompl_eq : ∀ g ∈ PPᶜ, P₂.image (fun p => g * p⁻¹) = P₁ᶜ := by
    intro g hg
    have hg_not : g ∉ PP := Finset.mem_compl.mp hg
    have hsub : P₂.image (fun p => g * p⁻¹) ⊆ P₁ᶜ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      rw [Finset.mem_compl]
      intro hwP₁
      apply hg_not
      refine Finset.mem_image.mpr ⟨(g * p⁻¹, p), Finset.mem_product.mpr ⟨hwP₁, hp⟩, ?_⟩
      group
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ (fun a b h => inv_inj.mp (mul_left_cancel h)),
      Finset.card_compl]
    omega
  have hto_K : PPᶜ.image (fun g => g⁻¹ * g₀) ⊆ K_fin := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
    have hm : g * p⁻¹ ∈ P₂.image (fun q => g * q⁻¹) := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [hcompl_eq g hg, ← hcompl_eq g₀ hg₀] at hm
    rcases Finset.mem_image.mp hm with ⟨q, hq, hqq⟩
    have heq : p * (g⁻¹ * g₀) = q := by
      calc p * (g⁻¹ * g₀) = (g * p⁻¹)⁻¹ * g₀ := by group
        _ = (g₀ * q⁻¹)⁻¹ * g₀ := by rw [← hqq]
        _ = q := by group
    rwa [heq]
  have hPPc_le : PPᶜ.card ≤ K_fin.card := by
    calc PPᶜ.card = (PPᶜ.image (fun g => g⁻¹ * g₀)).card :=
          (Finset.card_image_of_injective _ (fun a b h => inv_inj.mp (mul_right_cancel h))).symm
      _ ≤ K_fin.card := Finset.card_le_card hto_K
  exact ⟨K, hPPc_le, hK_dvd_P₂, hK_dvd_G⟩

/-- If `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, `|A₃| = d(G)`, and some element has
multiplicity `1` in `S`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_eq_d_of_exists_count_one {G : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card = smallDavenport G)
    (h1 : ∃ g : G, S.count g = 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hcard5 : Fintype.card G ≤ 5
  · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
  · by_cases hle2d : Fintype.card G ≤ 2 * smallDavenport G
    · exact gao_of_max_count_le_three_of_card_le_two_mul_d S hlen hcnt hle2d
    · have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G (by omega)
      have hgt2d : 2 * smallDavenport G < Fintype.card G := by omega
      let A₁ : Finset G := S.toFinset
      let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
      let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
      change A₃.card = smallDavenport G at hA3
      obtain ⟨hsplit, hA32, hA21⟩ := sum_split_layers_three S hcnt
      have hcard_sum : A₁.card + A₂.card = Fintype.card G := by
        have hc := congrArg Multiset.card hsplit
        rw [Multiset.card_add, Multiset.card_add, ← Finset.card_def, ← Finset.card_def,
          ← Finset.card_def, hlen, sConst_eq_smallDavenport_add_one] at hc
        change A₁.card + A₂.card + A₃.card = smallDavenport G + 1 + Fintype.card G - 1 at hc
        rw [hA3] at hc
        have hpos : 0 < Fintype.card G := Fintype.card_pos
        omega
      have hA₂_le_A₁ : A₂.card ≤ A₁.card := Finset.card_le_card hA21
      have hA₃_le_A₂ : A₃.card ≤ A₂.card := Finset.card_le_card hA32
      have hA₂_lt_A₁ : A₂.card < A₁.card := by
        rcases h1 with ⟨g₀, hg₀⟩
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA21, fun heq => ?_⟩)
        have hg₁ : g₀ ∈ A₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
        rw [← heq] at hg₁
        have hg₂ := (Finset.mem_filter.mp hg₁).2
        omega
      let P₁ := distinctProdSet (A₁.card - 1) A₁
      let P₂ := distinctProdSet (A₂.card - 1) A₂
      by_cases hA₁_eq : A₁.card = A₂.card + 1
      · have hG_odd : Fintype.card G = 2 * A₂.card + 1 := by omega
        have hA₂_ge3 : 3 ≤ A₂.card := by omega
        have hA₁_ge4 : 4 ≤ A₁.card := by omega
        have hA₁_not_d3 : ¬ IsD3Triple A₁ := fun hd => by
          have := d3Triple_card_eq_three hd
          omega
        have hA₂_not_d3 : ¬ IsD3Triple A₂ := by
          intro hd
          have hc2 : A₂.card = 3 := d3Triple_card_eq_three hd
          have hG7 : Fintype.card G = 7 := by omega
          rcases hd with ⟨_, h, hh1, hh3, _, _⟩
          have hdvd3 : orderOf h ∣ 3 := orderOf_dvd_of_pow_eq_one hh3
          have hne1 : orderOf h ≠ 1 := fun h1' => hh1 (orderOf_eq_one_iff.mp h1')
          have hord3 : orderOf h = 3 :=
            (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left hne1
          have hdvdG : orderOf h ∣ Fintype.card G := orderOf_dvd_card
          rw [hord3, hG7] at hdvdG
          omega
        have hP₁_ge : A₁.card ≤ P₁.card := card_distinctProdSet_pred_ge A₁ (by omega) hA₁_not_d3
        have hP₂_ge : A₂.card ≤ P₂.card := card_distinctProdSet_pred_ge A₂ (by omega) hA₂_not_d3
        by_cases hsum_gt : Fintype.card G + 1 ≤ P₁.card + P₂.card
        · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ (by omega : 2 ≤ A₃.card)
          obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ := exists_mul_eq_of_card_add_gt (P := P₁) (Q := P₂)
            (L₃.prod)⁻¹ (by omega)
          have hprod : p₁ * p₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
          have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
            hp₁ hp₂ hL₃nd hL₃A hprod
          rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
        · have hP₁_eq : P₁.card = A₁.card := by omega
          have hP₂_eq : P₂.card = A₂.card := by omega
          let PP : Finset G := (P₁ ×ˢ P₂).image (fun q => q.1 * q.2)
          let Q₃ := distinctProdSet 2 A₃
          have hQ₃_ge : 2 ≤ Q₃.card := by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A₃.card)
            have hsub : (A₃.erase a).image (a * ·) ⊆ Q₃ := fun w hw => by
              rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
              have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
              have hbA : b ∈ A₃ := Finset.mem_of_mem_erase hb
              exact mem_distinctProdSet.mpr ⟨[a, b], by simp [hne],
                fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, rfl, by simp⟩
            calc 2 ≤ A₃.card - 1 := by omega
              _ = (A₃.erase a).card := (Finset.card_erase_of_mem ha).symm
              _ = ((A₃.erase a).image (a * ·)).card :=
                  (Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h)).symm
              _ ≤ Q₃.card := Finset.card_le_card hsub
          have hPP_ge : Fintype.card G - 1 ≤ PP.card := by
            by_cases hPPc : PPᶜ.Nonempty
            · obtain ⟨K, hKc, hKd2, hKdG⟩ := card_compl_mul_le_stabilizer P₁ P₂ (by omega)
                (by omega : 0 < P₂.card) hPPc
              let := Classical.decPred (· ∈ K)
              let K_fin := Finset.univ.filter (· ∈ K)
              change PPᶜ.card ≤ K_fin.card at hKc
              change K_fin.card ∣ P₂.card at hKd2
              change K_fin.card ∣ Fintype.card G at hKdG
              have hd2 : K_fin.card ∣ 2 * P₂.card := dvd_mul_of_dvd_right hKd2 2
              have hd1 : K_fin.card ∣ 1 := (Nat.dvd_add_right hd2).mp (by
                rwa [hP₂_eq, ← hG_odd])
              have hK1 : K_fin.card ≤ 1 := Nat.le_of_dvd (by decide) hd1
              have hPPc_le : PPᶜ.card ≤ 1 := hKc.trans hK1
              rw [Finset.card_compl] at hPPc_le
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hPPc
              have hPPc0 : PPᶜ.card = 0 := by simp [hPPc]
              rw [Finset.card_compl] at hPPc0
              omega
          obtain ⟨pp, hpp, q, hq, hmul⟩ := exists_mul_eq_of_card_add_gt (P := PP) (Q := Q₃) (1 : G)
            (by omega : Fintype.card G < PP.card + Q₃.card)
          rcases Finset.mem_image.mp hpp with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
          rw [Finset.mem_product] at hp₁₂
          rcases mem_distinctProdSet.mp hq with ⟨L₃, hL₃nd, hL₃A, hL₃len, rfl⟩
          have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
            hp₁₂.1 hp₁₂.2 hL₃nd hL₃A hmul
          rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
      · have hA₁_ge_add2 : A₂.card + 2 ≤ A₁.card := by omega
        have hA₁_ge5 : 5 ≤ A₁.card := by omega
        have hA₁_not_d3 : ¬ IsD3Triple A₁ := fun hd => by
          have := d3Triple_card_eq_three hd
          omega
        have hP₁_ge : A₁.card ≤ P₁.card := card_distinctProdSet_pred_ge A₁ (by omega) hA₁_not_d3
        by_cases hA₂_d3 : IsD3Triple A₂
        · have hA₂_card : A₂.card = 3 := d3Triple_card_eq_three hA₂_d3
          let Q₂ := distinctProdSet 3 A₂
          have hQ₂_card : Q₂.card = 3 := distinct_three_of_d3Triple_card hA₂_d3
          by_cases hP₁_gt : A₁.card + 1 ≤ P₁.card
          · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ (by omega : 1 ≤ A₃.card)
            obtain ⟨p₁, hp₁, q₂, hq₂, hmul⟩ := exists_mul_eq_of_card_add_gt (P := P₁) (Q := Q₂)
              (L₃.prod)⁻¹ (by omega : Fintype.card G < P₁.card + Q₂.card)
            have hprod : p₁ * q₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
            have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
              hp₁ hq₂ hL₃nd hL₃A hprod
            rwa [show (A₁.card - 1) + 3 + L₃.length = Fintype.card G by omega] at hres
          · have hP'_gt := card_distinctProdSet_sub_two_gt (m := A₂.card) (by omega) (by omega)
              hcard_sum.symm (by omega : P₁.card ≤ A₁.card)
            obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ (by omega : 2 ≤ A₃.card)
            obtain ⟨p₁, hp₁, q₂, hq₂, hmul⟩ := exists_mul_eq_of_card_add_gt
              (P := distinctProdSet (A₁.card - 2) A₁) (Q := Q₂) (L₃.prod)⁻¹
              (by omega : Fintype.card G < (distinctProdSet (A₁.card - 2) A₁).card + Q₂.card)
            have hprod : p₁ * q₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
            have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
              hp₁ hq₂ hL₃nd hL₃A hprod
            rwa [show (A₁.card - 2) + 3 + L₃.length = Fintype.card G by omega] at hres
        · have hP₂_ge : A₂.card ≤ P₂.card := card_distinctProdSet_pred_ge A₂ (by omega) hA₂_d3
          by_cases hsum_gt : Fintype.card G + 1 ≤ P₁.card + P₂.card
          · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ (by omega : 2 ≤ A₃.card)
            obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ := exists_mul_eq_of_card_add_gt (P := P₁) (Q := P₂)
              (L₃.prod)⁻¹ hsum_gt
            have hprod : p₁ * p₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
            have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
              hp₁ hp₂ hL₃nd hL₃A hprod
            rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
          · have hP'_gt := card_distinctProdSet_sub_two_gt (m := A₂.card) (by omega) (by omega)
              hcard_sum.symm (by omega : P₁.card ≤ A₁.card)
            obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ := exists_nodup_list_of_le_card A₃ (by omega : 3 ≤ A₃.card)
            obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ := exists_mul_eq_of_card_add_gt
              (P := distinctProdSet (A₁.card - 2) A₁) (Q := P₂) (L₃.prod)⁻¹
              (by omega : Fintype.card G < (distinctProdSet (A₁.card - 2) A₁).card + P₂.card)
            have hprod : p₁ * p₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
            have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
              hp₁ hp₂ hL₃nd hL₃A hprod
            rwa [show (A₁.card - 2) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres

/-- If `|G|` is odd, `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and `|A₃| = d(G)`, then `S`
contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_eq_d_of_odd {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card = smallDavenport G)
    (hodd : Fintype.card G % 2 = 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let A₁ : Finset G := S.toFinset
  let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
  let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
  obtain ⟨hsplit, _, hA21⟩ := sum_split_layers_three S hcnt
  have hcard_sum : A₁.card + A₂.card = Fintype.card G := by
    have hc := congrArg Multiset.card hsplit
    rw [Multiset.card_add, Multiset.card_add, ← Finset.card_def, ← Finset.card_def,
      ← Finset.card_def, hlen, sConst_eq_smallDavenport_add_one] at hc
    change A₁.card + A₂.card + A₃.card = smallDavenport G + 1 + Fintype.card G - 1 at hc
    rw [hA3] at hc
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hne : A₁ ≠ A₂ := fun heq => by
    rw [heq] at hcard_sum
    omega
  have hss : A₂ ⊂ A₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hA21, hne.symm⟩
  obtain ⟨g, hg⟩ := Finset.exists_of_ssubset hss
  have hg₁ : g ∈ A₁ := hg.1
  have hg₂ : g ∉ A₂ := hg.2
  have hpos : 0 < S.count g := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hg₁)
  have hlt2 : S.count g < 2 := by
    by_contra hge
    exact hg₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, not_lt.mp hge⟩)
  exact gao_of_max_count_le_three_of_card_three_eq_d_of_exists_count_one S hlen hcnt hA3
    ⟨g, by omega⟩

/-- **Nonabelian Freiman `3/2`-Theorem**:
For any finite nonempty subsets `A, B ⊆ G` of equal cardinality satisfying `|A * B| < (3/2)|A|`,
there exist a subgroup `H ≤ G` and elements `a₀, b₀ : G` such that `A ⊆ a₀ * H`, `B ⊆ H * b₀`,
and `|H| = |A * B|`. -/
theorem freiman_three_halves_nonabelian {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hpos : 0 < A.card) (hcard : B.card = A.card)
    (hlt : 2 * ((A ×ˢ B).image (fun q => q.1 * q.2)).card < 3 * A.card) :
    ∃ (H : Subgroup G) (a₀ b₀ : G),
      letI := Classical.decPred (· ∈ H)
      (∀ a ∈ A, a ∈ (Finset.univ.filter (· ∈ H)).image (a₀ * ·)) ∧
      (∀ b ∈ B, b ∈ (Finset.univ.filter (· ∈ H)).image (· * b₀)) ∧
      (Finset.univ.filter (· ∈ H)).card = ((A ×ˢ B).image (fun q => q.1 * q.2)).card := by
  let P : Finset G := (A ×ˢ B).image (fun q => q.1 * q.2)
  let Hset : Finset G := (A ×ˢ A).image (fun q => q.1⁻¹ * q.2)
  let Kset : Finset G := (B ×ˢ B).image (fun q => q.1 * q.2⁻¹)
  have hB_inter : ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      A.card < 2 * (B.image ((a₁⁻¹ * a₂) * ·) ∩ B).card := by
    intro a₁ ha₁ a₂ ha₂
    have h1sub : B.image (a₁ * ·) ⊆ P := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₁, b), Finset.mem_product.mpr ⟨ha₁, hb⟩, rfl⟩
    have h2sub : B.image (a₂ * ·) ⊆ P := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨(a₂, b), Finset.mem_product.mpr ⟨ha₂, hb⟩, rfl⟩
    have hu_le : (B.image (a₁ * ·) ∪ B.image (a₂ * ·)).card ≤ P.card :=
      Finset.card_le_card (Finset.union_subset h1sub h2sub)
    have hc1 : (B.image (a₁ * ·)).card = A.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h), hcard]
    have hc2 : (B.image (a₂ * ·)).card = A.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h), hcard]
    have hsum := Finset.card_union_add_card_inter (B.image (a₁ * ·)) (B.image (a₂ * ·))
    have hgt : A.card < 2 * (B.image (a₁ * ·) ∩ B.image (a₂ * ·)).card := by
      change 2 * P.card < 3 * A.card at hlt
      omega
    have hmap_sub : (B.image (a₁ * ·) ∩ B.image (a₂ * ·)).image (a₁⁻¹ * ·) ⊆
        B.image ((a₁⁻¹ * a₂) * ·) ∩ B := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨b₁, hb₁, h1⟩
      rcases Finset.mem_image.mp hx.2 with ⟨b₂, hb₂, h2⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨b₂, hb₂, ?_⟩, ?_⟩
      · calc (a₁⁻¹ * a₂) * b₂ = a₁⁻¹ * (a₂ * b₂) := by group
          _ = a₁⁻¹ * x := by rw [h2]
      · simpa [← h1] using hb₁
    have hle : (B.image (a₁ * ·) ∩ B.image (a₂ * ·)).card ≤
        (B.image ((a₁⁻¹ * a₂) * ·) ∩ B).card := by
      calc (B.image (a₁ * ·) ∩ B.image (a₂ * ·)).card
          = ((B.image (a₁ * ·) ∩ B.image (a₂ * ·)).image (a₁⁻¹ * ·)).card :=
              (Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h)).symm
        _ ≤ (B.image ((a₁⁻¹ * a₂) * ·) ∩ B).card := Finset.card_le_card hmap_sub
    omega
  have hHset_eq_Kset : Hset = Kset := by
    ext h
    constructor
    · intro hh
      rcases Finset.mem_image.mp hh with ⟨⟨a₁, a₂⟩, ha, rfl⟩
      rw [Finset.mem_product] at ha
      have hgt := hB_inter a₁ ha.1 a₂ ha.2
      obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (B.image ((a₁⁻¹ * a₂) * ·) ∩ B).card)
      rw [Finset.mem_inter] at hb₁
      rcases Finset.mem_image.mp hb₁.1 with ⟨b₂, hb₂, hb_eq⟩
      have heq : a₁⁻¹ * a₂ = b₁ * b₂⁻¹ := by
        calc a₁⁻¹ * a₂ = ((a₁⁻¹ * a₂) * b₂) * b₂⁻¹ := by group
          _ = b₁ * b₂⁻¹ := by rw [hb_eq]
      rw [heq]
      exact Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_product.mpr ⟨hb₁.2, hb₂⟩, rfl⟩
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨⟨b₁, b₂⟩, hb, rfl⟩
      rw [Finset.mem_product] at hb
      have h1sub : A.image (· * b₁) ⊆ P := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨(a, b₁), Finset.mem_product.mpr ⟨ha, hb.1⟩, rfl⟩
      have h2sub : A.image (· * b₂) ⊆ P := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨(a, b₂), Finset.mem_product.mpr ⟨ha, hb.2⟩, rfl⟩
      have hu_le : (A.image (· * b₁) ∪ A.image (· * b₂)).card ≤ P.card :=
        Finset.card_le_card (Finset.union_subset h1sub h2sub)
      have hc1 : (A.image (· * b₁)).card = A.card :=
        Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)
      have hc2 : (A.image (· * b₂)).card = A.card :=
        Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)
      have hsum := Finset.card_union_add_card_inter (A.image (· * b₁)) (A.image (· * b₂))
      have hgt : 0 < (A.image (· * b₁) ∩ A.image (· * b₂)).card := by
        change 2 * P.card < 3 * A.card at hlt
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hgt
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨a₁, ha₁, ha₁eq⟩
      rcases Finset.mem_image.mp hx.2 with ⟨a₂, ha₂, ha₂eq⟩
      have heq : b₁ * b₂⁻¹ = a₁⁻¹ * a₂ := by
        calc b₁ * b₂⁻¹ = a₁⁻¹ * (a₁ * b₁) * b₂⁻¹ := by group
          _ = a₁⁻¹ * (a₂ * b₂) * b₂⁻¹ := by rw [ha₁eq, ha₂eq]
          _ = a₁⁻¹ * a₂ := by group
      rw [heq]
      exact Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, rfl⟩
  have hB_inter_mem : ∀ h ∈ Hset, A.card < 2 * (B.image (h * ·) ∩ B).card := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨⟨a₁, a₂⟩, ha, rfl⟩
    rw [Finset.mem_product] at ha
    exact hB_inter a₁ ha.1 a₂ ha.2
  let H : Subgroup G :=
    { carrier := {h : G | h ∈ Hset}
      one_mem' := by
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos
        exact Finset.mem_image.mpr ⟨(a₀, a₀), Finset.mem_product.mpr ⟨ha₀, ha₀⟩, by simp⟩
      mul_mem' := by
        intro h₁ h₂ hh₁ hh₂
        have hh₁_inv : h₁⁻¹ ∈ Hset := by
          rcases Finset.mem_image.mp hh₁ with ⟨⟨a₁, a₂⟩, ha, rfl⟩
          rw [Finset.mem_product] at ha
          exact Finset.mem_image.mpr ⟨(a₂, a₁), Finset.mem_product.mpr ⟨ha.2, ha.1⟩, by group⟩
        have hc1 : A.card < 2 * (B.image (h₁⁻¹ * ·) ∩ B).card := hB_inter_mem h₁⁻¹ hh₁_inv
        have hc2 : A.card < 2 * (B.image (h₂ * ·) ∩ B).card := hB_inter_mem h₂ hh₂
        have hinter : ((B.image (h₁⁻¹ * ·) ∩ B) ∩ (B.image (h₂ * ·) ∩ B)).Nonempty := by
          rw [← Finset.card_pos]
          have hub : ((B.image (h₁⁻¹ * ·) ∩ B) ∪ (B.image (h₂ * ·) ∩ B)).card ≤ B.card :=
            Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hsum := Finset.card_union_add_card_inter
            (B.image (h₁⁻¹ * ·) ∩ B) (B.image (h₂ * ·) ∩ B)
          omega
        rcases hinter with ⟨b, hb⟩
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hb
        rcases Finset.mem_image.mp hb.1.1 with ⟨b₁, hb₁, h1eq⟩
        rcases Finset.mem_image.mp hb.2.1 with ⟨b₂, hb₂, h2eq⟩
        have hmul : h₁ * h₂ = b₁ * b₂⁻¹ := by
          calc h₁ * h₂ = h₁ * (h₁⁻¹ * b₁) * b₂⁻¹ := by rw [h1eq, ← h2eq]; group
            _ = b₁ * b₂⁻¹ := by group
        change h₁ * h₂ ∈ Hset
        rw [hHset_eq_Kset, hmul]
        exact Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_product.mpr ⟨hb₁, hb₂⟩, rfl⟩
      inv_mem' := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨⟨a₁, a₂⟩, ha, rfl⟩
        rw [Finset.mem_product] at ha
        exact Finset.mem_image.mpr ⟨(a₂, a₁), Finset.mem_product.mpr ⟨ha.2, ha.1⟩, by group⟩ }
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let := Classical.decPred (· ∈ H)
  let H_fin : Finset G := Finset.univ.filter (· ∈ H)
  have hH_eq_Hset : H_fin = Hset := by
    ext x
    simp [H_fin, H]
  have hA_sub : ∀ a ∈ A, a ∈ H_fin.image (a₀ * ·) := by
    intro a ha
    have hmem : a₀⁻¹ * a ∈ H_fin := by
      rw [hH_eq_Hset]
      exact Finset.mem_image.mpr ⟨(a₀, a), Finset.mem_product.mpr ⟨ha₀, ha⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨a₀⁻¹ * a, hmem, by group⟩
  have hB_sub : ∀ b ∈ B, b ∈ H_fin.image (· * b₀) := by
    intro b hb
    have hmem : b * b₀⁻¹ ∈ H_fin := by
      rw [hH_eq_Hset, hHset_eq_Kset]
      exact Finset.mem_image.mpr ⟨(b, b₀), Finset.mem_product.mpr ⟨hb, hb₀⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨b * b₀⁻¹, hmem, by group⟩
  have hP_le_H : P.card ≤ H_fin.card := by
    have hP_sub : P ⊆ H_fin.image (fun h => a₀ * h * b₀) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product] at hab
      rcases Finset.mem_image.mp (hA_sub a hab.1) with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.mp (hB_sub b hab.2) with ⟨h₂, hh₂, rfl⟩
      have h12 : h₁ * h₂ ∈ H_fin := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, H.mul_mem (Finset.mem_filter.mp hh₁).2 (Finset.mem_filter.mp hh₂).2⟩
      exact Finset.mem_image.mpr ⟨h₁ * h₂, h12, by group⟩
    calc P.card ≤ (H_fin.image (fun h => a₀ * h * b₀)).card := Finset.card_le_card hP_sub
      _ ≤ H_fin.card := Finset.card_image_le
  have hH_lt_2A : H_fin.card < 2 * A.card := by
    let S_sig := H_fin.sigma (fun h => B.image (h * ·) ∩ B)
    have hinj : S_sig.card ≤ (B ×ˢ B).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.2, q.1⁻¹ * q.2)) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter] at hq
        rcases Finset.mem_image.mp hq.2.1 with ⟨b, hb, hbeq⟩
        refine Finset.mem_product.mpr ⟨hq.2.2, ?_⟩
        simpa [← hbeq] using hb
      · intro q₁ _ q₂ _ heq
        have h2 : q₁.2 = q₂.2 := (Prod.ext_iff.mp heq).1
        have h1inv : q₁.1⁻¹ * q₁.2 = q₂.1⁻¹ * q₂.2 := (Prod.ext_iff.mp heq).2
        rw [h2] at h1inv
        have h1 : q₁.1 = q₂.1 := inv_inj.mp (mul_right_cancel h1inv)
        rcases q₁ with ⟨fst₁, snd₁⟩
        rcases q₂ with ⟨fst₂, snd₂⟩
        dsimp at h1 h2
        subst h1 h2
        rfl
    have hsig_eq : S_sig.card = ∑ h ∈ H_fin, (B.image (h * ·) ∩ B).card := by
      dsimp [S_sig]
      rw [Finset.card_sigma]
    have hsum_lb : H_fin.card * (A.card + 1) ≤ 2 * S_sig.card := by
      rw [hsig_eq, Finset.mul_sum]
      calc H_fin.card * (A.card + 1)
          = ∑ _ ∈ H_fin, (A.card + 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ H_fin, 2 * (B.image (h * ·) ∩ B).card := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [hH_eq_Hset] at hh
            exact hB_inter_mem h hh
    have hbb : (B ×ˢ B).card = A.card * A.card := by rw [Finset.card_product, hcard]
    have hm1 : H_fin.card * (A.card + 1) ≤ 2 * (A.card * A.card) := by omega
    have hm2 : 2 * (A.card * A.card) < (2 * A.card) * (A.card + 1) := by
      have heq : (2 * A.card) * (A.card + 1) = 2 * (A.card * A.card) + 2 * A.card := by
        rw [Nat.mul_add, mul_one, mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right (hm1.trans_lt hm2)
  have hH_le_P : H_fin.card ≤ P.card := by
    let A' := A.image (a₀⁻¹ * ·)
    let B' := B.image (· * b₀⁻¹)
    have hA'c : A'.card = A.card := Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h)
    have hB'c : B'.card = A.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h), hcard]
    have hA'sub : A' ⊆ H_fin := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (hA_sub a ha) with ⟨h, hh, rfl⟩
      simpa using hh
    have hB'sub : B' ⊆ H_fin := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp (hB_sub b hb) with ⟨h, hh, rfl⟩
      simpa using hh
    have hsub_P : H_fin.image (fun h => a₀ * h * b₀) ⊆ P := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
      have hcard_gt : H_fin.card < A'.card + B'.card := by omega
      have hQB : ∀ b' ∈ B', h * b'⁻¹ ∈ H_fin := fun b' hb' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H.mul_mem (Finset.mem_filter.mp hh).2 (H.inv_mem (Finset.mem_filter.mp (hB'sub hb')).2)⟩
      obtain ⟨a', ha', b', hb', hmul⟩ := exists_mul_eq_of_subset_card_add_gt h hA'sub hQB hcard_gt
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      have hab : a * b = a₀ * h * b₀ := by
        calc a * b = a₀ * ((a₀⁻¹ * a) * (b * b₀⁻¹)) * b₀ := by group
          _ = a₀ * h * b₀ := by rw [hmul]
      rw [← hab]
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hinj : Function.Injective (fun h : G => a₀ * h * b₀) := fun x y heq =>
      mul_left_cancel (mul_right_cancel heq)
    calc H_fin.card = (H_fin.image (fun h => a₀ * h * b₀)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ P.card := Finset.card_le_card hsub_P
  exact ⟨H, a₀, b₀, hA_sub, hB_sub, Nat.le_antisymm hH_le_P hP_le_H⟩

/-- Any group of order `8` with `d(G) ≤ 3` has exponent `2` (`{g, g, g, x}` rules out order `4`
and `{g, g, g, g}` rules out order `8`) and is therefore abelian. -/
private lemma comm_of_card_eight_of_smallDavenport_le_three {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G = 8) (hd : smallDavenport G ≤ 3) :
    ∀ x y : G, x * y = y * x := by
  have hsq : ∀ g : G, g ^ 2 = 1 := by
    intro g
    by_contra hne2
    have hord_dvd : orderOf g ∣ 8 := by
      rw [← hcard]
      exact orderOf_dvd_card
    have hord_ne1 : orderOf g ≠ 1 := by
      intro h1
      apply hne2
      rw [orderOf_eq_one_iff.mp h1, one_pow]
    have hord_ne2 : orderOf g ≠ 2 := by
      intro h2
      apply hne2
      rw [← h2, pow_orderOf_eq_one]
    have hord_le : orderOf g ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
    have hpos : 0 < orderOf g := orderOf_pos g
    have hord48 : orderOf g = 4 ∨ orderOf g = 8 := by
      rcases hord_dvd with ⟨q, hq⟩
      have hcases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨
          orderOf g = 5 ∨ orderOf g = 6 ∨ orderOf g = 7 ∨ orderOf g = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h
      · exact absurd h hord_ne1
      · exact absurd h hord_ne2
      · rw [h] at hq; omega
      · exact Or.inl h
      · rw [h] at hq; omega
      · rw [h] at hq; omega
      · rw [h] at hq; omega
      · exact Or.inr h
    rcases hord48 with h4 | h8
    · let := Classical.decPred (· ∈ Subgroup.zpowers g)
      have hz_card : (Finset.univ.filter (· ∈ Subgroup.zpowers g)).card = 4 := by
        have hz := Nat.card_zpowers g
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hz
        rwa [h4] at hz
      have hss : Finset.univ.filter (· ∈ Subgroup.zpowers g) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
        rw [heq, Finset.card_univ, hcard] at hz_card
        omega
      obtain ⟨x, hx⟩ := Finset.exists_of_ssubset hss
      have hx_not : x ∉ Subgroup.zpowers g := fun hm =>
        hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩)
      have hxg : x ≠ g := fun heq => hx_not (heq ▸ Subgroup.mem_zpowers g)
      have hfree : ¬ HasNonemptyProductOneSubseq (Multiset.replicate 3 g + {x}) := by
        rintro ⟨T, hTle, hTne, L, rfl, hLprod⟩
        have hL_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr fun hnil => by
          simp [hnil] at hTne
        by_cases hxL : x ∈ L
        · rcases List.mem_iff_append.mp hxL with ⟨L₁, L₂, rfl⟩
          have hcnt_x : (L₁ ++ x :: L₂).count x ≤ 1 := by
            have h1 := Multiset.le_iff_count.mp hTle x
            have hcnt_S : (Multiset.replicate 3 g + ({x} : Multiset G)).count x = 1 := by
              rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton_self]
              simp [hxg.symm]
            rw [hcnt_S] at h1
            simpa [Multiset.coe_count] using h1
          have hxL₁ : x ∉ L₁ := fun hm => by
            have hc1 : 1 ≤ L₁.count x := List.count_pos_iff.mpr hm
            rw [List.count_append, List.count_cons_self] at hcnt_x
            omega
          have hxL₂ : x ∉ L₂ := fun hm => by
            have hc2 : 1 ≤ L₂.count x := List.count_pos_iff.mpr hm
            rw [List.count_append, List.count_cons_self] at hcnt_x
            omega
          have hmem_g : ∀ (M : List G), x ∉ M → (∀ y ∈ M, y ∈ L₁ ++ x :: L₂) →
              ∀ y ∈ M, y = g := fun M hxM hML y hy => by
            have hyT : y ∈ ((L₁ ++ x :: L₂ : List G) : Multiset G) := by
              simpa using hML y hy
            have hyS := Multiset.mem_of_le hTle hyT
            rcases Multiset.mem_add.mp hyS with hy3 | hy1
            · exact Multiset.eq_of_mem_replicate hy3
            · rw [Multiset.mem_singleton] at hy1
              exact absurd (hy1 ▸ hy) hxM
          have hL₁_g := hmem_g L₁ hxL₁ (fun y hy => List.mem_append_left _ hy)
          have hL₂_g := hmem_g L₂ hxL₂ (fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          have hL₁_rep : L₁ = List.replicate L₁.length g :=
            List.eq_replicate_iff.mpr ⟨rfl, hL₁_g⟩
          have hL₂_rep : L₂ = List.replicate L₂.length g :=
            List.eq_replicate_iff.mpr ⟨rfl, hL₂_g⟩
          have hp₁ : L₁.prod ∈ Subgroup.zpowers g := by
            rw [hL₁_rep, List.prod_replicate]
            exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _
          have hp₂ : L₂.prod ∈ Subgroup.zpowers g := by
            rw [hL₂_rep, List.prod_replicate]
            exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _
          rw [List.prod_append, List.prod_cons] at hLprod
          have hx_eq : x = (L₁.prod)⁻¹ * (L₂.prod)⁻¹ := by
            calc x = (L₁.prod)⁻¹ * (L₁.prod * (x * L₂.prod)) * (L₂.prod)⁻¹ := by group
              _ = (L₁.prod)⁻¹ * 1 * (L₂.prod)⁻¹ := by rw [hLprod]
              _ = (L₁.prod)⁻¹ * (L₂.prod)⁻¹ := by group
          exact hx_not (hx_eq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₁) (Subgroup.inv_mem _ hp₂))
        · have hL_g : ∀ y ∈ L, y = g := fun y hy => by
            have hyT : y ∈ (L : Multiset G) := hy
            have hyS := Multiset.mem_of_le hTle hyT
            rcases Multiset.mem_add.mp hyS with hy3 | hy1
            · exact Multiset.eq_of_mem_replicate hy3
            · rw [Multiset.mem_singleton] at hy1
              exact absurd (hy1 ▸ hy) hxL
          have hL_le : L.length ≤ 3 := by
            have hle_sum := Multiset.card_le_card hTle
            rw [Multiset.coe_card, Multiset.card_add, Multiset.card_replicate,
              Multiset.card_singleton] at hle_sum
            by_contra hlt4
            have h4len : L.length = 4 := by omega
            have heq : (L : Multiset G) = Multiset.replicate 3 g + {x} :=
              Multiset.eq_of_le_of_card_le hTle (by rw [Multiset.coe_card, h4len]; simp)
            have hx_mem : x ∈ (L : Multiset G) := by
              rw [heq]
              simp
            exact hxL hx_mem
          have hL_rep : L = List.replicate L.length g := List.eq_replicate_iff.mpr ⟨rfl, hL_g⟩
          rw [hL_rep, List.prod_replicate] at hLprod
          have hdvd := orderOf_dvd_of_pow_eq_one hLprod
          rw [h4] at hdvd
          have := Nat.le_of_dvd hL_pos hdvd
          omega
      have h4d := le_smallDavenport_of_exists hfree
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at h4d
      omega
    · have hfree : ¬ HasNonemptyProductOneSubseq (Multiset.replicate 4 g) := by
        rintro ⟨T, hTle, hTne, L, rfl, hLprod⟩
        have hL_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr fun hnil => by
          simp [hnil] at hTne
        have hL_le : L.length ≤ 4 := by
          simpa using Multiset.card_le_card hTle
        have hL_g : ∀ y ∈ L, y = g := fun y hy =>
          Multiset.eq_of_mem_replicate (Multiset.mem_of_le hTle hy)
        have hL_rep : L = List.replicate L.length g := List.eq_replicate_iff.mpr ⟨rfl, hL_g⟩
        rw [hL_rep, List.prod_replicate] at hLprod
        have hdvd := orderOf_dvd_of_pow_eq_one hLprod
        rw [h8] at hdvd
        have := Nat.le_of_dvd hL_pos hdvd
        omega
      have h4d := le_smallDavenport_of_exists hfree
      rw [Multiset.card_replicate] at h4d
      omega
  have hinv_self : ∀ g : G, g⁻¹ = g := fun g =>
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
  intro x y
  calc x * y = (x * y)⁻¹ := (hinv_self (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv_self x, hinv_self y]

private lemma card_sum_layers_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3) :
    let A₁ : Finset G := S.toFinset
    let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
    let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
    A₁.card + A₂.card + A₃.card = Fintype.card G + smallDavenport G := by
  intro A₁ A₂ A₃
  obtain ⟨hsplit, _, _⟩ := sum_split_layers_three S hcnt
  have hc := congrArg Multiset.card hsplit
  rw [Multiset.card_add, Multiset.card_add, ← Finset.card_def, ← Finset.card_def,
    ← Finset.card_def, hlen, sConst_eq_smallDavenport_add_one] at hc
  change A₁.card + A₂.card + A₃.card = smallDavenport G + 1 + Fintype.card G - 1 at hc
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  omega

private lemma double_lt_three_mul_of_poly {a t d : ℕ} (ht_lt : t + 2 < a) (hd_pos : 1 ≤ d)
    (hpoly : 2 * (a + t) * (a + t - 1) < (3 * a - 2) * (a - t - 2))
    (hd_prod : (d - 1) * (a - t - 2) ≤ (a + t) * (a + t - 1)) : 2 * d < 3 * a := by
  by_contra hge
  have h2d : 3 * a - 2 ≤ 2 * (d - 1) := by omega
  have hl : (3 * a - 2) * (a - t - 2) ≤ 2 * (a + t) * (a + t - 1) := by
    calc (3 * a - 2) * (a - t - 2)
        ≤ (2 * (d - 1)) * (a - t - 2) := Nat.mul_le_mul_right (a - t - 2) h2d
      _ = 2 * ((d - 1) * (a - t - 2)) := mul_assoc 2 _ _
      _ ≤ 2 * ((a + t) * (a + t - 1)) := Nat.mul_le_mul_left 2 hd_prod
      _ = 2 * (a + t) * (a + t - 1) := (mul_assoc 2 (a + t) (a + t - 1)).symm
  omega

/-- Small-doubling bridge for `|A₃|`-slack: bounding both `|Π_{a-1}(A)|` and `|Π_{a-2}(A)|` by
`a + t` forces `|A⁻¹ * A| < (3/2)|A|` via intersection counting on `P₂`, placing `A` inside a right
coset of a subgroup `H` (`|H| = |A⁻¹ * A|`) by `freiman_three_halves_nonabelian`. -/
private lemma coset_subgroup_of_card_distinctProdSet_le {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {A : Finset G} {a t : ℕ}
    (hA : A.card = a) (ha5 : 5 ≤ a) (ht_lt : t + 2 < a)
    (hP1 : (distinctProdSet (a - 1) A).card ≤ a + t)
    (hP2 : (distinctProdSet (a - 2) A).card ≤ a + t)
    (hD_bound : ∀ d : ℕ, 1 ≤ d → (d - 1) * (a - t - 2) ≤ (a + t) * (a + t - 1) → 2 * d < 3 * a) :
    ∃ (H : Subgroup G) (b₀ : G),
      letI := Classical.decPred (· ∈ H)
      (∀ x ∈ A, x * b₀⁻¹ ∈ H) ∧
      a ≤ (Finset.univ.filter (· ∈ H)).card ∧
      2 * (Finset.univ.filter (· ∈ H)).card < 3 * a ∧
      ((Finset.univ.filter (· ∈ H)).card - 1) * (a - t - 2) ≤ (a + t) * (a + t - 1) := by
  let P₁ := distinctProdSet (a - 1) A
  let P₂ := distinctProdSet (a - 2) A
  let U : G → Finset G := fun x => distinctProdSet (a - 2) (A.erase x)
  have hU_sub : ∀ x ∈ A, U x ⊆ P₂ := fun x _ =>
    distinctProdSet_mono (Finset.erase_subset x A)
  have hU_ge : ∀ x ∈ A, a - 1 ≤ (U x).card := fun x hx => by
    have hcer : (A.erase x).card = a - 1 := by rw [Finset.card_erase_of_mem hx, hA]
    have hnot : ¬ IsD3Triple (A.erase x) := fun hd => by
      have := d3Triple_card_eq_three hd
      omega
    have hb := card_distinctProdSet_pred_ge (A.erase x) (by omega) hnot
    rwa [hcer, show a - 1 - 1 = a - 2 by omega] at hb
  have hU_mul : ∀ x ∈ A, ∀ u ∈ U x, x * u ∈ P₁ := fun x hx u hu => by
    have hmem := mul_left_mem_distinctProdSet_succ hu hx
    rwa [show a - 2 + 1 = a - 1 by omega] at hmem
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hP₂_ge : 4 ≤ P₂.card := by
    have := hU_ge a₀ ha₀
    have := Finset.card_le_card (hU_sub a₀ ha₀)
    omega
  have hP₂_mul_inter : ∀ x ∈ A, a - 1 ≤ (P₂.image (x * ·) ∩ P₁).card := fun x hx => by
    have hsub : (U x).image (x * ·) ⊆ P₂.image (x * ·) ∩ P₁ := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨u, hU_sub x hx hu, rfl⟩, hU_mul x hx u hu⟩
    calc a - 1 ≤ (U x).card := hU_ge x hx
      _ = ((U x).image (x * ·)).card :=
          (Finset.card_image_of_injective _ (fun u v h => mul_left_cancel h)).symm
      _ ≤ (P₂.image (x * ·) ∩ P₁).card := Finset.card_le_card hsub
  have hP₂_shift_inter : ∀ x ∈ A, ∀ y ∈ A,
      a - t - 2 ≤ (P₂ ∩ P₂.image ((x⁻¹ * y) * ·)).card := by
    intro x hx y hy
    have hub : ((P₂.image (x * ·) ∩ P₁) ∪ (P₂.image (y * ·) ∩ P₁)).card ≤ P₁.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hsum := Finset.card_union_add_card_inter
      (P₂.image (x * ·) ∩ P₁) (P₂.image (y * ·) ∩ P₁)
    have h1 := hP₂_mul_inter x hx
    have h2 := hP₂_mul_inter y hy
    have hP1' : P₁.card ≤ a + t := hP1
    have hinter_ge : a - t - 2 ≤
        ((P₂.image (x * ·) ∩ P₁) ∩ (P₂.image (y * ·) ∩ P₁)).card := by omega
    have hmap_sub :
        ((P₂.image (x * ·) ∩ P₁) ∩ (P₂.image (y * ·) ∩ P₁)).image (x⁻¹ * ·) ⊆
          P₂ ∩ P₂.image ((x⁻¹ * y) * ·) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hz
      rcases Finset.mem_image.mp hz.1.1 with ⟨p₁, hp₁, h1eq⟩
      rcases Finset.mem_image.mp hz.2.1 with ⟨p₂, hp₂, h2eq⟩
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨p₂, hp₂, ?_⟩⟩
      · simpa [← h1eq] using hp₁
      · calc (x⁻¹ * y) * p₂ = x⁻¹ * (y * p₂) := by group
          _ = x⁻¹ * z := by rw [h2eq]
    calc a - t - 2 ≤ ((P₂.image (x * ·) ∩ P₁) ∩ (P₂.image (y * ·) ∩ P₁)).card := hinter_ge
      _ = (((P₂.image (x * ·) ∩ P₁) ∩ (P₂.image (y * ·) ∩ P₁)).image (x⁻¹ * ·)).card :=
          (Finset.card_image_of_injective _ (fun u v h => mul_left_cancel h)).symm
      _ ≤ (P₂ ∩ P₂.image ((x⁻¹ * y) * ·)).card := Finset.card_le_card hmap_sub
  let D : Finset G := (A ×ˢ A).image (fun q => q.1⁻¹ * q.2)
  have hD_shift : ∀ h ∈ D, a - t - 2 ≤ (P₂ ∩ P₂.image (h * ·)).card := fun h hh => by
    rcases Finset.mem_image.mp hh with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product] at hxy
    exact hP₂_shift_inter x hxy.1 y hxy.2
  have h1D : (1 : G) ∈ D := Finset.mem_image.mpr
    ⟨(a₀, a₀), Finset.mem_product.mpr ⟨ha₀, ha₀⟩, by simp⟩
  have h1_card : (P₂ ∩ P₂.image ((1 : G) * ·)).card = P₂.card := by
    have himg : P₂.image ((1 : G) * ·) = P₂ := by simp
    rw [himg, Finset.inter_self]
  let S_sig := D.sigma (fun h => P₂ ∩ P₂.image (h * ·))
  have hinj : S_sig.card ≤ (P₂ ×ˢ P₂).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.2, q.1⁻¹ * q.2)) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter] at hq
      rcases Finset.mem_image.mp hq.2.2 with ⟨p, hp, hpeq⟩
      refine Finset.mem_product.mpr ⟨hq.2.1, ?_⟩
      simpa [← hpeq] using hp
    · intro q₁ _ q₂ _ heq
      have h2 : q₁.2 = q₂.2 := (Prod.ext_iff.mp heq).1
      have h1inv : q₁.1⁻¹ * q₁.2 = q₂.1⁻¹ * q₂.2 := (Prod.ext_iff.mp heq).2
      rw [h2] at h1inv
      have h1 : q₁.1 = q₂.1 := inv_inj.mp (mul_right_cancel h1inv)
      rcases q₁ with ⟨fst₁, snd₁⟩
      rcases q₂ with ⟨fst₂, snd₂⟩
      dsimp at h1 h2
      subst h1 h2
      rfl
  have hsum_ub : ∑ h ∈ D, (P₂ ∩ P₂.image (h * ·)).card ≤ P₂.card * P₂.card := by
    dsimp [S_sig] at hinj
    rw [Finset.card_sigma, Finset.card_product] at hinj
    exact hinj
  have hsum_lb : P₂.card + (D.card - 1) * (a - t - 2) ≤ ∑ h ∈ D, (P₂ ∩ P₂.image (h * ·)).card := by
    rw [← Finset.add_sum_erase D (fun h => (P₂ ∩ P₂.image (h * ·)).card) h1D, h1_card]
    have her : (D.erase (1 : G)).card = D.card - 1 := Finset.card_erase_of_mem h1D
    have hrest : (D.card - 1) * (a - t - 2) ≤ ∑ h ∈ D.erase 1, (P₂ ∩ P₂.image (h * ·)).card := by
      calc (D.card - 1) * (a - t - 2) = ∑ _ ∈ D.erase 1, (a - t - 2) := by
            simp [Finset.sum_const, smul_eq_mul, her]
        _ ≤ ∑ h ∈ D.erase 1, (P₂ ∩ P₂.image (h * ·)).card :=
            Finset.sum_le_sum fun h hh => hD_shift h (Finset.mem_of_mem_erase hh)
    omega
  have hP2' : P₂.card ≤ a + t := hP2
  have hP2_mul : P₂.card * P₂.card = P₂.card + P₂.card * (P₂.card - 1) := by
    have hpos : P₂.card = (P₂.card - 1) + 1 := by omega
    nth_rw 2 [hpos]
    rw [Nat.mul_add, mul_one, add_comm]
  have hD_prod_le : (D.card - 1) * (a - t - 2) ≤ (a + t) * (a + t - 1) := by
    have h1 : P₂.card * (P₂.card - 1) ≤ (a + t) * (a + t - 1) :=
      Nat.mul_le_mul hP2' (Nat.sub_le_sub_right hP2' 1)
    omega
  have hD_lt : 2 * D.card < 3 * a :=
    hD_bound D.card (Finset.card_pos.mpr ⟨1, h1D⟩) hD_prod_le
  let Ainv := A.image Inv.inv
  have hAinv_card : Ainv.card = a := Finset.card_image_of_injective A inv_injective |>.trans hA
  have hmul_eq_D : (Ainv ×ˢ A).image (fun q => q.1 * q.2) = D := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_product] at hxy
      rcases Finset.mem_image.mp hxy.1 with ⟨z, hz, rfl⟩
      exact Finset.mem_image.mpr ⟨(z, y), Finset.mem_product.mpr ⟨hz, hxy.2⟩, rfl⟩
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_product] at hxy
      exact Finset.mem_image.mpr
        ⟨(x⁻¹, y), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hxy.1, rfl⟩, hxy.2⟩, rfl⟩
  have hAinv_pos : 0 < Ainv.card := by omega
  have hA_eq_Ainv : A.card = Ainv.card := by omega
  have hlt_f : 2 * ((Ainv ×ˢ A).image (fun q => q.1 * q.2)).card < 3 * Ainv.card := by
    rw [hmul_eq_D, hAinv_card]
    exact hD_lt
  obtain ⟨H, _, b₀, _, hB_coset, hH_card⟩ :=
    freiman_three_halves_nonabelian Ainv A hAinv_pos hA_eq_Ainv hlt_f
  let := Classical.decPred (· ∈ H)
  let H_fin : Finset G := Finset.univ.filter (· ∈ H)
  change H_fin.card = ((Ainv ×ˢ A).image (fun q => q.1 * q.2)).card at hH_card
  rw [hmul_eq_D] at hH_card
  have hB_mem : ∀ x ∈ A, x * b₀⁻¹ ∈ H := fun x hx => by
    simpa using hB_coset x hx
  have hH_ge_a : a ≤ H_fin.card := by
    have hsub : A ⊆ H_fin.image (· * b₀) := fun x hx =>
      Finset.mem_image.mpr ⟨x * b₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_mem x hx⟩,
        by group⟩
    calc a = A.card := hA.symm
      _ ≤ (H_fin.image (· * b₀)).card := Finset.card_le_card hsub
      _ ≤ H_fin.card := Finset.card_image_le
  have hH_lt : 2 * H_fin.card < 3 * a := by omega
  have hH_poly : (H_fin.card - 1) * (a - t - 2) ≤ (a + t) * (a + t - 1) := by
    rw [hH_card]
    exact hD_prod_le
  refine ⟨H, b₀, hB_mem, ?_, ?_, ?_⟩
  · simpa [H_fin] using hH_ge_a
  · simpa [H_fin] using hH_lt
  · simpa [H_fin] using hH_poly

/-- When `|G| = 2k`, `|Π_{k-1}(A)| ≤ k` and `|Π_{k-2}(A)| ≤ k` trap every difference in `A`
into a `k`-element subgroup `H` (via its right stabilizer on `Π_{k-1}(A)`), forcing `A ⊆ H` or
`A ⊆ G \ H`. -/
private theorem index_two_coset_of_card_distinctProdSet_sub_two_le_half {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {k : ℕ} (hk : 5 ≤ k) (hG : Fintype.card G = 2 * k)
    {A : Finset G} (hA : A.card = k)
    (hP1 : (distinctProdSet (k - 1) A).card ≤ k)
    (hP2 : (distinctProdSet (k - 2) A).card ≤ k) :
    ∃ H : Subgroup G,
      letI := Classical.decPred (· ∈ H)
      2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G ∧
      ((∀ x ∈ A, x ∈ H) ∨ (∀ x ∈ A, x ∉ H)) := by
  let P₁ := distinctProdSet (k - 1) A
  let P₂ := distinctProdSet (k - 2) A
  have hnot_d3 : ¬ IsD3Triple A := fun hd => by
    have := d3Triple_card_eq_three hd
    omega
  have hP₁_ge : k ≤ P₁.card := by
    simpa [P₁, hA] using card_distinctProdSet_pred_ge A (by omega) hnot_d3
  have hP₁_eq : P₁.card = k := Nat.le_antisymm hP1 hP₁_ge
  let U : G → Finset G := fun a => distinctProdSet (k - 2) (A.erase a)
  have hU_sub : ∀ a ∈ A, U a ⊆ P₂ := fun a _ =>
    distinctProdSet_mono (Finset.erase_subset a A)
  have hU_ge : ∀ a ∈ A, k - 1 ≤ (U a).card := fun a ha => by
    have hcer : (A.erase a).card = k - 1 := by rw [Finset.card_erase_of_mem ha, hA]
    have hnot : ¬ IsD3Triple (A.erase a) := fun hd => by
      have := d3Triple_card_eq_three hd
      omega
    have hb := card_distinctProdSet_pred_ge (A.erase a) (by omega) hnot
    rwa [hcer, show k - 1 - 1 = k - 2 by omega] at hb
  have hU_mul : ∀ a ∈ A, ∀ u ∈ U a, a * u ∈ P₁ := fun a ha u hu => by
    have hmem := mul_left_mem_distinctProdSet_succ hu ha
    rwa [show k - 2 + 1 = k - 1 by omega] at hmem
  have hP₂_ge : k - 1 ≤ P₂.card := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact (hU_ge a₀ ha₀).trans (Finset.card_le_card (hU_sub a₀ ha₀))
  by_cases hP₂_eq : P₂.card = k - 1
  · have hU_eq : ∀ a ∈ A, U a = P₂ := fun a ha =>
      Finset.eq_of_subset_of_card_le (hU_sub a ha) (by rw [hP₂_eq]; exact hU_ge a ha)
    have hAP₂_sub : ∀ a ∈ A, ∀ u ∈ P₂, a * u ∈ P₁ := fun a ha u hu => by
      rw [← hU_eq a ha] at hu
      exact hU_mul a ha u hu
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < P₂.card)
    have hAu₀_eq : A.image (· * u₀) = P₁ := Finset.eq_of_subset_of_card_le
      (fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        exact hAP₂_sub a ha u₀ hu₀)
      (by rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h), hA, hP₁_eq])
    let H : Subgroup G :=
      { carrier := {h : G | ∀ a ∈ A, a * h ∈ A}
        one_mem' := fun a ha => by simpa using ha
        mul_mem' := fun hx hy a ha => by simpa [mul_assoc] using hy _ (hx a ha)
        inv_mem' := by
          intro h hh a ha
          have himg_sub : A.image (· * h) ⊆ A := fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
            exact hh x hx
          have himg_eq : A.image (· * h) = A := Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_of_injective _ (fun x y heq => mul_right_cancel heq)])
          rw [← himg_eq] at ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, hxh⟩
          have heq : a * h⁻¹ = x := by
            calc a * h⁻¹ = (x * h) * h⁻¹ := by rw [hxh]
              _ = x := by group
          rwa [heq] }
    let := Classical.decPred (· ∈ H)
    let H_fin : Finset G := Finset.univ.filter (· ∈ H)
    have hP₂_to_H : P₂.image (· * u₀⁻¹) ⊆ H_fin := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
      have hau : a * u ∈ P₁ := hAP₂_sub a ha u hu
      rw [← hAu₀_eq] at hau
      rcases Finset.mem_image.mp hau with ⟨a', ha', heq⟩
      have ha_eq : a * (u * u₀⁻¹) = a' := by
        calc a * (u * u₀⁻¹) = (a * u) * u₀⁻¹ := by group
          _ = (a' * u₀) * u₀⁻¹ := by rw [heq]
          _ = a' := by group
      rwa [ha_eq]
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hH_to_A : H_fin.image (a₀ * ·) ⊆ A := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨h, hh, rfl⟩
      exact (Finset.mem_filter.mp hh).2 a₀ ha₀
    have hH_lb : k - 1 ≤ H_fin.card := by
      calc k - 1 = P₂.card := hP₂_eq.symm
        _ = (P₂.image (· * u₀⁻¹)).card :=
            (Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)).symm
        _ ≤ H_fin.card := Finset.card_le_card hP₂_to_H
    have hH_ub : H_fin.card ≤ k := by
      calc H_fin.card = (H_fin.image (a₀ * ·)).card :=
            (Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h)).symm
        _ ≤ A.card := Finset.card_le_card hH_to_A
        _ = k := hA
    have hdvd : H_fin.card ∣ Fintype.card G := by
      have hd := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hd
      exact hd
    have hH_card : H_fin.card = k := by
      rcases (by omega : H_fin.card = k - 1 ∨ H_fin.card = k) with hkm1 | hkeq
      · rw [hkm1, hG] at hdvd
        have h2k : 2 * k = 2 * (k - 1) + 2 := by omega
        rw [h2k] at hdvd
        have hd2 : (k - 1) ∣ 2 := (Nat.dvd_add_right (dvd_mul_left (k - 1) 2)).mp hdvd
        have hle2 := Nat.le_of_dvd (by decide) hd2
        omega
      · exact hkeq
    have hHA_eq : H_fin.image (a₀ * ·) = A := Finset.eq_of_subset_of_card_le hH_to_A (by
      rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h), hH_card, hA])
    refine ⟨H, by rw [hG]; change 2 * H_fin.card = 2 * k; omega, ?_⟩
    by_cases ha₀H : a₀ ∈ H
    · left
      intro x hx
      rw [← hHA_eq] at hx
      rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
      exact H.mul_mem ha₀H (Finset.mem_filter.mp hh).2
    · right
      intro x hx hmem
      rw [← hHA_eq] at hx
      rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
      have hHmem := (Finset.mem_filter.mp hh).2
      have ha0 : a₀ = (a₀ * h) * h⁻¹ := by group
      exact ha₀H (ha0 ▸ H.mul_mem hmem (H.inv_mem hHmem))
  · have hD_bound : ∀ d : ℕ, 1 ≤ d → (d - 1) * (k - 0 - 2) ≤ (k + 0) * (k + 0 - 1) →
        2 * d < 3 * k := by
      intro d hd1 hd_prod
      rcases (by omega : k = 5 ∨ k = 6 ∨ 7 ≤ k) with rfl | rfl | hk7
      · by_contra hge
        have : 8 ≤ d := by omega
        have : 21 ≤ (d - 1) * 3 := by omega
        omega
      · by_contra hge
        have : 9 ≤ d := by omega
        have : 32 ≤ (d - 1) * 4 := by omega
        omega
      · have hpoly : 2 * (k + 0) * (k + 0 - 1) < (3 * k - 2) * (k - 0 - 2) := by
          simp only [Nat.add_zero, Nat.sub_zero]
          have hk1 : 1 ≤ k := by omega
          have hk2 : 2 ≤ k := by omega
          have h3k : 2 ≤ 3 * k := by omega
          zify [hk1, hk2, h3k] at hk7 ⊢
          nlinarith
        exact double_lt_three_mul_of_poly (by omega) hd1 hpoly hd_prod
    obtain ⟨H, b₀, hB_mem, hH_ge_k, hH_lt_2k, _⟩ :=
      coset_subgroup_of_card_distinctProdSet_le (A := A) (a := k) (t := 0)
        hA hk (by omega) hP1 hP2 hD_bound
    let := Classical.decPred (· ∈ H)
    let H_fin : Finset G := Finset.univ.filter (· ∈ H)
    have hH_ge_k' : k ≤ H_fin.card := by simpa [H_fin] using hH_ge_k
    have hH_lt_2k' : 2 * H_fin.card < 3 * k := by simpa [H_fin] using hH_lt_2k
    have hdvd : H_fin.card ∣ 2 * k := by
      have hd := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, hG] at hd
      exact hd
    rcases hdvd with ⟨q, hq⟩
    have hq_eq : q = 2 := by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | rfl | hq3
      · omega
      · omega
      · rfl
      · have : 3 * k ≤ H_fin.card * q := by
          calc 3 * k ≤ k * q := by rw [mul_comm 3 k]; exact Nat.mul_le_mul_left k hq3
            _ ≤ H_fin.card * q := Nat.mul_le_mul_right q hH_ge_k'
        omega
    rw [hq_eq, mul_comm] at hq
    have hH_two : 2 * H_fin.card = Fintype.card G := by omega
    refine ⟨H, hH_two, ?_⟩
    by_cases hb₀H : b₀ ∈ H
    · left
      intro x hx
      have heq : x = (x * b₀⁻¹) * b₀ := by group
      exact heq ▸ H.mul_mem (hB_mem x hx) hb₀H
    · right
      intro x hx hmem
      apply hb₀H
      have heq : b₀ = (x * b₀⁻¹)⁻¹ * x := by group
      exact heq ▸ H.mul_mem (H.inv_mem (hB_mem x hx)) hmem

/-- If `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and `|A₃| = d(G)`, then `S` contains a
length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_eq_d {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card = smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hle2d : Fintype.card G ≤ 2 * smallDavenport G
  · exact gao_of_max_count_le_three_of_card_le_two_mul_d S hlen hcnt hle2d
  · have h2d_lt : 2 * smallDavenport G < Fintype.card G := not_le.mp hle2d
    by_cases h1 : ∃ g : G, S.count g = 1
    · exact gao_of_max_count_le_three_of_card_three_eq_d_of_exists_count_one S hlen hcnt hA3 h1
    · push Not at h1
      by_cases hodd : Fintype.card G % 2 = 1
      · exact gao_of_max_count_le_three_of_card_three_eq_d_of_odd S hlen hcnt hA3 hodd
      · have heven : Fintype.card G % 2 = 0 := by omega
        by_cases hcard5 : Fintype.card G ≤ 5
        · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
        · have hcard6 : 6 ≤ Fintype.card G := by omega
          have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G hcard6
          let k := Fintype.card G / 2
          have hG2k : Fintype.card G = 2 * k := by omega
          have hk4 : 4 ≤ k := by omega
          by_cases hk_eq4 : k = 4
          · have hG8 : Fintype.card G = 8 := by omega
            have hd_le3 : smallDavenport G ≤ 3 := by omega
            exact gao_of_comm_le_five (comm_of_card_eight_of_smallDavenport_le_three hG8 hd_le3) S hlen
          · have hk5 : 5 ≤ k := by omega
            let A₁ : Finset G := S.toFinset
            let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
            let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
            obtain ⟨hsplit, _, hA21⟩ := sum_split_layers_three S hcnt
            have hA12 : A₁ = A₂ := by
              refine Finset.Subset.antisymm ?_ hA21
              intro x hx
              have hpos : 0 < S.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
              have hne1 : S.count x ≠ 1 := h1 x
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
            have hcard_sum := card_sum_layers_three S hlen hcnt
            change A₁.card + A₂.card + A₃.card = Fintype.card G + smallDavenport G at hcard_sum
            have hA₃c : A₃.card = smallDavenport G := hA3
            have hA₁_card : A₁.card = k := by
              rw [← hA12] at hcard_sum
              omega
            have hsplit12 : A₁.val + A₁.val + A₃.val ≤ S := by
              change A₁.val + A₂.val + A₃.val = S at hsplit
              rw [← hA12] at hsplit
              exact hsplit.le
            let P₁ := distinctProdSet (k - 1) A₁
            let P₂ := distinctProdSet (k - 2) A₁
            have hnot_d3 : ¬ IsD3Triple A₁ := fun hd => by
              have := d3Triple_card_eq_three hd
              omega
            have hP₁_ge : k ≤ P₁.card := by
              simpa [P₁, hA₁_card] using card_distinctProdSet_pred_ge A₁ (by omega) hnot_d3
            by_cases hP₁_gt : k + 1 ≤ P₁.card
            · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ :=
                exists_nodup_list_of_le_card A₃ (by omega : 2 ≤ A₃.card)
              obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ :=
                exists_mul_eq_of_card_add_gt (P := P₁) (Q := P₁) (L₃.prod)⁻¹ (by omega)
              have hprod : p₁ * p₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
              have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit12
                hp₁ hp₂ hL₃nd hL₃A hprod
              rwa [show (k - 1) + (k - 1) + L₃.length = Fintype.card G by omega] at hres
            · by_cases hP₂_gt : k + 1 ≤ P₂.card
              · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ :=
                  exists_nodup_list_of_le_card A₃ (by omega : 3 ≤ A₃.card)
                obtain ⟨p₁, hp₁, p₂, hp₂, hmul⟩ :=
                  exists_mul_eq_of_card_add_gt (P := P₂) (Q := P₁) (L₃.prod)⁻¹ (by omega)
                have hprod : p₁ * p₂ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
                have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit12
                  hp₁ hp₂ hL₃nd hL₃A hprod
                rwa [show (k - 2) + (k - 1) + L₃.length = Fintype.card G by omega] at hres
              · obtain ⟨H, hH_two, hA_coset⟩ :=
                  index_two_coset_of_card_distinctProdSet_sub_two_le_half hk5 hG2k hA₁_card
                    (not_lt.mp hP₁_gt) (not_lt.mp hP₂_gt)
                let := Classical.decPred (· ∈ H)
                have hS_coset : (∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H) := by
                  rcases hA_coset with hHall | hHnone
                  · exact Or.inl fun x hx => hHall x (Multiset.mem_toFinset.mpr hx)
                  · exact Or.inr fun x hx => hHnone x (Multiset.mem_toFinset.mpr hx)
                exact gao_of_max_count_le_three_of_subset_index_two_coset H hH_two S hlen hcnt hS_coset

/-- If `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and `|A₃| ≤ d(G)`, then `S` contains a
length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_le_d {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  by_cases hlt : (Finset.univ.filter (fun g : G => S.count g = 3)).card + 1 ≤ smallDavenport G
  · exact gao_of_max_count_le_three_of_card_three_le S hlen hcnt hlt
  · exact gao_of_max_count_le_three_of_card_three_eq_d S hlen hcnt (by omega)

/-- If `|G| ≤ 2 * d(G) + 2`, `|S| = s(G) + |G| - 1`, and `∀ g, S.count g ≤ 3`, then `S` contains
a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_card_le_two_mul_d_add_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hle : Fintype.card G ≤ 2 * smallDavenport G + 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hs : S.card = Fintype.card G + smallDavenport G := by
    rw [hlen, sConst_eq_smallDavenport_add_one]
    omega
  let A₃ : Finset G := Finset.univ.filter (fun g : G => S.count g = 3)
  have hsum_count : ∑ g : G, S.count g = S.card := multiset_sum_count_univ S
  have h3_le : 3 * A₃.card ≤ S.card := by
    have hsub : A₃.card * 3 ≤ ∑ g ∈ A₃, S.count g := by
      have h1 : ∑ _ ∈ A₃, 3 ≤ ∑ g ∈ A₃, S.count g :=
        Finset.sum_le_sum fun g hg => by rw [(Finset.mem_filter.mp hg).2]
      simpa [Finset.sum_const, smul_eq_mul] using h1
    have hle_univ : ∑ g ∈ A₃, S.count g ≤ ∑ g : G, S.count g :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [hsum_count] at hle_univ
    omega
  exact gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt (by change A₃.card ≤ smallDavenport G; omega)

/-- If `|S| = s(G) + |G| - 1`, `∀ g, S.count g ≤ 3`, and either `|A₃| ≤ d(G)` or the support
size `a₁ = |S.toFinset|` and excess `t = |A₃| - d(G)` satisfy the double-counting inequalities
stated in `hslack`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_three_of_slack_poly {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hslack :
      let a₁ := S.toFinset.card
      let A₃ := Finset.univ.filter (fun g : G => S.count g = 3)
      let t := A₃.card - smallDavenport G
      A₃.card ≤ smallDavenport G ∨
        (5 ≤ a₁ ∧ t + 2 < a₁ ∧
         2 * (a₁ + t) * (a₁ + t - 1) < (3 * a₁ - 2) * (a₁ - t - 2) ∧
         (a₁ + t) * (a₁ + t - 1) < (Fintype.card G - 1) * (a₁ - t - 2))) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  dsimp only at hslack
  rcases hslack with hle | ⟨ha₁5, ht_lt, hpoly1, hpoly2⟩
  · exact gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt hle
  · by_cases hle : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G
    · exact gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt hle
    · by_cases hcard5 : Fintype.card G ≤ 5
      · exact gao_of_comm_le_five (comm_of_card_le_five hcard5) S hlen
      · have hcard6 : 6 ≤ Fintype.card G := by omega
        have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G hcard6
        let A₁ : Finset G := S.toFinset
        let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
        let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
        let t := A₃.card - smallDavenport G
        change ¬ A₃.card ≤ smallDavenport G at hle
        have hA₃_eq : A₃.card = smallDavenport G + t := by
          change A₃.card = smallDavenport G + (A₃.card - smallDavenport G)
          omega
        have ht1 : 1 ≤ t := by
          change 1 ≤ A₃.card - smallDavenport G
          omega
        obtain ⟨hsplit, hA32, hA21⟩ := sum_split_layers_three S hcnt
        have hcard_sum := card_sum_layers_three S hlen hcnt
        change A₁.card + A₂.card + A₃.card = Fintype.card G + smallDavenport G at hcard_sum
        have hA₁₂_sum : A₁.card + A₂.card = Fintype.card G - t := by omega
        have hA₃_le_A₂ : A₃.card ≤ A₂.card := Finset.card_le_card hA32
        have hA₂_le_A₁ : A₂.card ≤ A₁.card := Finset.card_le_card hA21
        have hA₂_ge4 : 4 ≤ A₂.card := by omega
        have hsplit12 : A₁.val + A₂.val + A₃.val ≤ S := by
          change A₁.val + A₂.val + A₃.val = S at hsplit
          exact hsplit.le
        let P₁ := distinctProdSet (A₁.card - 1) A₁
        let P₂ := distinctProdSet (A₁.card - 2) A₁
        let Q₁ := distinctProdSet (A₂.card - 1) A₂
        have hnot_d3_1 : ¬ IsD3Triple A₁ := fun hd => by
          have := d3Triple_card_eq_three hd
          omega
        have hnot_d3_2 : ¬ IsD3Triple A₂ := fun hd => by
          have := d3Triple_card_eq_three hd
          omega
        have hP₁_ge : A₁.card ≤ P₁.card :=
          card_distinctProdSet_pred_ge A₁ (by omega) hnot_d3_1
        have hQ₁_ge : A₂.card ≤ Q₁.card :=
          card_distinctProdSet_pred_ge A₂ (by omega) hnot_d3_2
        by_cases hP₁_gt : A₁.card + t + 1 ≤ P₁.card
        · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ :=
            exists_nodup_list_of_le_card A₃ (by omega : t + 2 ≤ A₃.card)
          obtain ⟨p₁, hp₁, q₁, hq₁, hmul⟩ :=
            exists_mul_eq_of_card_add_gt (P := P₁) (Q := Q₁) (L₃.prod)⁻¹ (by omega)
          have hprod : p₁ * q₁ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
          have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit12
            hp₁ hq₁ hL₃nd hL₃A hprod
          rwa [show (A₁.card - 1) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
        · by_cases hP₂_gt : A₁.card + t + 1 ≤ P₂.card
          · obtain ⟨L₃, hL₃nd, hL₃A, hL₃len⟩ :=
              exists_nodup_list_of_le_card A₃ (by omega : t + 3 ≤ A₃.card)
            obtain ⟨p₁, hp₁, q₁, hq₁, hmul⟩ :=
              exists_mul_eq_of_card_add_gt (P := P₂) (Q := Q₁) (L₃.prod)⁻¹ (by omega)
            have hprod : p₁ * q₁ * L₃.prod = 1 := by rw [hmul, inv_mul_cancel]
            have hres := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit12
              hp₁ hq₁ hL₃nd hL₃A hprod
            rwa [show (A₁.card - 2) + (A₂.card - 1) + L₃.length = Fintype.card G by omega] at hres
          · obtain ⟨H, b₀, hB_mem, hH_ge_a, _, hH_poly⟩ :=
              coset_subgroup_of_card_distinctProdSet_le (A := A₁) (a := A₁.card) (t := t)
                rfl ha₁5 ht_lt (not_lt.mp hP₁_gt) (not_lt.mp hP₂_gt)
                (fun _ hd1 hd_prod => double_lt_three_mul_of_poly ht_lt hd1 hpoly1 hd_prod)
            let := Classical.decPred (· ∈ H)
            let H_fin : Finset G := Finset.univ.filter (· ∈ H)
            have hdvd : H_fin.card ∣ Fintype.card G := by
              have hd := Subgroup.card_subgroup_dvd_card H
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hd
              exact hd
            rcases hdvd with ⟨q, hq⟩
            rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | rfl | hq3
            · omega
            · rw [mul_one] at hq
              change Fintype.card G = H_fin.card at hq
              rw [← hq] at hH_poly
              exact absurd hH_poly (not_le.mpr hpoly2)
            · have hH_two : 2 * H_fin.card = Fintype.card G := by omega
              have hS_coset : (∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H) := by
                by_cases hb₀H : b₀ ∈ H
                · left
                  intro x hx
                  have hxA : x ∈ A₁ := Multiset.mem_toFinset.mpr hx
                  have heq : x = (x * b₀⁻¹) * b₀ := by group
                  exact heq ▸ H.mul_mem (hB_mem x hxA) hb₀H
                · right
                  intro x hx hmem
                  apply hb₀H
                  have hxA : x ∈ A₁ := Multiset.mem_toFinset.mpr hx
                  have heq : b₀ = (x * b₀⁻¹)⁻¹ * x := by group
                  exact heq ▸ H.mul_mem (H.inv_mem (hB_mem x hxA)) hmem
              exact gao_of_max_count_le_three_of_subset_index_two_coset H hH_two S hlen hcnt hS_coset
            · have h3le : 3 * A₁.card ≤ H_fin.card * q := by
                calc 3 * A₁.card ≤ 3 * H_fin.card := Nat.mul_le_mul_left 3 hH_ge_a
                  _ = H_fin.card * 3 := mul_comm 3 H_fin.card
                  _ ≤ H_fin.card * q := Nat.mul_le_mul_left H_fin.card hq3
              omega

private lemma slack_poly_of_case_slack {n d a t : ℕ}
    (ht : 1 ≤ t) (hd : 2 * t + 3 ≤ d) (ha : 8 * t + 5 ≤ a) (hna : a + d + 2 * t ≤ n) :
    5 ≤ a ∧ t + 2 < a ∧
      2 * (a + t) * (a + t - 1) < (3 * a - 2) * (a - t - 2) ∧
      (a + t) * (a + t - 1) < (n - 1) * (a - t - 2) := by
  have ht_le : t ≤ a := by omega
  have h2_sub : 2 ≤ a - t := by omega
  have hsum_pos : 1 ≤ a + t := by omega
  have h3a_ge : 2 ≤ 3 * a := by omega
  have hn_ge : 1 ≤ n := by omega
  have ha_ge5 : 5 ≤ a := by omega
  have ht_lt : t + 2 < a := by omega
  refine ⟨ha_ge5, ht_lt, ?_, ?_⟩
  · have hm : ((a - t - 2 : ℕ) : ℤ) = (a : ℤ) - (t : ℤ) - 2 := by omega
    zify [hsum_pos, h3a_ge] at ht ha ⊢
    rw [hm]
    nlinarith
  · have hm : ((a - t - 2 : ℕ) : ℤ) = (a : ℤ) - (t : ℤ) - 2 := by omega
    zify [hsum_pos, hn_ge] at ht hd ha hna ⊢
    rw [hm]
    nlinarith

/-- For any `t : ℕ` with `2 * t + 3 ≤ d(G)` and `17 * t + 9 ≤ |G|`, if `|S| = s(G) + |G| - 1`,
`∀ g, S.count g ≤ 3`, and `|A₃| ≤ d(G) + t`, then `S` contains a length-`|G|` product-one
submultiset. -/
theorem gao_of_max_count_le_three_of_card_three_le_add_slack {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3) {t : ℕ}
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G + t)
    (hd : 2 * t + 3 ≤ smallDavenport G) (hn : 17 * t + 9 ≤ Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  apply gao_of_max_count_le_three_of_slack_poly S hlen hcnt
  dsimp only
  by_cases hle : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G
  · exact Or.inl hle
  · right
    let A₁ : Finset G := S.toFinset
    let A₂ : Finset G := Finset.univ.filter (fun x : G => 2 ≤ S.count x)
    let A₃ : Finset G := Finset.univ.filter (fun x : G => S.count x = 3)
    change ¬ A₃.card ≤ smallDavenport G at hle
    change A₃.card ≤ smallDavenport G + t at hA3
    let t' := A₃.card - smallDavenport G
    obtain ⟨_, hA32, hA21⟩ := sum_split_layers_three S hcnt
    have hcard_sum := card_sum_layers_three S hlen hcnt
    change A₁.card + A₂.card + A₃.card = Fintype.card G + smallDavenport G at hcard_sum
    have hA₃_le_A₂ : A₃.card ≤ A₂.card := Finset.card_le_card hA32
    have hA₂_le_A₁ : A₂.card ≤ A₁.card := Finset.card_le_card hA21
    have ht'_pos : 1 ≤ t' := by change 1 ≤ A₃.card - smallDavenport G; omega
    have ht'_le : t' ≤ t := by change A₃.card - smallDavenport G ≤ t; omega
    have ha1_lo : 8 * t' + 5 ≤ A₁.card := by
      change 8 * (A₃.card - smallDavenport G) + 5 ≤ A₁.card
      omega
    have hd_lo : 2 * t' + 3 ≤ smallDavenport G := by omega
    have hna : A₁.card + smallDavenport G + 2 * t' ≤ Fintype.card G := by
      change A₁.card + smallDavenport G + 2 * (A₃.card - smallDavenport G) ≤ Fintype.card G
      omega
    exact slack_poly_of_case_slack ht'_pos hd_lo ha1_lo hna

section ProdLayersCollapse

open scoped Pointwise

/-- For a critical-length multiset `S` with `∀ g, S.count g ≤ 3` and no length-`|G|`
product-one submultiset, setting `A₁, A₂, A₃` to the multiplicity layers and
`t = |A₃| - d(G)` (automatically `≥ 1`), the restricted product sets
`P₁ = Π_{|A₁|-1}(A₁)`, `Q₁ = Π_{|A₂|-1}(A₂)`, and `R₃ = Π_{t+2}(A₃)` satisfy
`t + 3 ≤ |R₃|`, `|P₁ * Q₁| + t + 3 ≤ |G|`, `|P₁ * Q₁| + 3 ≤ |P₁| + |Q₁|`,
`2 * t + d(G) + 3 ≤ |G|`, and no element of `P₁ * Q₁` has a unique representation. -/
theorem prod_layers_collapse_of_not_hasLenProductOne_max_count_le_three
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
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
      ¬ (∀ p ∈ P₁, ∀ q ∈ Q₁, p * q = p₀ * q₀ → p = p₀ ∧ q = q₀) := by
  intro A₁ A₂ A₃ t P₁ Q₁ R₃
  have hcard6 : 6 ≤ Fintype.card G := by
    by_contra hlt
    exact hnone (gao_of_comm_le_five (comm_of_card_le_five (by omega)) S hlen)
  have hd3 : 3 ≤ smallDavenport G := three_le_smallDavenport_of_six_le_card G hcard6
  have hA₃_gt : smallDavenport G < A₃.card := by
    by_contra hle
    exact hnone (gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt (not_lt.mp hle))
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  obtain ⟨hsplit, hA32, hA21⟩ := sum_split_layers_three S hcnt
  have hcard_sum := card_sum_layers_three S hlen hcnt
  change A₁.card + A₂.card + A₃.card = Fintype.card G + smallDavenport G at hcard_sum
  have hA32_card : A₃.card ≤ A₂.card := Finset.card_le_card hA32
  have hA21_card : A₂.card ≤ A₁.card := Finset.card_le_card hA21
  have hP₁ : A₁.card ≤ P₁.card :=
    card_distinctProdSet_ge_of_four_le A₁ (by omega) le_rfl
  have hQ₁ : A₂.card ≤ Q₁.card :=
    card_distinctProdSet_ge_of_four_le A₂ (by omega) le_rfl
  have hR₃ : t + 3 ≤ R₃.card := by
    have h := card_distinctProdSet_ge_of_four_le A₃ (m := t + 3) (by omega) (by dsimp [t]; omega)
    simpa [R₃] using h
  have hdisj : Disjoint (P₁ * Q₁) (R₃.image Inv.inv) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_mul.mp hx1 with ⟨p₁, hp₁, q₁, hq₁, hpq⟩
    rcases Finset.mem_image.mp hx2 with ⟨r₃, hr₃, hrx⟩
    rcases mem_distinctProdSet.mp hr₃ with ⟨L₃, hL₃nd, hL₃A, hL₃len, hL₃prod⟩
    have hprod : p₁ * q₁ * L₃.prod = 1 := by
      rw [hpq, ← hrx, hL₃prod, inv_mul_cancel]
    have hsub := hasLenProductOneSubseq_of_distinctProdSet_mul_eq_one hsplit.le
      hp₁ hq₁ hL₃nd hL₃A hprod
    have hlen_eq : A₁.card - 1 + (A₂.card - 1) + L₃.length = Fintype.card G := by
      dsimp [t] at hL₃len
      omega
    exact hnone (hlen_eq ▸ hsub)
  have hunion : (P₁ * Q₁).card + (R₃.image Inv.inv).card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hR₃_inv : (R₃.image Inv.inv).card = R₃.card :=
    Finset.card_image_of_injective _ inv_injective
  have hPQ_bound : (P₁ * Q₁).card + t + 3 ≤ Fintype.card G := by omega
  have hPQ_collapse : (P₁ * Q₁).card + 3 ≤ P₁.card + Q₁.card := by omega
  have h2t : 2 * t + smallDavenport G + 3 ≤ Fintype.card G := by
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q₁.card)
    have hP₁_le : P₁.card ≤ (P₁ * Q₁).card := by
      rw [← Finset.card_image_of_injective P₁ (mul_left_injective q₀)]
      exact Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_mul.mpr ⟨p, hp, q₀, hq₀, rfl⟩
    dsimp [t] at hPQ_bound ⊢
    omega
  refine ⟨ht1, hR₃, hPQ_bound, hPQ_collapse, h2t, ?_⟩
  intro p₀ hp₀ q₀ hq₀ huniq
  have hkemp := kemperman_nonabelian P₁ Q₁ hp₀ hq₀ huniq
  omega

end ProdLayersCollapse

end GaoNonabelian
