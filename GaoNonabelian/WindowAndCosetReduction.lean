import GaoNonabelian.DeVosLemma
import Mathlib.Data.ZMod.Basic

/-!
# Window Extraction, Center-Power Multiplicity Bounds, and Coset Embedding

Establishes minimal-length `≤ s(G)` product-one window extraction, the center-power multiplicity
bound (`g ^ k₀ ∈ Z(G)`), coset embedding into `G × C_{|G|}`, and commutator-swap parity when
`[a, b]` is a central involution.
-/

namespace GaoNonabelian

section WindowExtraction

/-- Every nonempty product-one multiset over a finite group `G` contains a nonempty product-one
submultiset of cardinality at most `s(G)`. -/
theorem exists_minimal_productOne_card_le {G : Type*} [Group G] [Fintype G]
    {V : Multiset G} (hVne : V ≠ 0) (hVprod : IsProductOne V) :
    ∃ B ≤ V, B ≠ 0 ∧ IsProductOne B ∧ B.card ≤ sConst G := by
  classical
  have main : ∀ (m : ℕ) (B : Multiset G), B.card = m → B ≠ 0 → IsProductOne B →
      ∃ B' ≤ B, B' ≠ 0 ∧ IsProductOne B' ∧ B'.card ≤ sConst G := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hm hBne hBprod
      by_cases hle : B.card ≤ sConst G
      · exact ⟨B, le_rfl, hBne, hBprod, hle⟩
      · have hgt : sConst G < B.card := not_le.mp hle
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hBne
        have hBerase_card : sConst G ≤ (B.erase x).card := by
          rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]
          omega
        obtain ⟨B₁, hB₁le, hB₁ne, hB₁prod⟩ := sConst_spec hBerase_card
        have hB₁_le_B : B₁ ≤ B := hB₁le.trans (Multiset.erase_le x B)
        have hB₁_lt : B₁.card < m := by
          have h1 := Multiset.card_le_card hB₁le
          rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one, hm] at h1
          have hBpos : 0 < B.card := Multiset.card_pos.mpr hBne
          omega
        obtain ⟨B', hB'le, hB'ne, hB'prod, hB'card⟩ :=
          ih B₁.card hB₁_lt B₁ rfl hB₁ne hB₁prod
        exact ⟨B', hB'le.trans hB₁_le_B, hB'ne, hB'prod, hB'card⟩
  exact main V.card V rfl hVne hVprod

/-- Any multiset `W` over `G` of size at least `target + d(G)` contains a product-one
submultiset `U ≤ W` whose size lies in `[target, target + d(G)]`. -/
theorem extract_productOne_in_window {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ∀ (target : ℕ) (W : Multiset G),
      target + smallDavenport G ≤ W.card →
      ∃ U ≤ W, IsProductOne U ∧ target ≤ U.card ∧ U.card ≤ target + smallDavenport G := by
  intro target
  induction target using Nat.strong_induction_on with
  | ind target ih =>
    intro W hW
    by_cases ht0 : target = 0
    · subst ht0
      exact ⟨0, Multiset.zero_le W, isProductOne_zero, le_rfl, Nat.zero_le _⟩
    · have htpos : 0 < target := Nat.pos_of_ne_zero ht0
      have hs : sConst G ≤ W.card := by
        rw [sConst_eq_smallDavenport_add_one]
        omega
      obtain ⟨V, hVle, hVne, hVprod⟩ := sConst_spec hs
      obtain ⟨B, hBle_V, hBne, hBprod, hBcard⟩ := exists_minimal_productOne_card_le hVne hVprod
      have hBle : B ≤ W := hBle_V.trans hVle
      have hBpos : 0 < B.card := Multiset.card_pos.mpr hBne
      rw [sConst_eq_smallDavenport_add_one] at hBcard
      by_cases hdone : target ≤ B.card
      · refine ⟨B, hBle, hBprod, hdone, ?_⟩
        omega
      · have hBlt : B.card < target := not_le.mp hdone
        have hrem_lt : target - B.card < target := by omega
        have hrem_card : (target - B.card) + smallDavenport G ≤ (W - B).card := by
          rw [Multiset.card_sub hBle]
          omega
        obtain ⟨U₂, hU₂le, hU₂prod, hU₂lo, hU₂hi⟩ :=
          ih (target - B.card) hrem_lt (W - B) hrem_card
        refine ⟨B + U₂, ?_, isProductOne_add hBprod hU₂prod, ?_, ?_⟩
        · have hWB : B + (W - B) = W := by rw [add_comm, Multiset.sub_add_cancel hBle]
          exact (add_le_add le_rfl hU₂le).trans_eq hWB
        · rw [Multiset.card_add]
          omega
        · rw [Multiset.card_add]
          omega

end WindowExtraction

section CenterQuotientMultiplicity

private theorem list_flatMap_center_pow_prod {G : Type*} [Group G]
    {g : G} {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_center : g ^ k₀ ∈ Subgroup.center G) :
    ∀ L : List G,
      (L.flatMap (fun w => (g * w) :: List.replicate (k₀ - 1) g)).prod =
        g ^ (L.length * k₀) * ((g ^ (k₀ - 1))⁻¹ * L.prod * g ^ (k₀ - 1))
  | [] => by simp
  | w :: rest => by
    have ih := list_flatMap_center_pow_prod hk₀_pos hk₀_center rest
    rw [List.flatMap_cons, List.prod_append, List.prod_cons, List.prod_replicate,
      List.length_cons, ih]
    have hk0_eq : g * g ^ (k₀ - 1) = g ^ k₀ := by
      calc
        g * g ^ (k₀ - 1) = g ^ 1 * g ^ (k₀ - 1) := by rw [pow_one]
        _ = g ^ (1 + (k₀ - 1)) := (pow_add g 1 (k₀ - 1)).symm
        _ = g ^ k₀ := by congr 1; omega
    have hpow : g * w * g ^ (k₀ - 1) =
        g ^ k₀ * ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) := by
      calc
        g * w * g ^ (k₀ - 1)
            = (g * g ^ (k₀ - 1)) * ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) := by group
        _ = g ^ k₀ * ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) := by rw [hk0_eq]
    have hcomm : ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) * g ^ (rest.length * k₀) =
        g ^ (rest.length * k₀) * ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) := by
      have hc : g ^ (rest.length * k₀) ∈ Subgroup.center G := by
        rw [mul_comm, pow_mul]
        exact Subgroup.pow_mem _ hk₀_center rest.length
      exact Subgroup.mem_center_iff.mp hc ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1))
    have hpow_tot : g ^ k₀ * g ^ (rest.length * k₀) = g ^ ((rest.length + 1) * k₀) := by
      rw [← pow_add, Nat.add_mul, one_mul, add_comm k₀]
    rw [hpow, mul_assoc (g ^ k₀),
      ← mul_assoc ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) (g ^ (rest.length * k₀)),
      hcomm]
    calc
      g ^ k₀ * (g ^ (rest.length * k₀) * ((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) *
          ((g ^ (k₀ - 1))⁻¹ * rest.prod * g ^ (k₀ - 1)))
          = (g ^ k₀ * g ^ (rest.length * k₀)) *
              (((g ^ (k₀ - 1))⁻¹ * w * g ^ (k₀ - 1)) *
                ((g ^ (k₀ - 1))⁻¹ * rest.prod * g ^ (k₀ - 1))) := by group
      _ = g ^ ((rest.length + 1) * k₀) *
            ((g ^ (k₀ - 1))⁻¹ * (w * rest.prod) * g ^ (k₀ - 1)) := by
            rw [hpow_tot]
            group

private theorem coe_flatMap_center_pow {G : Type*} [Mul G] (g : G) (k₀ : ℕ) (L : List G) :
    ((L.flatMap (fun w => (g * w) :: List.replicate (k₀ - 1) g) : List G) : Multiset G) =
      (L : Multiset G).map (g * ·) + Multiset.replicate (L.length * (k₀ - 1)) g := by
  induction L with
  | nil => simp
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      Multiset.coe_replicate, Multiset.map_cons]
    rw [ih, Nat.add_mul, one_mul, add_comm (rest.length * (k₀ - 1)), Multiset.replicate_add]
    simp only [← Multiset.singleton_add]
    ac_rfl

/-- Center-power multiplicity criterion: if `S : Multiset G` has size `s(G) + |G| - 1` and some
`g : G` with `g ^ k₀ ∈ Z(G)` (`0 < k₀`, `k₀ ∣ |G|`) satisfies `S.count g ≥ |G| + d(G) - |G| / k₀`,
then `S` contains a product-one submultiset of size `|G|`. -/
theorem center_quotient_multiplicity_gao {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {g : G} {k₀ : ℕ}
    (hk₀_pos : 0 < k₀) (hk₀_dvd : k₀ ∣ Fintype.card G)
    (hk₀_center : g ^ k₀ ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hcount : Fintype.card G + smallDavenport G - Fintype.card G / k₀ ≤ S.count g) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  let h := S.count g
  have hn_pos : 0 < n := Fintype.card_pos
  by_cases hn_le_h : n ≤ h
  · refine ⟨Multiset.replicate n g, ?_, by simp [n], isProductOne_replicate_card g⟩
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = g
    · subst hx
      simpa using hn_le_h
    · simp [Multiset.count_replicate, Ne.symm hx]
  · have hh_lt_n : h < n := not_le.mp hn_le_h
    have hrep_le : Multiset.replicate h g ≤ S := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = g
      · subst hx
        simp [h]
      · simp [Multiset.count_replicate, Ne.symm hx]
    let V : Multiset G := S - Multiset.replicate h g
    have hSV : V + Multiset.replicate h g = S := Multiset.sub_add_cancel hrep_le
    have hVcard : V.card = (n - h) + smallDavenport G := by
      change (S - Multiset.replicate h g).card = (n - h) + smallDavenport G
      rw [Multiset.card_sub hrep_le, Multiset.card_replicate, hcard,
        sConst_eq_smallDavenport_add_one]
      dsimp [n]
      omega
    let W : Multiset G := V.map (g⁻¹ * ·)
    have hWcard : (n - h) + smallDavenport G ≤ W.card := by
      simp [W, hVcard]
    obtain ⟨U, hUle, hUprod, hUlo, hUhi⟩ :=
      extract_productOne_in_window (n - h) W hWcard
    have hndiv_le : n + smallDavenport G - h ≤ n / k₀ := by
      change n + smallDavenport G - n / k₀ ≤ h at hcount
      have hdiv_le_n : n / k₀ ≤ n := Nat.div_le_self n k₀
      omega
    have hUle_div : U.card ≤ n / k₀ := by omega
    have hUk0_le_n : U.card * k₀ ≤ n := by
      calc
        U.card * k₀ ≤ (n / k₀) * k₀ := Nat.mul_le_mul_right k₀ hUle_div
        _ = n := Nat.div_mul_cancel hk₀_dvd
    rcases hUprod with ⟨L, hLcoe, hLprod⟩
    have hLlen : L.length = U.card := by simpa using congrArg Multiset.card hLcoe
    let t := L.length
    let M : List G :=
      (L.flatMap (fun w => (g * w) :: List.replicate (k₀ - 1) g)) ++
        List.replicate (n - t * k₀) g
    have hMcoe : (M : Multiset G) = U.map (g * ·) + Multiset.replicate (n - t) g := by
      dsimp [M]
      rw [← Multiset.coe_add, coe_flatMap_center_pow, hLcoe, Multiset.coe_replicate,
        add_assoc, ← Multiset.replicate_add]
      congr 2
      have hk1 : t + t * (k₀ - 1) = t * k₀ := by
        calc
          t + t * (k₀ - 1) = t * 1 + t * (k₀ - 1) := by rw [mul_one]
          _ = t * (1 + (k₀ - 1)) := (Nat.mul_add t 1 (k₀ - 1)).symm
          _ = t * k₀ := by congr 1; omega
      have htk : t * k₀ ≤ n := by simpa [t, hLlen] using hUk0_le_n
      have ht_le_n : t ≤ n := by
        calc
          t = t * 1 := (mul_one t).symm
          _ ≤ t * k₀ := Nat.mul_le_mul_left t hk₀_pos
          _ ≤ n := htk
      change t * (k₀ - 1) + (n - t * k₀) = n - t
      omega
    have hMcard : (M : Multiset G).card = n := by
      rw [hMcoe, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      have htk : t * k₀ ≤ n := by simpa [t, hLlen] using hUk0_le_n
      have ht_le_n : t ≤ n := by
        calc
          t = t * 1 := (mul_one t).symm
          _ ≤ t * k₀ := Nat.mul_le_mul_left t hk₀_pos
          _ ≤ n := htk
      omega
    have hMle : (M : Multiset G) ≤ S := by
      rw [hMcoe, ← hSV]
      refine add_le_add ?_ ?_
      · have h1 := Multiset.map_le_map (f := (g * ·)) hUle
        have h2 : W.map (g * ·) = V := by
          dsimp [W]
          rw [Multiset.map_map]
          simp
        rwa [h2] at h1
      · rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = g
        · subst hx
          simp only [Multiset.count_replicate, ↓reduceIte]
          omega
        · simp [Multiset.count_replicate, Ne.symm hx]
    have hMprod : M.prod = 1 := by
      dsimp [M]
      rw [List.prod_append, list_flatMap_center_pow_prod hk₀_pos hk₀_center, hLprod,
        mul_one, inv_mul_cancel, mul_one, List.prod_replicate, ← pow_add]
      have htk : t * k₀ ≤ n := by simpa [t, hLlen] using hUk0_le_n
      have hpow_n : t * k₀ + (n - t * k₀) = n := Nat.add_sub_cancel' htk
      rw [hpow_n]
      exact pow_card_eq_one
    exact ⟨(M : Multiset G), hMle, hMcard, ⟨M, rfl, hMprod⟩⟩

end CenterQuotientMultiplicity

section CosetEmbedding

private theorem list_prod_fst_snd {α β : Type*} [Monoid α] [Monoid β] :
    ∀ L : List (α × β), L.prod = ((L.map Prod.fst).prod, (L.map Prod.snd).prod)
  | [] => rfl
  | p :: rest => by
    rcases p with ⟨a, b⟩
    simp only [List.prod_cons, List.map_cons, list_prod_fst_snd rest]
    rfl

/-- Coset-embedding equivalence: a multiset `S` of size `s(G) + |G| - 1` contains a length-`|G|`
product-one submultiset in `G` iff its image under `g ↦ (g, ofAdd 1)` in
`G × Multiplicative (ZMod |G|)` contains a nonempty product-one submultiset. -/
theorem hasLenProductOneSubseq_of_coset_productOne_in_prod_zmod {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} (hScard_lt : S.card < 2 * Fintype.card G)
    (hne : HasNonemptyProductOneSubseq
      (S.map (fun g => (g, Multiplicative.ofAdd (1 : ZMod (Fintype.card G)))))) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  let f : G → G × Multiplicative (ZMod n) := fun g => (g, Multiplicative.ofAdd (1 : ZMod n))
  have hn_pos : 0 < n := Fintype.card_pos
  rcases hne with ⟨U, hUle, hUne, ⟨L', hL'coe, hL'prod⟩⟩
  let T : Multiset G := U.map Prod.fst
  have hTle : T ≤ S := by
    have h1 := Multiset.map_le_map (f := Prod.fst) hUle
    have h2 : (S.map f).map Prod.fst = S := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun x _ => rfl).trans (Multiset.map_id S)
    rwa [h2] at h1
  have hTcard_eq : T.card = L'.length := by simp [T, ← hL'coe]
  have hTpos : 0 < T.card := by
    have := Multiset.card_pos.mpr hUne
    simpa [T] using this
  have hsnd_rep : L'.map Prod.snd =
      List.replicate L'.length (Multiplicative.ofAdd (1 : ZMod n)) := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map Prod.snd, ?_⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨p, hpL', rfl⟩
    have hpU : p ∈ U := hL'coe ▸ Multiset.mem_coe.mpr hpL'
    have hpS : p ∈ S.map f := Multiset.mem_of_le hUle hpU
    rcases Multiset.mem_map.mp hpS with ⟨g, _, rfl⟩
    rfl
  have hsnd_prod : (L'.map Prod.snd).prod = 1 := by
    have h := congrArg Prod.snd hL'prod
    rw [list_prod_fst_snd] at h
    exact h
  rw [hsnd_rep, List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hsnd_prod
  have hcast0 : (L'.length : ZMod n) = 0 := Multiplicative.ofAdd.injective hsnd_prod
  have hdvd : n ∣ L'.length := (ZMod.natCast_eq_zero_iff L'.length n).mp hcast0
  rcases hdvd with ⟨q, hq⟩
  have hT_le_S : T.card ≤ S.card := Multiset.card_le_card hTle
  have hnq : n * q < n * 2 := by omega
  have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hnq
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have hq1 : q = 1 := by omega
  subst hq1
  have hTcard : T.card = n := by omega
  refine ⟨T, hTle, hTcard, ⟨L'.map Prod.fst, ?_, ?_⟩⟩
  · rw [← Multiset.map_coe, hL'coe]
  · have h := congrArg Prod.fst hL'prod
    rw [list_prod_fst_snd] at h
    exact h

theorem gao_iff_coset_productOne_in_prod_zmod {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1) :
    HasLenProductOneSubseq (Fintype.card G) S ↔
      HasNonemptyProductOneSubseq
        (S.map (fun g => (g, Multiplicative.ofAdd (1 : ZMod (Fintype.card G))))) := by
  let n := Fintype.card G
  let f : G → G × Multiplicative (ZMod n) := fun g => (g, Multiplicative.ofAdd (1 : ZMod n))
  have hn_pos : 0 < n := Fintype.card_pos
  constructor
  · rintro ⟨T, hTle, hTcard, ⟨L, hLcoe, hLprod⟩⟩
    refine ⟨T.map f, Multiset.map_le_map hTle, ?_, ⟨L.map f, ?_, ?_⟩⟩
    · intro h0
      have hc := congrArg Multiset.card h0
      simp only [Multiset.card_map, Multiset.card_zero] at hc
      omega
    · rw [← Multiset.map_coe, hLcoe]
    · rw [list_prod_fst_snd, List.map_map, List.map_map]
      have hfst : L.map (Prod.fst ∘ f) = L := by
        clear hTle hTcard hLcoe hLprod
        induction L with
        | nil => simp
        | cons x xs ih => simp [f, ih]
      have hsnd : L.map (Prod.snd ∘ f) =
          List.replicate L.length (Multiplicative.ofAdd (1 : ZMod n)) := by
        clear hTle hTcard hLcoe hLprod hfst
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, Function.comp_apply, f, List.length_cons,
            List.replicate_succ]
          exact congrArg (Multiplicative.ofAdd (1 : ZMod n) :: ·) ih
      rw [hfst, hsnd, List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      have hLlen : L.length = n := by simpa [← hLcoe] using hTcard
      rw [hLlen, ZMod.natCast_self, ofAdd_zero, hLprod]
      rfl
  · exact hasLenProductOneSubseq_of_coset_productOne_in_prod_zmod (by
      have hsle : sConst G ≤ Fintype.card G := sConst_le_card
      omega)

end CosetEmbedding

section AbelianSubgroupAndCommutator

/-- For any subgroup `H` of a finite group `G`, `d(H) ≤ d(G)`. -/
theorem smallDavenport_le_of_subgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] : smallDavenport H ≤ smallDavenport G := by
  classical
  obtain ⟨T, hTcard, hTfree⟩ := exists_productOneFree_of_card_smallDavenport (G := H)
  let S : Multiset G := T.map Subtype.val
  have hScard : S.card = smallDavenport H := by simp [S, hTcard]
  rw [← hScard]
  apply le_smallDavenport_of_exists
  rintro ⟨U, hUle, hUne, hUprod⟩
  have hV : ∃ V ≤ T, V.map Subtype.val = U := by
    clear hUprod hUne hTcard hTfree hScard
    induction U using Multiset.induction generalizing T with
    | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
    | @cons x s ih =>
      have hx : x ∈ T.map Subtype.val := Multiset.mem_of_le hUle (Multiset.mem_cons_self x s)
      obtain ⟨n, hnT, rfl⟩ := Multiset.mem_map.mp hx
      have hsle : s ≤ (T.erase n).map Subtype.val := by
        have hcons_eq : (↑n : G) ::ₘ (T.erase n).map Subtype.val = T.map Subtype.val := by
          rw [← Multiset.map_cons, Multiset.cons_erase hnT]
        rw [Multiset.le_iff_count]
        intro y
        have hcnt := Multiset.le_iff_count.mp hUle y
        have hcnt2 := congrArg (Multiset.count y) hcons_eq
        simp only [Multiset.count_cons] at hcnt hcnt2
        change s.count y + (if y = ↑n then 1 else 0) ≤ (T.map Subtype.val).count y at hcnt
        have hcnt2' : (T.map Subtype.val).count y =
            ((T.erase n).map Subtype.val).count y + (if y = ↑n then 1 else 0) := hcnt2.symm
        omega
      obtain ⟨V₀, hV₀le, hV₀map⟩ := ih (T.erase n) hsle
      refine ⟨n ::ₘ V₀, ?_, ?_⟩
      · rw [← Multiset.cons_erase hnT]
        exact Multiset.cons_le_cons n hV₀le
      · simp [hV₀map]
  obtain ⟨V, hVle, hVmap⟩ := hV
  have hVne : V ≠ 0 := by
    intro h0
    apply hUne
    rw [← hVmap, h0, Multiset.map_zero]
  have hUsub : ∀ x ∈ U, x ∈ H := by
    intro x hx
    have hx' : x ∈ S := Multiset.mem_of_le hUle hx
    obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp hx'
    exact n.2
  have hVprod : IsProductOne V := by
    rcases hUprod with ⟨L, hLcoe, hLprod⟩
    have hLmem : ∀ x ∈ L, x ∈ H := fun x hx => hUsub x (hLcoe ▸ Multiset.mem_coe.mpr hx)
    let LH : List H := L.pmap (fun x hx => ⟨x, hx⟩) hLmem
    refine ⟨LH, ?_, ?_⟩
    · apply Multiset.map_injective Subtype.coe_injective
      rw [hVmap, ← hLcoe]
      simp [LH, List.map_pmap]
    · apply Subtype.ext
      have hcoe_prod : ∀ (M : List H), (M.map Subtype.val).prod = (M.prod : G) := by
        intro M
        induction M with
        | nil => simp
        | cons a rest ih =>
          rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
          rfl
      have hL_eq : LH.map Subtype.val = L := by
        dsimp [LH]
        rw [List.map_pmap]
        simp
      rw [← hcoe_prod LH, hL_eq, hLprod]
      rfl
  exact hTfree ⟨V, hVle, hVne, hVprod⟩

/-- If `S : Multiset G` has length `s(G) + |G| - 1` and every element of `S` lies in a commutative
subgroup `H ≤ G`, then `S` contains a product-one submultiset of size `|G|`. -/
theorem gao_of_subset_abelian_subgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (hcomm : ∀ a b : H, a * b = b * a)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hsub : ∀ x ∈ S, x ∈ H) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  classical
  let : Fintype H := Subtype.fintype (· ∈ H)
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  have hdvd : Fintype.card H ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  rcases hdvd with ⟨q, hq⟩
  obtain ⟨SH, hSHmap⟩ := multiset_lift_subtype (· ∈ H) S hsub
  have hSH_eq : SH.card = S.card := by
    simp [← hSHmap]
  have hd_le : smallDavenport H ≤ smallDavenport G := smallDavenport_le_of_subgroup H
  have hSHcard : Fintype.card H * q + smallDavenport H ≤ SH.card := by
    rw [hSH_eq, hcard, sConst_eq_smallDavenport_add_one, hq]
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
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
        rw [gao_theorem_abelian H, sConst_eq_smallDavenport_add_one]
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
  · exact (Multiset.map_le_map (f := H.subtype) hUle).trans_eq (by rw [← hSHmap]; rfl)
  · simp [hUcard, hq]

private theorem list_perm_prod_eq_or_mul_c {G : Type*} [Group G]
    {c : G} (hcZ : c ∈ Subgroup.center G) (hc2 : c * c = 1)
    (hcomm : ∀ a b : G, a * b = b * a ∨ a * b = c * (b * a)) :
    ∀ {L₁ L₂ : List G}, L₁.Perm L₂ → L₁.prod = L₂.prod ∨ L₁.prod = c * L₂.prod
  | _, _, List.Perm.nil => Or.inl rfl
  | x :: _, _ :: tail₂, List.Perm.cons _ hp => by
    rcases list_perm_prod_eq_or_mul_c hcZ hc2 hcomm hp with h | h
    · left
      simp only [List.prod_cons, h]
    · right
      simp only [List.prod_cons, h]
      have hcx : x * c = c * x := Subgroup.mem_center_iff.mp hcZ x
      calc
        x * (c * tail₂.prod) = (x * c) * tail₂.prod := (mul_assoc x c tail₂.prod).symm
        _ = (c * x) * tail₂.prod := by rw [hcx]
        _ = c * (x * tail₂.prod) := mul_assoc c x tail₂.prod
  | _, _, List.Perm.swap a b l => by
    simp only [List.prod_cons]
    rcases hcomm b a with h | h
    · left
      rw [← mul_assoc b a l.prod, h, mul_assoc]
    · right
      rw [← mul_assoc b a l.prod, h, mul_assoc, mul_assoc]
  | _, _, List.Perm.trans hp₁ hp₂ => by
    rcases list_perm_prod_eq_or_mul_c hcZ hc2 hcomm hp₁ with h1 | h1 <;>
    rcases list_perm_prod_eq_or_mul_c hcZ hc2 hcomm hp₂ with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2]
    · left
      rw [h1, h2, ← mul_assoc, hc2, one_mul]

/-- **Commutator-Swap Lemma** for groups with central commutator of order dividing `2`
(including all extraspecial 2-groups `2^{1+2k}_±` and all groups with `[G : Z(G)] = 4`):
if `T` contains a non-commuting pair `{u, v}`, then `T` is product-one iff some ordering of `T`
multiplies to `1` or `c`. -/
theorem commutator_order_two_productOne_iff {G : Type*} [Group G]
    {c : G} (hcZ : c ∈ Subgroup.center G) (hc2 : c * c = 1)
    (hcomm : ∀ a b : G, a * b = b * a ∨ a * b = c * (b * a))
    {T : Multiset G} {u v : G}
    (huv_le : ({u, v} : Multiset G) ≤ T) (huv_ne : u * v ≠ v * u) :
    IsProductOne T ↔ ∃ L : List G, (L : Multiset G) = T ∧ (L.prod = 1 ∨ L.prod = c) := by
  constructor
  · rintro ⟨L, hLcoe, hLprod⟩
    exact ⟨L, hLcoe, Or.inl hLprod⟩
  · rintro ⟨L, hLcoe, h1 | hc⟩
    · exact ⟨L, hLcoe, h1⟩
    · classical
      let R : Multiset G := T - ({u, v} : Multiset G)
      have hTR : ({u, v} : Multiset G) + R = T := by
        rw [add_comm]
        exact Multiset.sub_add_cancel huv_le
      obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep R
      have hL₀coe : (L₀ : Multiset G) = R := hL₀
      have hcoe_uv : ((u :: v :: L₀ : List G) : Multiset G) = T := by
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, hL₀coe, ← hTR, Multiset.insert_eq_cons,
          Multiset.cons_add, Multiset.singleton_add]
      have hcoe_vu : ((v :: u :: L₀ : List G) : Multiset G) = T := by
        rw [← Multiset.cons_coe, ← Multiset.cons_coe, hL₀coe, ← hTR, Multiset.insert_eq_cons,
          Multiset.cons_swap, Multiset.cons_add, Multiset.singleton_add]
      have hperm : (u :: v :: L₀).Perm L := Multiset.coe_eq_coe.mp (hcoe_uv.trans hLcoe.symm)
      rcases list_perm_prod_eq_or_mul_c hcZ hc2 hcomm hperm with huv_eq | huv_c
      · have huv_is_c : (u :: v :: L₀).prod = c := huv_eq.trans hc
        have hvu_swap : v * u = c * (u * v) := by
          rcases hcomm v u with h | h
          · exact absurd h.symm huv_ne
          · exact h
        have hvu_prod : (v :: u :: L₀).prod = 1 := by
          simp only [List.prod_cons] at huv_is_c ⊢
          calc
            v * (u * L₀.prod) = (v * u) * L₀.prod := by group
            _ = (c * (u * v)) * L₀.prod := by rw [hvu_swap]
            _ = c * (u * (v * L₀.prod)) := by group
            _ = c * c := by rw [huv_is_c]
            _ = 1 := hc2
        exact ⟨v :: u :: L₀, hcoe_vu, hvu_prod⟩
      · have huv_prod : (u :: v :: L₀).prod = 1 := by
          rw [huv_c, hc, hc2]
        exact ⟨u :: v :: L₀, hcoe_uv, huv_prod⟩

end AbelianSubgroupAndCommutator

end GaoNonabelian
