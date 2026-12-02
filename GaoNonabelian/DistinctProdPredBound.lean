import GaoNonabelian.FullCosetBound

/-!
# Distinct-Element Product Lower Bound (`card_distinctProdSet_pred_ge`)

For a group `G` (finite or infinite) and a finite nonempty subset `A : Finset G` (`1 ≤ A.card`):
1. `card_distinctProdSet_pred_ge`: if `1 ≤ A.card` and `¬ IsD3Triple A`, then
   `A.card ≤ (distinctProdSet (A.card - 1) A).card`.
2. `card_distinctProdSet_pred_ge_sub_one`: if `1 ≤ A.card`, then
   `A.card - 1 ≤ (distinctProdSet (A.card - 1) A).card`.
-/

namespace GaoNonabelian

open scoped Pointwise commutatorElement

/-! ## Distinct-Element Product Lower Bound `|Σ_{k-1}(A)| ≥ k` -/

section DistinctProdPredBound

private lemma d3_distinct {G : Type*} [Group G] (a : G) {h : G}
    (hh1 : h ≠ 1) (hh3 : h ^ 3 = 1) :
    a ≠ a * h ∧ a ≠ a * h ^ 2 ∧ a * h ≠ a * h ^ 2 := by
  have hh2_ne1 : h ^ 2 ≠ 1 := fun hh2 => hh1 (by
    have h1 : h = h * h ^ 2 := by rw [hh2, mul_one]
    rwa [← pow_succ' h 2, hh3] at h1)
  refine ⟨fun heq => hh1 (mul_left_cancel (a := a) (by simpa using heq.symm)),
    fun heq => hh2_ne1 (mul_left_cancel (a := a) (by simpa using heq.symm)),
    fun heq => hh1 ?_⟩
  have h1 : h = h * h := by simpa [sq] using mul_left_cancel heq
  exact mul_left_cancel (a := h) (by simpa using h1.symm)

private lemma card_d3_mul_ge_three {G : Type*} [Group G] [DecidableEq G]
    (x h : G) (hh1 : h ≠ 1) (hh3 : h ^ 3 = 1) (V : Finset G) (hV2 : 2 ≤ V.card) :
    3 ≤ (({x, x * h} : Finset G).biUnion fun u => V.image (u * ·)).card := by
  by_contra hlt
  have hle2 : (({x, x * h} : Finset G).biUnion fun u => V.image (u * ·)).card ≤ 2 := by omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  obtain ⟨v₂, hv₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₁]; omega : 0 < (V.erase v₁).card)
  have hne_v : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂').1.symm
  have hv₂ : v₂ ∈ V := Finset.mem_of_mem_erase hv₂'
  let P : Finset G := ({x, x * h} : Finset G).biUnion fun u => V.image (u * ·)
  let S₁ : Finset G := {x * v₁, (x * h) * v₁}
  let S₂ : Finset G := {x * v₂, (x * h) * v₂}
  have hS₁_sub : S₁ ⊆ P := by
    intro z hz
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_biUnion.mpr ⟨_, by simp, Finset.mem_image_of_mem _ hv₁⟩
  have hS₂_sub : S₂ ⊆ P := by
    intro z hz
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_biUnion.mpr ⟨_, by simp, Finset.mem_image_of_mem _ hv₂⟩
  have hne1 : x * v₁ ≠ (x * h) * v₁ := fun heq => hh1 (by
    have := mul_right_cancel heq
    exact (mul_left_cancel (a := x) (by simpa using this)).symm)
  have hne2 : x * v₂ ≠ (x * h) * v₂ := fun heq => hh1 (by
    have := mul_right_cancel heq
    exact (mul_left_cancel (a := x) (by simpa using this)).symm)
  have hS₁_eq : S₁ = P := Finset.eq_of_subset_of_card_le hS₁_sub (by rw [Finset.card_pair hne1]; exact hle2)
  have hS₂_eq : S₂ = P := Finset.eq_of_subset_of_card_le hS₂_sub (by rw [Finset.card_pair hne2]; exact hle2)
  have h1in : x * v₁ ∈ S₂ := hS₂_eq ▸ hS₁_eq ▸ (by simp [S₁])
  have h2in : (x * h) * v₁ ∈ S₂ := hS₂_eq ▸ hS₁_eq ▸ (by simp [S₁])
  simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at h1in h2in
  have hneq_a : x * v₁ ≠ x * v₂ := fun heq => hne_v (mul_left_cancel heq)
  have hneq_b : (x * h) * v₁ ≠ (x * h) * v₂ := fun heq => hne_v (mul_left_cancel heq)
  have hvh₁ : x * v₁ = (x * h) * v₂ := h1in.resolve_left hneq_a
  have hvh₂ : (x * h) * v₁ = x * v₂ := h2in.resolve_right hneq_b
  have heq1 : v₁ = h * v₂ := mul_left_cancel (a := x) (by simpa [mul_assoc] using hvh₁)
  have heq2 : h * v₁ = v₂ := mul_left_cancel (a := x) (by simpa [mul_assoc] using hvh₂)
  have hh2 : h ^ 2 = 1 := mul_right_cancel (b := v₂) (by
    rw [sq, mul_assoc, ← heq1, heq2, one_mul])
  have h1 : h = h * h ^ 2 := by rw [hh2, mul_one]
  rw [← pow_succ' h 2, hh3] at h1
  exact hh1 h1

private lemma d3_pair_eq_of_set_eq {G : Type*} [Group G]
    (h : G) (hh1 : h ≠ 1) (hh3 : h ^ 3 = 1) (y₁ y₂ : G)
    (heq : ({y₁, y₁ * h} : Set G) = {y₂, y₂ * h}) : y₁ = y₂ := by
  have hy1 : y₁ ∈ ({y₂, y₂ * h} : Set G) := heq ▸ Set.mem_insert y₁ _
  rcases hy1 with rfl | h12
  · rfl
  · exfalso
    have hy1h : y₂ * h * h ∈ ({y₂, y₂ * h} : Set G) := by
      have hm : y₁ * h ∈ ({y₂, y₂ * h} : Set G) := heq ▸ Set.mem_insert_of_mem _ rfl
      have hm' : y₁ * h = y₂ ∨ y₁ * h = y₂ * h := hm
      rw [h12] at hm'
      exact hm'
    rcases hy1h with hback | hself
    · have hh2 : h ^ 2 = 1 := mul_left_cancel (a := y₂) (by simpa [sq, mul_assoc] using hback)
      have h1 : h = h * h ^ 2 := by rw [hh2, mul_one]
      rw [← pow_succ' h 2, hh3] at h1
      exact hh1 h1
    · have hh1' : h = 1 := mul_left_cancel (a := y₂ * h) (by simpa [mul_assoc] using hself)
      exact hh1 hh1'

/-- **Step A**: A counterexample `|Π_{k-1}(A)| < k` (`k ≥ 4`) forces exact cardinality `k - 1`
and `Π_{k-2}(A \ {a}) * a = X = a * Π_{k-2}(A \ {a})` for every `a ∈ A`, so `K = ⟨A⟩` normalizes `X`. -/
private lemma stepA_conj_invar {G : Type u} [Group G] [DecidableEq G]
    {k : ℕ} (hk4 : 4 ≤ k) (A : Finset G) (hAcard : A.card = k) (_hnot : ¬ IsD3Triple A)
    (hIH : ∀ {H : Type u} [Group H] [DecidableEq H] (B : Finset H),
      1 ≤ B.card → B.card < k → ¬ IsD3Triple B → B.card ≤ (distinctProdSet (B.card - 1) B).card)
    (hX_lt : (distinctProdSet (k - 1) A).card < k) :
    (distinctProdSet (k - 1) A).card = k - 1 ∧
      (∀ a ∈ A, (distinctProdSet (k - 2) (A.erase a)).image (· * a) = distinctProdSet (k - 1) A) ∧
      (∀ a ∈ A, (distinctProdSet (k - 2) (A.erase a)).image (a * ·) = distinctProdSet (k - 1) A) ∧
      (∀ u ∈ Subgroup.closure (A : Set G),
        (distinctProdSet (k - 1) A).image (u * ·) = (distinctProdSet (k - 1) A).image (· * u)) := by
  let X := distinctProdSet (k - 1) A
  have herase_not : ∀ a ∈ A, ¬ IsD3Triple (A.erase a) := fun a ha => by
    have hcard_e : (A.erase a).card = k - 1 := by rw [Finset.card_erase_of_mem ha, hAcard]
    by_cases hk4eq : k = 4
    · subst hk4eq
      rw [show (4 : ℕ) - 1 = 3 by rfl] at hX_lt
      exact fun hT => no_d3Triple_subset_of_card_four hAcard (Nat.le_of_lt_succ hX_lt)
        (Finset.erase_subset a A) hT
    · intro ⟨x, h, hh1, hh3, hhc, heq⟩
      have hle3 : ({x, x * h, x * h ^ 2} : Finset G).card ≤ 3 :=
        Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1)
      rw [← heq, hcard_e] at hle3
      omega
  have herase_ge : ∀ a ∈ A, k - 1 ≤ (distinctProdSet (k - 2) (A.erase a)).card := fun a ha => by
    have hcard_e : (A.erase a).card = k - 1 := by rw [Finset.card_erase_of_mem ha, hAcard]
    have h1 := hIH (A.erase a) (by omega) (by omega) (herase_not a ha)
    rwa [hcard_e, show k - 1 - 1 = k - 2 by omega] at h1
  have hX_ge : k - 1 ≤ X.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have himg : (distinctProdSet (k - 2) (A.erase a)).image (· * a) ⊆ X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have h := mul_right_mem_distinctProdSet_succ hy ha
      rwa [show k - 2 + 1 = k - 1 by omega] at h
    calc k - 1 ≤ (distinctProdSet (k - 2) (A.erase a)).card := herase_ge a ha
      _ = ((distinctProdSet (k - 2) (A.erase a)).image (· * a)).card :=
          (Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)).symm
      _ ≤ X.card := Finset.card_le_card himg
  have hX_card : X.card = k - 1 := by dsimp only [X] at *; omega
  have hR_eq : ∀ a ∈ A, (distinctProdSet (k - 2) (A.erase a)).image (· * a) = X := fun a ha =>
    Finset.eq_of_subset_of_card_le
      (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        have h := mul_right_mem_distinctProdSet_succ hy ha
        rwa [show k - 2 + 1 = k - 1 by omega] at h)
      (by rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h), hX_card]; exact herase_ge a ha)
  have hL_eq : ∀ a ∈ A, (distinctProdSet (k - 2) (A.erase a)).image (a * ·) = X := fun a ha =>
    Finset.eq_of_subset_of_card_le
      (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        have h := mul_left_mem_distinctProdSet_succ hy ha
        rwa [show k - 2 + 1 = k - 1 by omega] at h)
      (by rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h), hX_card]; exact herase_ge a ha)
  have ha_inv_comm : ∀ a ∈ A, X.image (a⁻¹ * ·) = X.image (· * a⁻¹) := fun a ha => by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hwx⟩
      rw [← hL_eq a ha] at hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
      have hwy : w = y := by rw [← hwx, ← hxy]; group
      have hya : y * a ∈ X := (hR_eq a ha) ▸ Finset.mem_image_of_mem _ hy
      exact ⟨y * a, hya, by rw [hwy]; group⟩
    · rintro ⟨x, hx, hwx⟩
      rw [← hR_eq a ha] at hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
      have hwy : w = y := by rw [← hwx, ← hxy]; group
      have hay : a * y ∈ X := (hL_eq a ha) ▸ Finset.mem_image_of_mem _ hy
      exact ⟨a * y, hay, by rw [hwy]; group⟩
  have hnorm_sub : ∀ u ∈ Subgroup.closure (A : Set G), X.image (u * ·) = X.image (· * u) := by
    let H_stab : Subgroup G :=
      { carrier := {u : G | X.image (u * ·) = X.image (· * u)}
        one_mem' := by simp
        mul_mem' := fun {u v} hu hv => by
          change X.image (u * ·) = X.image (· * u) at hu
          change X.image (v * ·) = X.image (· * v) at hv
          change X.image ((u * v) * ·) = X.image (· * (u * v))
          calc X.image ((u * v) * ·) = (X.image (v * ·)).image (u * ·) := by
                ext z; simp only [Finset.mem_image]; constructor
                · rintro ⟨a, ha, rfl⟩; exact ⟨v * a, ⟨a, ha, rfl⟩, (mul_assoc u v a).symm⟩
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, mul_assoc u v a⟩
            _ = (X.image (· * v)).image (u * ·) := by rw [hv]
            _ = (X.image (u * ·)).image (· * v) := by
                ext z; simp only [Finset.mem_image]; constructor
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨u * x, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x * v, ⟨x, hx, rfl⟩, (mul_assoc _ _ _).symm⟩
            _ = (X.image (· * u)).image (· * v) := by rw [hu]
            _ = X.image (· * (u * v)) := by
                ext z; simp only [Finset.mem_image]; constructor
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (mul_assoc a u v).symm⟩
                · rintro ⟨a, ha, rfl⟩; exact ⟨a * u, ⟨a, ha, rfl⟩, mul_assoc a u v⟩
        inv_mem' := fun {u} hu => by
          change X.image (u * ·) = X.image (· * u) at hu
          change X.image (u⁻¹ * ·) = X.image (· * u⁻¹)
          ext w
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hux : x * u ∈ X.image (· * u) := Finset.mem_image_of_mem _ hx
            rw [← hu] at hux
            rcases Finset.mem_image.mp hux with ⟨y, hy, hyu⟩
            refine ⟨y, hy, ?_⟩
            calc y * u⁻¹ = u⁻¹ * (u * y) * u⁻¹ := by group
              _ = u⁻¹ * (x * u) * u⁻¹ := by rw [hyu]
              _ = u⁻¹ * x := by group
          · rintro ⟨x, hx, rfl⟩
            have hxu : u * x ∈ X.image (u * ·) := Finset.mem_image_of_mem _ hx
            rw [hu] at hxu
            rcases Finset.mem_image.mp hxu with ⟨y, hy, hyu⟩
            refine ⟨y, hy, ?_⟩
            calc u⁻¹ * y = u⁻¹ * (y * u) * u⁻¹ := by group
              _ = u⁻¹ * (u * x) * u⁻¹ := by rw [hyu]
              _ = x * u⁻¹ := by group }
    have hgen : Subgroup.closure (A : Set G) ≤ H_stab := (Subgroup.closure_le _).mpr fun a ha => by
      have ha_inv := H_stab.inv_mem (ha_inv_comm a ha)
      simpa using ha_inv
    exact fun u hu => hgen hu
  exact ⟨hX_card, hR_eq, hL_eq, hnorm_sub⟩

private lemma perm_map_prod_eq {K Q : Type*} [Group K] [Group Q]
    (π : K →* Q) (hQ_comm : ∀ x y : Q, x * y = y * x) {l₁ l₂ : List K}
    (hp : l₁.Perm l₂) : π l₁.prod = π l₂.prod := by
  have hperm_prod : ∀ {m₁ m₂ : List Q}, m₁.Perm m₂ → m₁.prod = m₂.prod := by
    intro m₁ m₂ hm
    induction hm with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp only [List.prod_cons, ← mul_assoc]; rw [hQ_comm x y]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [MonoidHom.map_list_prod, MonoidHom.map_list_prod]
  exact hperm_prod (hp.map π)

private lemma list_perm_toFinset_eq {K : Type*} [DecidableEq K]
    {L : List K} (hnd : L.Nodup) {B : Finset K} (hLB : ∀ x ∈ L, x ∈ B)
    (hlen : L.length = B.card) : L.Perm B.toList := by
  have hsub : L.toFinset ⊆ B := fun x hx => hLB x (List.mem_toFinset.mp hx)
  have hcard : B.card ≤ L.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have heq : L.toFinset = B := Finset.eq_of_subset_of_card_le hsub hcard
  exact (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList B)).mpr fun x => by
    rw [← List.mem_toFinset, heq, Finset.mem_toList]

private lemma pi_prod_omit_one {K Q : Type*} [Group K] [Group Q] [DecidableEq K]
    (π : K →* Q) (hQ_comm : ∀ x y : Q, x * y = y * x)
    (A_K : Finset K) {L : List K} (hnd : L.Nodup) (hLA : ∀ x ∈ L, x ∈ A_K)
    (hlen : L.length = A_K.card - 1) (c : K) (hcA : c ∈ A_K) (hcL : c ∉ L) :
    π L.prod * π c = π A_K.toList.prod := by
  have hpos : 0 < A_K.card := Finset.card_pos.mpr ⟨c, hcA⟩
  have hnd_c : (L ++ [c]).Nodup := hnd.append (List.nodup_singleton c) fun x hx1 hx2 => by
    simp only [List.mem_singleton] at hx2; subst hx2; exact hcL hx1
  have hperm : (L ++ [c]).Perm A_K.toList := list_perm_toFinset_eq hnd_c
    (fun x hx => by
      rcases List.mem_append.mp hx with hxL | hxc
      · exact hLA x hxL
      · simp only [List.mem_singleton] at hxc; subst hxc; exact hcA)
    (by simp [hlen]; omega)
  have h1 := perm_map_prod_eq π hQ_comm hperm
  simpa using h1

private lemma stepB_fiber_ge_two {K : Type u} [Group K] [DecidableEq K]
    {k : ℕ} (hk4 : 4 ≤ k) (A_K : Finset K) (hAcard : A_K.card = k)
    (hR_eq : ∀ a ∈ A_K, (distinctProdSet (k - 2) (A_K.erase a)).image (· * a) = distinctProdSet (k - 1) A_K)
    (π : K →* K ⧸ commutator K) (hQ_comm : ∀ x y : K ⧸ commutator K, x * y = y * x) :
    ∀ a ∈ A_K, ∃ b ∈ A_K, b ≠ a ∧ π b = π a := by
  intro a ha
  let Ea := A_K.erase a
  have hEa_card : Ea.card = k - 1 := by rw [Finset.card_erase_of_mem ha, hAcard]
  have hw_mem : Ea.toList.prod ∈ distinctProdSet (k - 1) A_K := mem_distinctProdSet.mpr
    ⟨Ea.toList, Finset.nodup_toList Ea, fun x hx => Finset.mem_of_mem_erase (Finset.mem_toList.mp hx),
      by rw [Finset.length_toList, hEa_card], rfl⟩
  rw [← hR_eq a ha] at hw_mem
  rcases Finset.mem_image.mp hw_mem with ⟨y, hy, hyw⟩
  rcases mem_distinctProdSet.mp hy with ⟨L, hLnd, hLEa, hLlen, rfl⟩
  have hsub : L.toFinset ⊆ Ea := fun x hx => hLEa x (List.mem_toFinset.mp hx)
  have hdiff : (Ea \ L.toFinset).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub, hEa_card, List.toFinset_card_of_nodup hLnd, hLlen]
    omega)
  rcases hdiff with ⟨b, hb⟩
  rw [Finset.mem_sdiff] at hb
  have hbA : b ∈ A_K := Finset.mem_of_mem_erase hb.1
  have hba : b ≠ a := (Finset.mem_erase.mp hb.1).1
  have hbL : b ∉ L := fun h => hb.2 (List.mem_toFinset.mpr h)
  have hLa : a ∉ L := fun h => (Finset.mem_erase.mp (hLEa a h)).1 rfl
  have hL_in_A : ∀ x ∈ L, x ∈ A_K := fun x hx => Finset.mem_of_mem_erase (hLEa x hx)
  have hLb_nd : (L ++ [b]).Nodup := hLnd.append (List.nodup_singleton b) (fun x hx1 hx2 => by
    simp only [List.mem_singleton] at hx2; subst hx2; exact hbL hx1)
  have hLa_nd : (L ++ [a]).Nodup := hLnd.append (List.nodup_singleton a) (fun x hx1 hx2 => by
    simp only [List.mem_singleton] at hx2; subst hx2; exact hLa hx1)
  have h_w_prod : π (L.prod * a) * π a = π A_K.toList.prod := by
    have h1 := pi_prod_omit_one π hQ_comm A_K (Finset.nodup_toList Ea)
      (fun x hx => Finset.mem_of_mem_erase (Finset.mem_toList.mp hx))
      (by rw [Finset.length_toList, hEa_card, hAcard]) a ha (by
        intro hmem; exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 rfl)
    rwa [← hyw] at h1
  have h_b_prod : π (L.prod * a) * π b = π A_K.toList.prod := by
    have h1 := pi_prod_omit_one π hQ_comm A_K hLb_nd
      (fun x hx => by
        rcases List.mem_append.mp hx with hxL | hxb
        · exact hL_in_A x hxL
        · simp only [List.mem_singleton] at hxb; subst hxb; exact hbA)
      (by simp [hLlen, hAcard]; omega) a ha (by
        intro hmem
        rcases List.mem_append.mp hmem with h | h
        · exact hLa h
        · simp only [List.mem_singleton] at h; exact hba h.symm)
    simpa [List.prod_append, map_mul, mul_assoc, hQ_comm (π a) (π b)] using h1
  exact ⟨b, hbA, hba, mul_left_cancel (h_b_prod.trans h_w_prod.symm)⟩

/-- Excludes a `D₃`-triple abelianization fiber `A_q = {a, ah, ah^2}` from contributing `< 3`
elements to `X_q`: this forces `|Π_{|R|}(R)| = 1`, making `R = A_K \ A_q` centralize `h`,
forcing `[K, K] ≤ ⟨h⟩`, and yielding `1 ≠ b₁⁻¹ * b₂ ∈ [K, K]` commuting with `a`. -/
private lemma stepB_d3_fiber_impossible {K : Type*} [Group K] [DecidableEq K]
    [DecidableEq (K ⧸ commutator K)]
    {k : ℕ} (A_K : Finset K) (hAcard : A_K.card = k) (hAK_gen : Subgroup.closure (A_K : Set K) = ⊤)
    (π : K →* K ⧸ commutator K) (hπ_def : π = QuotientGroup.mk' (commutator K))
    (hQ_comm : ∀ x y : K ⧸ commutator K, x * y = y * x)
    (q : K ⧸ commutator K)
    (a h : K) (hh1 : h ≠ 1) (hh3 : h ^ 3 = 1) (hhc : a⁻¹ * h * a = h⁻¹)
    (hAq_eq : A_K.filter (fun x => π x = q) = {a, a * h, a * h ^ 2})
    (hX_lt3 : ((distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)).card < 3)
    (hex_other : ∃ b₁ b₂ : K, b₁ ∈ A_K \ A_K.filter (fun x => π x = q) ∧
      b₂ ∈ A_K \ A_K.filter (fun x => π x = q) ∧ b₁ ≠ b₂ ∧ π b₁ = π b₂) : False := by
  classical
  let A_q := A_K.filter (fun x => π x = q)
  let R := A_K \ A_q
  let X_q := (distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)
  have hAq_eq' : A_q = {a, a * h, a * h ^ 2} := hAq_eq
  have hAq_card : A_q.card = 3 := by
    have hd := d3_distinct a hh1 hh3
    rw [hAq_eq', Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
  have ha_q : a ∈ A_q := hAq_eq' ▸ by simp
  have hah_q : a * h ∈ A_q := hAq_eq' ▸ by simp
  have hah2_q : a * h ^ 2 ∈ A_q := hAq_eq' ▸ by simp
  have haA : a ∈ A_K := (Finset.mem_filter.mp ha_q).1
  have hahA : a * h ∈ A_K := (Finset.mem_filter.mp hah_q).1
  have hah2A : a * h ^ 2 ∈ A_K := (Finset.mem_filter.mp hah2_q).1
  have hπa : π a = q := (Finset.mem_filter.mp ha_q).2
  have hπah : π (a * h) = q := (Finset.mem_filter.mp hah_q).2
  have hπah2 : π (a * h ^ 2) = q := (Finset.mem_filter.mp hah2_q).2
  have ha_notR : a ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 ha_q
  have hah_notR : a * h ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 hah_q
  have hah2_notR : a * h ^ 2 ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 hah2_q
  have hR_card : R.card = k - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAcard, hAq_card]
  rcases hex_other with ⟨b₁_0, b₂_0, hb₁R, hb₂R, hne12, hπ_b12⟩
  have hR2 : 2 ≤ R.card := by
    have hsub : ({b₁_0, b₂_0} : Finset K) ⊆ R := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair hne12).symm ▸ Finset.card_le_card hsub
  have hk5 : 5 ≤ k := by omega
  have prod_in_Xq : ∀ (L : List K) (c : K), L.Nodup → L.length = k - 1 →
      (∀ x ∈ L, x ∈ A_K) → c ∈ A_q → c ∉ L → L.prod ∈ X_q := by
    intro L c hnd hlen hLA hcAq hcL
    have hmem : L.prod ∈ distinctProdSet (k - 1) A_K :=
      mem_distinctProdSet.mpr ⟨L, hnd, hLA, hlen, rfl⟩
    have hc_mem := Finset.mem_filter.mp hcAq
    have hπ1 : π L.prod * q = π A_K.toList.prod := by
      rw [← hc_mem.2]
      exact pi_prod_omit_one π hQ_comm A_K hnd hLA (by omega) c hc_mem.1 hcL
    exact Finset.mem_filter.mpr ⟨hmem, eq_mul_inv_of_mul_eq hπ1⟩
  let S_R := distinctProdSet R.card R
  have hS_R_ne : S_R.Nonempty := distinctProdSet_full_nonempty R
  have hd := d3_distinct a hh1 hh3
  have h_left_Xq : ∀ v ∈ S_R, (a ^ 2 * h) * v ∈ X_q ∧ (a ^ 2 * h ^ 2) * v ∈ X_q := by
    intro v hv
    rcases mem_distinctProdSet.mp hv with ⟨L, hnd, hLR, hlen, rfl⟩
    have ha_notL : a ∉ L := fun hm => ha_notR (hLR a hm)
    have hah_notL : a * h ∉ L := fun hm => hah_notR (hLR (a * h) hm)
    have hah2_notL : a * h ^ 2 ∉ L := fun hm => hah2_notR (hLR (a * h ^ 2) hm)
    have hnd1 : ([a, a * h] ++ L).Nodup :=
      (by simp [hd.1] : [a, a * h].Nodup).append hnd fun x hx1 hx2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl
        · exact ha_notL hx2
        · exact hah_notL hx2
    have hnd2 : ([a, a * h ^ 2] ++ L).Nodup :=
      (by simp [hd.2.1] : [a, a * h ^ 2].Nodup).append hnd fun x hx1 hx2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl
        · exact ha_notL hx2
        · exact hah2_notL hx2
    refine ⟨?_, ?_⟩
    · have hc1 : a * h ^ 2 ∉ [a, a * h] ++ L := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨hd.2.1.symm, hd.2.2.symm⟩, hah2_notL⟩
      have hp1 := prod_in_Xq ([a, a * h] ++ L) (a * h ^ 2) hnd1 (by simp [hlen]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
            rcases hx1 with rfl | rfl <;> assumption
          · exact (Finset.mem_sdiff.mp (hLR x hx2)).1)
        hah2_q hc1
      simpa [sq, mul_assoc] using hp1
    · have hc2 : a * h ∉ [a, a * h ^ 2] ++ L := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨hd.1.symm, hd.2.2⟩, hah_notL⟩
      have hp2 := prod_in_Xq ([a, a * h ^ 2] ++ L) (a * h) hnd2 (by simp [hlen]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
            rcases hx1 with rfl | rfl <;> assumption
          · exact (Finset.mem_sdiff.mp (hLR x hx2)).1)
        hah_q hc2
      simpa [sq, mul_assoc] using hp2
  have hS_R_le1 : S_R.card ≤ 1 := by
    by_contra hS_R2
    have hge2 : 2 ≤ S_R.card := by omega
    have h3 := card_d3_mul_ge_three (a ^ 2 * h) h hh1 hh3 S_R hge2
    have hsub : (({a ^ 2 * h, a ^ 2 * h * h} : Finset K).biUnion fun u => S_R.image (u * ·)) ⊆ X_q := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
      rcases Finset.mem_image.mp hzu with ⟨v, hv, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (h_left_Xq v hv).1
      · have heq : a ^ 2 * h * h = a ^ 2 * h ^ 2 := by rw [sq h, mul_assoc]
        rw [heq]; exact (h_left_Xq v hv).2
    have h3' := h3.trans (Finset.card_le_card hsub)
    have hX_lt3' : X_q.card < 3 := hX_lt3
    omega
  obtain ⟨v₀, hv₀⟩ := hS_R_ne
  have hS_R_eq : S_R = {v₀} := Finset.eq_of_subset_of_card_le
    (fun v hv => by
      have hcard_le1 := Finset.card_le_one.mp hS_R_le1
      exact Finset.mem_singleton.mpr (hcard_le1 v hv v₀ hv₀))
    (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨v₀, hv₀⟩)
  have hv₀_prod : R.toList.prod = v₀ := by
    have hmem : R.toList.prod ∈ S_R := mem_distinctProdSet.mpr
      ⟨R.toList, Finset.nodup_toList R, fun x hx => Finset.mem_toList.mp hx,
        Finset.length_toList R, rfl⟩
    rw [hS_R_eq, Finset.mem_singleton] at hmem
    exact hmem
  have hR_comm : ∀ b₁ ∈ R, ∀ b₂ ∈ R, b₁ * b₂ = b₂ * b₁ := fun b₁ hb₁ b₂ hb₂ => by
    by_cases heq : b₁ = b₂
    · rw [heq]
    · let R' := (R.erase b₁).erase b₂
      have hR'_card : R'.card = R.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm heq, hb₂⟩),
          Finset.card_erase_of_mem hb₁]
        omega
      have hb₁_not : b₁ ∉ R'.toList := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm))).1 rfl
      have hb₂_not : b₂ ∉ R'.toList := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_toList.mp hm)).1 rfl
      have hm12 : (R'.toList ++ [b₁, b₂]).prod ∈ S_R := mem_distinctProdSet.mpr
        ⟨R'.toList ++ [b₁, b₂], (Finset.nodup_toList R').append (by simp [heq]) (fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl <;> contradiction),
          fun x hx => by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx1))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
              rcases hx2 with rfl | rfl <;> assumption,
          by simp [Finset.length_toList, hR'_card]; omega, rfl⟩
      have hm21 : (R'.toList ++ [b₂, b₁]).prod ∈ S_R := mem_distinctProdSet.mpr
        ⟨R'.toList ++ [b₂, b₁], (Finset.nodup_toList R').append (by simp [Ne.symm heq]) (fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl <;> contradiction),
          fun x hx => by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx1))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
              rcases hx2 with rfl | rfl <;> assumption,
          by simp [Finset.length_toList, hR'_card]; omega, rfl⟩
      rw [hS_R_eq, Finset.mem_singleton] at hm12 hm21
      have hp := hm12.trans hm21.symm
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hp
      exact mul_left_cancel hp
  have h_d3_pair_comm_R : ∀ (a' : K), a' ∈ A_q → a' * h ∈ A_q → a' * h ^ 2 ∈ A_q →
      (a' ≠ a' * h ∧ a' ≠ a' * h ^ 2 ∧ a' * h ≠ a' * h ^ 2) →
      ∀ b ∈ R, a' * b = b * a' := fun a' ha'_q ha'h_q ha'h2_q hne_a' b hbR => by
    have ha'_notR : a' ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 ha'_q
    have ha'h_notR : a' * h ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 ha'h_q
    have ha'h2_notR : a' * h ^ 2 ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 ha'h2_q
    have ha'A : a' ∈ A_K := (Finset.mem_filter.mp ha'_q).1
    have ha'hA : a' * h ∈ A_K := (Finset.mem_filter.mp ha'h_q).1
    have ha'h2A : a' * h ^ 2 ∈ A_K := (Finset.mem_filter.mp ha'h2_q).1
    let Rb := R.erase b
    let wb := Rb.toList.prod
    have hRb_card : Rb.card = R.card - 1 := Finset.card_erase_of_mem hbR
    have hwb_b : wb * b = v₀ := by
      have hm : (Rb.toList ++ [b]).prod ∈ S_R := mem_distinctProdSet.mpr
        ⟨Rb.toList ++ [b], (Finset.nodup_toList Rb).append (List.nodup_singleton b) (fun x hx1 hx2 => by
          simp only [List.mem_singleton] at hx2; subst hx2
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp hx1)).1 rfl),
          fun x hx => by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp hx1)
            · simp only [List.mem_singleton] at hx2; subst hx2; exact hbR,
          by simp [Finset.length_toList, hRb_card]; omega, rfl⟩
      rw [hS_R_eq, Finset.mem_singleton] at hm
      simpa [wb] using hm
    have hb_notRb : b ∉ Rb.toList := fun hm => (Finset.mem_erase.mp (Finset.mem_toList.mp hm)).1 rfl
    have ha'_notRb : a' ∉ Rb.toList := fun hm => ha'_notR (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm))
    have ha'h_notRb : a' * h ∉ Rb.toList := fun hm => ha'h_notR (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm))
    have ha'h2_notRb : a' * h ^ 2 ∉ Rb.toList := fun hm => ha'h2_notR (Finset.mem_of_mem_erase (Finset.mem_toList.mp hm))
    have ha'_notRlist : a' ∉ R.toList := fun hm => ha'_notR (Finset.mem_toList.mp hm)
    have ha'h_notRlist : a' * h ∉ R.toList := fun hm => ha'h_notR (Finset.mem_toList.mp hm)
    have ha'h2_notRlist : a' * h ^ 2 ∉ R.toList := fun hm => ha'h2_notR (Finset.mem_toList.mp hm)
    have hab1 : a' ≠ b := fun h1 => ha'_notR (h1 ▸ hbR)
    have hab2 : a' * h ≠ b := fun h1 => ha'h_notR (h1 ▸ hbR)
    have hab3 : a' * h ^ 2 ≠ b := fun h1 => ha'h2_notR (h1 ▸ hbR)
    have h_v0_1 : v₀ * (a' * (a' * h)) ∈ X_q := by
      have hc1 : a' * h ^ 2 ∉ R.toList ++ [a', a' * h] := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ha'h2_notRlist, ⟨hne_a'.2.1.symm, hne_a'.2.2.symm⟩⟩
      have hm := prod_in_Xq (R.toList ++ [a', a' * h]) (a' * h ^ 2)
        ((Finset.nodup_toList R).append (by simp [hne_a'.1]) fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl <;> contradiction)
        (by simp [Finset.length_toList]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx1)).1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl <;> assumption)
        ha'h2_q hc1
      simpa [hv₀_prod, mul_assoc] using hm
    have h_v0_2 : (v₀ * (a' * (a' * h))) * h ∈ X_q := by
      have hc2 : a' * h ∉ R.toList ++ [a', a' * h ^ 2] := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ha'h_notRlist, ⟨hne_a'.1.symm, hne_a'.2.2⟩⟩
      have hm := prod_in_Xq (R.toList ++ [a', a' * h ^ 2]) (a' * h)
        ((Finset.nodup_toList R).append (by simp [hne_a'.2.1]) fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl <;> contradiction)
        (by simp [Finset.length_toList]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx1)).1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl <;> assumption)
        ha'h_q hc2
      simpa [hv₀_prod, sq, mul_assoc] using hm
    have h_b_1 : wb * (a' * b * (a' * h)) ∈ X_q := by
      have hnd_tail : [a', b, a' * h].Nodup :=
        List.nodup_cons.mpr ⟨by simp [hab1, hne_a'.1],
          List.nodup_cons.mpr ⟨by simp [hab2.symm], List.nodup_singleton _⟩⟩
      have hc3 : a' * h ^ 2 ∉ Rb.toList ++ [a', b, a' * h] := by
        intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact ha'h2_notRb hm1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with hm2 | hm2 | hm2
          · exact hne_a'.2.1 hm2.symm
          · exact hab3 hm2
          · exact hne_a'.2.2 hm2.symm
      have hm := prod_in_Xq (Rb.toList ++ [a', b, a' * h]) (a' * h ^ 2)
        ((Finset.nodup_toList Rb).append hnd_tail fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl | rfl <;> contradiction)
        (by simp [Finset.length_toList, hRb_card]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx1))).1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl | rfl
            · exact ha'A
            · exact (Finset.mem_sdiff.mp hbR).1
            · exact ha'hA)
        ha'h2_q hc3
      simpa [wb, mul_assoc] using hm
    have h_b_2 : (wb * (a' * b * (a' * h))) * h ∈ X_q := by
      have hnd_tail : [a', b, a' * h ^ 2].Nodup :=
        List.nodup_cons.mpr ⟨by simp [hab1, hne_a'.2.1],
          List.nodup_cons.mpr ⟨by simp [hab3.symm], List.nodup_singleton _⟩⟩
      have hc4 : a' * h ∉ Rb.toList ++ [a', b, a' * h ^ 2] := by
        intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact ha'h_notRb hm1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with hm2 | hm2 | hm2
          · exact hne_a'.1 hm2.symm
          · exact hab2 hm2
          · exact hne_a'.2.2.symm hm2.symm
      have hm := prod_in_Xq (Rb.toList ++ [a', b, a' * h ^ 2]) (a' * h)
        ((Finset.nodup_toList Rb).append hnd_tail fun x hx1 hx2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl | rfl <;> contradiction)
        (by simp [Finset.length_toList, hRb_card]; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx1))).1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
            rcases hx2 with rfl | rfl | rfl
            · exact ha'A
            · exact (Finset.mem_sdiff.mp hbR).1
            · exact ha'h2A)
        ha'h_q hc4
      simpa [wb, sq, mul_assoc] using hm
    let y₁ := v₀ * (a' * (a' * h))
    let y₂ := wb * (a' * b * (a' * h))
    have hy1_ne : y₁ ≠ y₁ * h := fun heq => hh1 (mul_left_cancel (a := y₁) (by simpa using heq.symm))
    have hy2_ne : y₂ ≠ y₂ * h := fun heq => hh1 (mul_left_cancel (a := y₂) (by simpa using heq.symm))
    have hX_lt3' : X_q.card < 3 := hX_lt3
    have hs1 : ({y₁, y₁ * h} : Finset K) = X_q := Finset.eq_of_subset_of_card_le
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hy1_ne]; omega)
    have hs2 : ({y₂, y₂ * h} : Finset K) = X_q := Finset.eq_of_subset_of_card_le
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hy2_ne]; omega)
    have hset : ({y₁, y₁ * h} : Set K) = {y₂, y₂ * h} := by
      have h1 := congrArg (fun s : Finset K => (s : Set K)) (hs1.trans hs2.symm)
      simpa using h1
    have hy12 := d3_pair_eq_of_set_eq h hh1 hh3 y₁ y₂ hset
    have hEq : wb * b * a' * (a' * h) = wb * (a' * b) * (a' * h) := by
      calc wb * b * a' * (a' * h) = v₀ * (a' * (a' * h)) := by rw [hwb_b]; group
        _ = y₂ := hy12
        _ = wb * (a' * b) * (a' * h) := by dsimp [y₂]; group
    have hEq' : wb * (b * a') = wb * (a' * b) := by
      have h1 := mul_right_cancel hEq
      simpa [mul_assoc] using h1
    exact (mul_left_cancel hEq').symm
  have ha_comm_R : ∀ b ∈ R, a * b = b * a :=
    h_d3_pair_comm_R a ha_q hah_q hah2_q hd
  have hah_comm_R : ∀ b ∈ R, (a * h) * b = b * (a * h) := by
    have h2' : (a * h) * h = a * h ^ 2 := by rw [sq, mul_assoc]
    have h3' : (a * h) * h ^ 2 = a := by rw [mul_assoc, ← pow_succ' h 2, hh3, mul_one]
    exact h_d3_pair_comm_R (a * h) hah_q (by rw [h2']; exact hah2_q) (by rw [h3']; exact ha_q)
      ⟨by rw [h2']; exact hd.2.2, by rw [h3']; exact hd.1.symm, by rw [h2', h3']; exact hd.2.1.symm⟩
  have hh_comm_R : ∀ b ∈ R, h * b = b * h := fun b hb => mul_left_cancel (a := a) (by
    calc a * (h * b) = (a * h) * b := (mul_assoc _ _ _).symm
      _ = b * (a * h) := hah_comm_R b hb
      _ = (b * a) * h := (mul_assoc _ _ _).symm
      _ = (a * b) * h := by rw [ha_comm_R b hb]
      _ = a * (b * h) := mul_assoc _ _ _)
  let H_n : Subgroup K := Subgroup.zpowers h
  have h_inv_h : ∀ w ∈ A_K, w⁻¹ * h * w = h⁻¹ ∨ w⁻¹ * h * w = h := fun w hw => by
    by_cases hw_q : w ∈ A_q
    · rw [hAq_eq'] at hw_q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_q
      rcases hw_q with rfl | rfl | rfl
      · left; exact hhc
      · left; calc (a * h)⁻¹ * h * (a * h) = h⁻¹ * (a⁻¹ * h * a) * h := by group
          _ = h⁻¹ * h⁻¹ * h := by rw [hhc]
          _ = h⁻¹ := by group
      · left; calc (a * h ^ 2)⁻¹ * h * (a * h ^ 2) = (h ^ 2)⁻¹ * (a⁻¹ * h * a) * h ^ 2 := by group
          _ = (h ^ 2)⁻¹ * h⁻¹ * h ^ 2 := by rw [hhc]
          _ = h⁻¹ := by rw [sq]; group
    · right
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hw, hw_q⟩
      calc w⁻¹ * h * w = w⁻¹ * (h * w) := mul_assoc _ _ _
        _ = w⁻¹ * (w * h) := by rw [hh_comm_R w hwR]
        _ = h := by group
  have hH_norm : H_n.Normal := by
    let N_norm : Subgroup K :=
      { carrier := {u : K | u * h * u⁻¹ ∈ H_n ∧ u⁻¹ * h * u ∈ H_n}
        one_mem' := by simp [H_n, Subgroup.mem_zpowers]
        mul_mem' := fun {u v} hu hv => by
          have conj_pow : ∀ (x z : K), x * z * x⁻¹ ∈ H_n → ∀ m : ℤ, x * z ^ m * x⁻¹ ∈ H_n := by
            intro x z hxz m
            have heq : x * z ^ m * x⁻¹ = (x * z * x⁻¹) ^ m := map_zpow (MulAut.conj x) z m |>.symm |> Eq.symm
            rw [heq]
            exact H_n.zpow_mem hxz m
          refine ⟨?_, ?_⟩
          · rcases Subgroup.mem_zpowers_iff.mp hv.1 with ⟨m, hm⟩
            have h1 : (u * v) * h * (u * v)⁻¹ = u * (v * h * v⁻¹) * u⁻¹ := by group
            rw [h1, ← hm]
            exact conj_pow u h hu.1 m
          · rcases Subgroup.mem_zpowers_iff.mp hu.2 with ⟨m, hm⟩
            have h1 : (u * v)⁻¹ * h * (u * v) = v⁻¹ * (u⁻¹ * h * u) * v := by group
            rw [h1, ← hm]
            simpa using conj_pow v⁻¹ h (by simpa using hv.2) m
        inv_mem' := fun {u} hu => ⟨by simpa using hu.2, by simpa using hu.1⟩ }
    have hsub : Subgroup.closure (A_K : Set K) ≤ N_norm := (Subgroup.closure_le _).mpr fun w hw => by
      refine ⟨?_, ?_⟩
      · have h1 := h_inv_h w hw
        have h1' : w * h * w⁻¹ = h⁻¹ ∨ w * h * w⁻¹ = h := by
          rcases h1 with heq | heq
          · have hh2 : w * h⁻¹ * w⁻¹ = h := by calc w * h⁻¹ * w⁻¹ = w * (w⁻¹ * h * w) * w⁻¹ := by rw [heq]
              _ = h := by group
            have : w * h * w⁻¹ = h⁻¹ := by calc w * h * w⁻¹ = (w * h⁻¹ * w⁻¹)⁻¹ := by group
              _ = h⁻¹ := by rw [hh2]
            left; exact this
          · right; calc w * h * w⁻¹ = w * (w⁻¹ * h * w) * w⁻¹ := by rw [heq]
              _ = h := by group
        rcases h1' with h1' | h1' <;> rw [h1']
        · exact H_n.inv_mem (Subgroup.mem_zpowers h)
        · exact Subgroup.mem_zpowers h
      · rcases h_inv_h w hw with heq | heq <;> rw [heq]
        · exact H_n.inv_mem (Subgroup.mem_zpowers h)
        · exact Subgroup.mem_zpowers h
    constructor
    intro n hn g
    rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
    have hgN : g ∈ N_norm := hsub (hAK_gen ▸ Subgroup.mem_top g)
    have hgh : g * h * g⁻¹ ∈ H_n := hgN.1
    have heq : g * h ^ m * g⁻¹ = (g * h * g⁻¹) ^ m := (map_zpow (MulAut.conj g) h m)
    rw [heq]
    exact H_n.zpow_mem hgh m
  let π_h : K →* K ⧸ H_n := QuotientGroup.mk' H_n
  have hgen_comm_h : ∀ u ∈ A_K, ∀ v ∈ A_K, π_h (u * v) = π_h (v * u) := fun u hu v hv => by
    have hproj_Aq : ∀ w ∈ A_q, π_h w = π_h a := fun w hw => by
      rw [hAq_eq'] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · rw [map_mul, show π_h h = 1 from (QuotientGroup.eq_one_iff h).mpr (Subgroup.mem_zpowers h), mul_one]
      · rw [map_mul, map_pow, show π_h h = 1 from (QuotientGroup.eq_one_iff h).mpr (Subgroup.mem_zpowers h),
          one_pow, mul_one]
    by_cases huq : u ∈ A_q <;> by_cases hvq : v ∈ A_q
    · rw [map_mul, map_mul, hproj_Aq u huq, hproj_Aq v hvq]
    · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hv, hvq⟩
      rw [map_mul, map_mul, hproj_Aq u huq, ← map_mul, ← map_mul, ha_comm_R v hvR]
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨hu, huq⟩
      rw [map_mul, map_mul, hproj_Aq v hvq, ← map_mul, ← map_mul, ha_comm_R u huR]
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨hu, huq⟩
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hv, hvq⟩
      rw [hR_comm u huR v hvR]
  have hQ_ab : ∀ x y : K, π_h (x * y) = π_h (y * x) := by
    have step1 : ∀ u ∈ A_K, ∀ y : K, π_h (u * y) = π_h (y * u) := fun u hu y => by
      let Cu : Subgroup K :=
        { carrier := {y : K | π_h (u * y) = π_h (y * u)}
          one_mem' := by simp
          mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
            change π_h (u * y₁) = π_h (y₁ * u) at hy₁
            change π_h (u * y₂) = π_h (y₂ * u) at hy₂
            change π_h (u * (y₁ * y₂)) = π_h (y₁ * y₂ * u)
            rw [map_mul, map_mul] at hy₁ hy₂
            rw [map_mul, map_mul, map_mul, map_mul]
            calc π_h u * (π_h y₁ * π_h y₂) = (π_h u * π_h y₁) * π_h y₂ := (mul_assoc _ _ _).symm
              _ = π_h y₁ * (π_h u * π_h y₂) := by rw [hy₁, mul_assoc]
              _ = π_h y₁ * π_h y₂ * π_h u := by rw [hy₂, mul_assoc]
          inv_mem' := fun {y} hy => by
            change π_h (u * y) = π_h (y * u) at hy
            change π_h (u * y⁻¹) = π_h (y⁻¹ * u)
            rw [map_mul, map_mul] at hy
            rw [map_mul, map_mul, map_inv]
            calc π_h u * (π_h y)⁻¹ = (π_h y)⁻¹ * (π_h y * π_h u) * (π_h y)⁻¹ := by group
              _ = (π_h y)⁻¹ * (π_h u * π_h y) * (π_h y)⁻¹ := by rw [hy]
              _ = (π_h y)⁻¹ * π_h u := by group }
      have hsub : Subgroup.closure (A_K : Set K) ≤ Cu := (Subgroup.closure_le _).mpr fun v hv => hgen_comm_h u hu v hv
      exact hsub (hAK_gen ▸ Subgroup.mem_top y)
    intro x y
    let Cy : Subgroup K :=
      { carrier := {x : K | π_h (x * y) = π_h (y * x)}
        one_mem' := by simp
        mul_mem' := fun {x₁ x₂} hx₁ hx₂ => by
          change π_h (x₁ * y) = π_h (y * x₁) at hx₁
          change π_h (x₂ * y) = π_h (y * x₂) at hx₂
          change π_h (x₁ * x₂ * y) = π_h (y * (x₁ * x₂))
          rw [map_mul, map_mul] at hx₁ hx₂
          rw [map_mul, map_mul, map_mul, map_mul]
          calc π_h x₁ * π_h x₂ * π_h y = π_h x₁ * (π_h x₂ * π_h y) := mul_assoc _ _ _
            _ = (π_h x₁ * π_h y) * π_h x₂ := by rw [hx₂, mul_assoc]
            _ = π_h y * (π_h x₁ * π_h x₂) := by rw [hx₁, mul_assoc]
        inv_mem' := fun {x} hx => by
          change π_h (x * y) = π_h (y * x) at hx
          change π_h (x⁻¹ * y) = π_h (y * x⁻¹)
          rw [map_mul, map_mul] at hx
          rw [map_mul, map_mul, map_inv]
          calc (π_h x)⁻¹ * π_h y = (π_h x)⁻¹ * (π_h y * π_h x) * (π_h x)⁻¹ := by group
            _ = (π_h x)⁻¹ * (π_h x * π_h y) * (π_h x)⁻¹ := by rw [hx]
            _ = π_h y * (π_h x)⁻¹ := by group }
    have hsub : Subgroup.closure (A_K : Set K) ≤ Cy := (Subgroup.closure_le _).mpr fun u hu => step1 u hu y
    exact hsub (hAK_gen ▸ Subgroup.mem_top x)
  have hM_le : commutator K ≤ H_n := by
    change ⁅(⊤ : Subgroup K), ⊤⁆ ≤ H_n
    rw [Subgroup.commutator_le]
    rintro x - y -
    exact (QuotientGroup.eq_one_iff _).mp (by
      change π_h (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← map_mul π_h x y, hQ_ab x y, map_mul]
      group)
  have hb_diff_mem : b₁_0⁻¹ * b₂_0 ∈ H_n := hM_le (by
    have h1 : π (b₁_0⁻¹ * b₂_0) = 1 := by rw [map_mul, map_inv, hπ_b12, inv_mul_cancel]
    subst hπ_def
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact h1)
  have hb_diff_ne1 : b₁_0⁻¹ * b₂_0 ≠ 1 := fun heq => hne12 (inv_mul_eq_one.mp heq)
  have hb_comm_a : a * (b₁_0⁻¹ * b₂_0) = (b₁_0⁻¹ * b₂_0) * a := by
    have ha1 : a * b₁_0 = b₁_0 * a := ha_comm_R b₁_0 hb₁R
    have ha2 : a * b₂_0 = b₂_0 * a := ha_comm_R b₂_0 hb₂R
    have ha1i : a * b₁_0⁻¹ = b₁_0⁻¹ * a := by
      calc a * b₁_0⁻¹ = b₁_0⁻¹ * (b₁_0 * a) * b₁_0⁻¹ := by group
        _ = b₁_0⁻¹ * (a * b₁_0) * b₁_0⁻¹ := by rw [← ha1]
        _ = b₁_0⁻¹ * a := by group
    calc a * (b₁_0⁻¹ * b₂_0) = (a * b₁_0⁻¹) * b₂_0 := (mul_assoc _ _ _).symm
      _ = (b₁_0⁻¹ * a) * b₂_0 := by rw [ha1i]
      _ = b₁_0⁻¹ * (a * b₂_0) := mul_assoc _ _ _
      _ = (b₁_0⁻¹ * b₂_0) * a := by rw [ha2, mul_assoc]
  rcases Subgroup.mem_zpowers_iff.mp hb_diff_mem with ⟨z, hz⟩
  have hg3z : h ^ (3 : ℤ) = 1 := by exact_mod_cast hh3
  have hz_mod : h ^ z = h ^ (z % 3) := by
    have hmod : z = 3 * (z / 3) + z % 3 := (Int.mul_ediv_add_emod z 3).symm
    conv_lhs => rw [hmod, zpow_add, zpow_mul, hg3z, one_zpow, one_mul]
  have hcas : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  have ha_comm_h : a * h = h * a := by
    rcases hcas with hz0 | hz1 | hz2
    · exfalso; apply hb_diff_ne1; rw [← hz, hz_mod, hz0, zpow_zero]
    · rw [← hz, hz_mod, hz1, zpow_one] at hb_comm_a; exact hb_comm_a
    · have hh2_eq : b₁_0⁻¹ * b₂_0 = h ^ 2 := by rw [← hz, hz_mod, hz2]; exact zpow_ofNat h 2
      have hcomm2 : a * (h ^ 2) ^ 2 = (h ^ 2) ^ 2 * a := by
        rw [← hh2_eq]
        calc a * (b₁_0⁻¹ * b₂_0) ^ 2 = a * ((b₁_0⁻¹ * b₂_0) * (b₁_0⁻¹ * b₂_0)) := by rw [sq]
          _ = (a * (b₁_0⁻¹ * b₂_0)) * (b₁_0⁻¹ * b₂_0) := (mul_assoc _ _ _).symm
          _ = ((b₁_0⁻¹ * b₂_0) * a) * (b₁_0⁻¹ * b₂_0) := by rw [hb_comm_a]
          _ = (b₁_0⁻¹ * b₂_0) * (a * (b₁_0⁻¹ * b₂_0)) := mul_assoc _ _ _
          _ = (b₁_0⁻¹ * b₂_0) * ((b₁_0⁻¹ * b₂_0) * a) := by rw [hb_comm_a]
          _ = (b₁_0⁻¹ * b₂_0) ^ 2 * a := by rw [← mul_assoc, ← sq]
      have h4_eq : (h ^ 2) ^ 2 = h := by
        calc (h ^ 2) ^ 2 = h ^ 3 * h := by rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, pow_one]
          _ = h := by rw [hh3, one_mul]
      rwa [h4_eq] at hcomm2
  have hh_inv : h = h⁻¹ := by calc h = a⁻¹ * (a * h) := by group
    _ = a⁻¹ * (h * a) := by rw [ha_comm_h]
    _ = h⁻¹ := by rw [← mul_assoc]; exact hhc
  have hh2 : h ^ 2 = 1 := by
    rw [sq]
    calc h * h = h * h⁻¹ := by rw [← hh_inv]
      _ = 1 := mul_inv_cancel h
  exact hh1 (by
    calc h = h ^ 3 * (h ^ 2)⁻¹ := by group
      _ = 1 := by rw [hh3, hh2, inv_one, mul_one])

/-- **Step B**: Abelianization reduction placing `A_K ⊆ a₀ * [K, K]`. By `stepB_fiber_ge_two`,
every fiber `A_q` over `K / [K, K]` has size `≥ 2`; summing the disjoint target fibers `X_q`
against the inductive hypothesis and `stepB_d3_fiber_impossible` contradicts `|X_K| = k - 1`. -/
private lemma stepB_single_coset {K : Type u} [Group K] [DecidableEq K] {k : ℕ}
    (hk4 : 4 ≤ k) (A_K : Finset K) (hAcard : A_K.card = k)
    (hAK_gen : Subgroup.closure (A_K : Set K) = ⊤)
    (hXK_card : (distinctProdSet (k - 1) A_K).card = k - 1)
    (hR_eq : ∀ a ∈ A_K, (distinctProdSet (k - 2) (A_K.erase a)).image (· * a) = distinctProdSet (k - 1) A_K)
    (hIH : ∀ {H : Type u} [Group H] [DecidableEq H] (B : Finset H),
      1 ≤ B.card → B.card < k → ¬ IsD3Triple B → B.card ≤ (distinctProdSet (B.card - 1) B).card) :
    ∃ a₀ ∈ A_K, ∀ b ∈ A_K, a₀⁻¹ * b ∈ commutator K := by
  classical
  let π : K →* K ⧸ commutator K := QuotientGroup.mk' (commutator K)
  let A_bar := A_K.image π
  have hQ_comm : ∀ x y : K ⧸ commutator K, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        have h1 : π ((y * x)⁻¹ * (x * y)) = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          have hc : (y * x)⁻¹ * (x * y) = ⁅x⁻¹, y⁻¹⁆ := by
            rw [commutatorElement_def]; group
          rw [hc]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        calc π (x * y) = π (y * x) * π ((y * x)⁻¹ * (x * y)) := by
              rw [← map_mul]; congr 1; group
          _ = π (y * x) := by rw [h1, mul_one]
  have hAbar_pos : 0 < A_bar.card := Finset.card_pos.mpr (by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A_K.card)
    exact ⟨π a, Finset.mem_image_of_mem π ha⟩)
  by_contra hnot_coset
  have hAbar2 : 2 ≤ A_bar.card := by
    by_contra hlt2
    have hc1 : A_bar.card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A_K.card)
    apply hnot_coset
    refine ⟨a₀, ha₀A, fun b hb => ?_⟩
    have ha0q : π a₀ = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_image_of_mem π ha₀A)
    have hbq : π b = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_image_of_mem π hb)
    have h1 : π (a₀⁻¹ * b) = 1 := by rw [map_mul, map_inv, ha0q, hbq, inv_mul_cancel]
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact h1
  have hfib_ge2 : ∀ q ∈ A_bar, 2 ≤ (A_K.filter (fun x => π x = q)).card := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨a, haA, rfl⟩
    obtain ⟨b, hbA, hba, hπba⟩ := stepB_fiber_ge_two hk4 A_K hAcard hR_eq π hQ_comm a haA
    have hsub : ({a, b} : Finset K) ⊆ A_K.filter (fun x => π x = π a) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haA, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hbA, hπba⟩
    exact (Finset.card_pair hba.symm).symm ▸ Finset.card_le_card hsub
  have hex_other : ∀ q ∈ A_bar, ∃ b₁ b₂ : K,
      b₁ ∈ A_K \ A_K.filter (fun x => π x = q) ∧
      b₂ ∈ A_K \ A_K.filter (fun x => π x = q) ∧ b₁ ≠ b₂ ∧ π b₁ = π b₂ := fun q hq => by
    obtain ⟨q', hq'mem, hq'ne⟩ := Finset.exists_mem_ne (by omega : 1 < A_bar.card) q
    have hq'2 := hfib_ge2 q' hq'mem
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_K.filter (fun x => π x = q')).card)
    have hb₁f := Finset.mem_filter.mp hb₁
    have hb₂f := Finset.mem_filter.mp hb₂
    exact ⟨b₁, b₂,
      Finset.mem_sdiff.mpr ⟨hb₁f.1, fun hm => hq'ne (hb₁f.2.symm.trans (Finset.mem_filter.mp hm).2)⟩,
      Finset.mem_sdiff.mpr ⟨hb₂f.1, fun hm => hq'ne (hb₂f.2.symm.trans (Finset.mem_filter.mp hm).2)⟩,
      hne, hb₁f.2.trans hb₂f.2.symm⟩
  have hX_fiber_ge : ∀ q ∈ A_bar,
      (distinctProdSet ((A_K.filter (fun x => π x = q)).card - 1) (A_K.filter (fun x => π x = q))).card ≤
      ((distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)).card := by
    intro q hq
    let A_q := A_K.filter (fun x => π x = q)
    let R_q := A_K \ A_q
    let X_q := (distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)
    obtain ⟨v, hv⟩ := distinctProdSet_full_nonempty R_q
    rcases mem_distinctProdSet.mp hv with ⟨L_R, hLR_nd, hLR_sub, hLR_len, rfl⟩
    have hAq_lt : A_q.card < k := by
      rcases hex_other q hq with ⟨b₁, _, hb₁R, _⟩
      have hss : A_q ⊂ A_K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hm := (Finset.mem_sdiff.mp hb₁R).1
        rw [← heq] at hm
        exact (Finset.mem_sdiff.mp hb₁R).2 hm⟩
      simpa [hAcard] using Finset.card_lt_card hss
    have hRq_card : R_q.card = k - A_q.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAcard]
    have hAq2 : 2 ≤ A_q.card := hfib_ge2 q hq
    have hsub : (distinctProdSet (A_q.card - 1) A_q).image (· * L_R.prod) ⊆ X_q := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      rcases mem_distinctProdSet.mp hu with ⟨L_q, hLq_nd, hLq_sub, hLq_len, rfl⟩
      have hdisj : ∀ x ∈ L_q, x ∉ L_R := fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (hLR_sub x hx2)).2 (hLq_sub x hx1)
      have hLA : ∀ x ∈ L_q ++ L_R, x ∈ A_K := fun x hx => by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (Finset.mem_filter.mp (hLq_sub x hx1)).1
        · exact (Finset.mem_sdiff.mp (hLR_sub x hx2)).1
      have hsub_q : L_q.toFinset ⊆ A_q := fun x hx => hLq_sub x (List.mem_toFinset.mp hx)
      have hdiff_q : (A_q \ L_q.toFinset).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hsub_q, List.toFinset_card_of_nodup hLq_nd, hLq_len]; omega)
      rcases hdiff_q with ⟨c, hc⟩
      rw [Finset.mem_sdiff] at hc
      have hcAq : c ∈ A_q := hc.1
      have hcA : c ∈ A_K := (Finset.mem_filter.mp hcAq).1
      have hπc : π c = q := (Finset.mem_filter.mp hcAq).2
      have hc_not : c ∉ L_q ++ L_R := fun hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact hc.2 (List.mem_toFinset.mpr h1)
        · exact (Finset.mem_sdiff.mp (hLR_sub c h2)).2 hcAq
      have hnd_all : (L_q ++ L_R).Nodup := hLq_nd.append hLR_nd hdisj
      have hlen_all : (L_q ++ L_R).length = k - 1 := by
        simp [hLq_len, hLR_len, hRq_card]; omega
      have hmemX : (L_q ++ L_R).prod ∈ distinctProdSet (k - 1) A_K :=
        mem_distinctProdSet.mpr ⟨L_q ++ L_R, hnd_all, hLA, hlen_all, rfl⟩
      have hπ_all := pi_prod_omit_one π hQ_comm A_K hnd_all hLA (by rw [hAcard]; exact hlen_all) c hcA hc_not
      rw [hπc] at hπ_all
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [List.prod_append] at hmemX
        exact hmemX
      · rw [← List.prod_append]; exact eq_mul_inv_of_mul_eq hπ_all
    calc (distinctProdSet (A_q.card - 1) A_q).card
        = ((distinctProdSet (A_q.card - 1) A_q).image (· * L_R.prod)).card :=
          (Finset.card_image_of_injective _ (fun x y h => mul_right_cancel h)).symm
      _ ≤ X_q.card := Finset.card_le_card hsub
  have hex_lt : ∃ q ∈ A_bar,
      ((distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)).card <
      (A_K.filter (fun x => π x = q)).card := by
    by_contra hge_all
    push Not at hge_all
    have hsum_X_le : (∑ q ∈ A_bar,
        ((distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)).card) ≤
        (distinctProdSet (k - 1) A_K).card := by
      have hsub : A_bar.biUnion (fun q =>
          (distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)) ⊆
          distinctProdSet (k - 1) A_K := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
        exact (Finset.mem_filter.mp hxq).1
      have hdisj : Set.PairwiseDisjoint (A_bar : Set (K ⧸ commutator K)) (fun q =>
          (distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)) := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        have hinv : q₁⁻¹ = q₂⁻¹ := mul_left_cancel (h1.symm.trans h2)
        exact hne (inv_inj.mp hinv)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hsum_A : ∑ q ∈ A_bar, (A_K.filter (fun x => π x = q)).card = k := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := π) (s := A_K) (t := A_bar)
        fun a ha => Finset.mem_image_of_mem π ha
      rw [hAcard] at h1
      exact h1.symm
    have h1 := Finset.sum_le_sum hge_all
    rw [hsum_A] at h1
    omega
  rcases hex_lt with ⟨q, hq, hX_lt⟩
  let A_q := A_K.filter (fun x => π x = q)
  have hAq_lt : A_q.card < k := by
    rcases hex_other q hq with ⟨b₁, _, hb₁R, _⟩
    have hss : A_q ⊂ A_K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
      have hm := (Finset.mem_sdiff.mp hb₁R).1
      rw [← heq] at hm
      exact (Finset.mem_sdiff.mp hb₁R).2 hm⟩
    simpa [hAcard] using Finset.card_lt_card hss
  have hAq2 : 2 ≤ A_q.card := hfib_ge2 q hq
  have hXd_lt : (distinctProdSet (A_q.card - 1) A_q).card < A_q.card :=
    (hX_fiber_ge q hq).trans_lt hX_lt
  have hd3 : IsD3Triple A_q := by
    by_contra hnot_d3
    have := hIH A_q (by omega) hAq_lt hnot_d3
    omega
  rcases hd3 with ⟨a, h, hh1, hh3, hhc, heq⟩
  have hAq_card3 : A_q.card = 3 := by
    have hd := d3_distinct a hh1 hh3
    rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
  have hX_lt3 : ((distinctProdSet (k - 1) A_K).filter (fun x => π x = π A_K.toList.prod * q⁻¹)).card < 3 := by
    simpa [A_q, hAq_card3] using hX_lt
  exact stepB_d3_fiber_impossible A_K hAcard hAK_gen π rfl hQ_comm q a h hh1 hh3 hhc heq hX_lt3
    (hex_other q hq)

private lemma distinctProdSet_injOn {K Q : Type*} [Group K] [Group Q] [DecidableEq K] [DecidableEq Q]
    (f : K →* Q) {B : Finset K} (hinj : ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b) (m : ℕ) :
    distinctProdSet m (B.image f) = (distinctProdSet m B).image f := by
  ext y
  simp only [Finset.mem_image, mem_distinctProdSet]
  constructor
  · rintro ⟨L, hnd, hLB, hlen, rfl⟩
    have hlift : ∀ L : List Q, L.Nodup → (∀ q ∈ L, q ∈ B.image f) →
        ∃ L' : List K, L'.map f = L ∧ (∀ a ∈ L', a ∈ B) ∧ L'.Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact ⟨[], rfl, fun _ hm => by simp at hm, List.nodup_nil⟩
      | cons q L ih =>
        intro hnd hqL
        obtain ⟨a, haB, haq⟩ := Finset.mem_image.mp (hqL q List.mem_cons_self)
        obtain ⟨L', hmap, hL'B, hL'nd⟩ :=
          ih (List.nodup_cons.mp hnd).2 (fun r hr => hqL r (List.mem_cons_of_mem q hr))
        have haL' : a ∉ L' := fun hm => by
          have hmem : q ∈ L := by rw [← haq, ← hmap]; exact List.mem_map_of_mem hm
          exact (List.nodup_cons.mp hnd).1 hmem
        exact ⟨a :: L', by simp [hmap, haq], fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact haB
          · exact hL'B x hx',
          List.nodup_cons.mpr ⟨haL', hL'nd⟩⟩
    obtain ⟨L', hmap, hL'B, hL'nd⟩ := hlift L hnd fun q hq => Finset.mem_image.mpr (hLB q hq)
    refine ⟨L'.prod, ⟨L', hL'nd, hL'B, ?_, rfl⟩, ?_⟩
    · have := congrArg List.length hmap
      simpa using this.trans hlen
    · rw [← hmap, MonoidHom.map_list_prod]
  · rintro ⟨x, ⟨L, hnd, hLB, hlen, rfl⟩, rfl⟩
    refine ⟨L.map f, hnd.map_on (fun a ha b hb hab => hinj a (hLB a ha) b (hLB b hb) hab),
      fun q hq => ?_, by simp [hlen], ?_⟩
    · rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
      exact ⟨a, hLB a ha, rfl⟩
    · rw [MonoidHom.map_list_prod]

/-- **Step C(i)**: Rules out a nontrivial right stabilizer `N = {n ∈ [K, K] : X_K * n = X_K}`.
Coset decomposition gives `r * d = k - 1` (`d = |N| ≥ 2`) and `|π_N(A_K)| ≥ r + 1`; lifting a
suitable non-`D₃`-triple subset of `π_N(A_K)` (or using `m = 3` at `r = 2` for a `D₃`-triple image)
contradicts the inductive hypothesis in `K / N`. -/
private lemma stepC_quotient_impossible {K : Type u} [Group K] [DecidableEq K]
    {k : ℕ} (hk4 : 4 ≤ k) (A_K : Finset K) (hAcard : A_K.card = k)
    (hXK_card : (distinctProdSet (k - 1) A_K).card = k - 1)
    (N : Subgroup K) [hN_norm : N.Normal] (hN_ne : N ≠ ⊥)
    (hN_stab : ∀ n ∈ N, (distinctProdSet (k - 1) A_K).image (· * n) = distinctProdSet (k - 1) A_K)
    (hIH : ∀ {H : Type u} [Group H] [DecidableEq H] (B : Finset H),
      1 ≤ B.card → B.card < k → ¬ IsD3Triple B → B.card ≤ (distinctProdSet (B.card - 1) B).card) : False := by
  classical
  let X_K := distinctProdSet (k - 1) A_K
  have hX_ne : X_K.Nonempty := Finset.card_pos.mp (by rw [hXK_card]; omega)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hfin_N : Finite ↥N := by
    refine Finite.of_injective (fun n : ↥N => (⟨x₀ * n.1, by
      have hm : x₀ * n.1 ∈ X_K.image (· * n.1) := Finset.mem_image_of_mem _ hx₀
      rwa [hN_stab n.1 n.2] at hm⟩ : X_K)) ?_
    intro n₁ n₂ hn
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hn))
  have : Fintype ↥N := Fintype.ofFinite ↥N
  let d := Fintype.card ↥N
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have hc1 : d ≤ 1 := by omega
    have hbot : N = ⊥ := by
      rw [eq_bot_iff]; intro n hn
      have hcard1 := Fintype.card_le_one_iff_subsingleton.mp hc1
      have : (⟨n, hn⟩ : ↥N) = (1 : ↥N) := Subsingleton.elim _ _
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
    exact hN_ne hbot
  let Q := K ⧸ N
  let π_N : K →* Q := QuotientGroup.mk' N
  let A_bar := A_K.image π_N
  let X_bar := X_K.image π_N
  let r := X_bar.card
  have hfib_X : ∀ q ∈ X_bar, (X_K.filter (fun x => π_N x = q)).card = d := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨x, hxX, rfl⟩
    have himg : (Finset.univ : Finset ↥N).image (fun n => x * n.1) =
        X_K.filter (fun y => π_N y = π_N x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨?_, ?_⟩
        · have hm := Finset.mem_image_of_mem (· * n.1) hxX
          rwa [hN_stab n.1 n.2] at hm
        · have hnq : π_N n.1 = 1 := by
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact n.2
          rw [map_mul, hnq, mul_one]
      · rintro ⟨_, hyq⟩
        have hmem : x⁻¹ * y ∈ N := by
          have h1 : π_N (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hyq, inv_mul_cancel]
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
          exact h1
        exact ⟨⟨x⁻¹ * y, hmem⟩, by group⟩
    rw [← himg, Finset.card_image_of_injective _ (fun n₁ n₂ hm => Subtype.ext (mul_left_cancel hm)),
      Finset.card_univ]
  have hrd : r * d = k - 1 := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := π_N) (s := X_K) (t := X_bar)
      fun x hx => Finset.mem_image_of_mem π_N hx
    rw [hXK_card] at hsum
    have hsum2 : (∑ q ∈ X_bar, (X_K.filter (fun x => π_N x = q)).card) = r * d := by
      rw [Finset.sum_congr rfl hfib_X, Finset.sum_const, smul_eq_mul]
    exact hsum2.symm.trans hsum.symm
  have hr_pos : 1 ≤ r := by
    rw [← hXK_card] at hrd
    by_contra hr0
    have hz : r = 0 := by omega
    rw [hz, zero_mul] at hrd
    omega
  have hk_le_Abar : k ≤ A_bar.card * d := by
    have hfib_le : ∀ q ∈ A_bar, (A_K.filter (fun a => π_N a = q)).card ≤ d := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨a_q, _, rfl⟩
      have hsub : (A_K.filter (fun a => π_N a = π_N a_q)).image (fun a => a_q⁻¹ * a) ⊆
          (Finset.univ : Finset ↥N).image Subtype.val := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        have haq := (Finset.mem_filter.mp ha).2
        have hmem : a_q⁻¹ * a ∈ N := by
          have h1 : π_N (a_q⁻¹ * a) = 1 := by rw [map_mul, map_inv, haq, inv_mul_cancel]
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
          exact h1
        exact Finset.mem_image.mpr ⟨⟨a_q⁻¹ * a, hmem⟩, Finset.mem_univ _, rfl⟩
      calc (A_K.filter (fun a => π_N a = π_N a_q)).card
          = ((A_K.filter (fun a => π_N a = π_N a_q)).image (fun a => a_q⁻¹ * a)).card :=
            (Finset.card_image_of_injective _ (fun x y hm => mul_left_cancel hm)).symm
        _ ≤ ((Finset.univ : Finset ↥N).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset ↥N).card := Finset.card_image_le
    have hsum := Finset.card_eq_sum_card_fiberwise (f := π_N) (s := A_K) (t := A_bar) fun a ha =>
      Finset.mem_image_of_mem π_N ha
    rw [hAcard] at hsum
    calc k = ∑ q ∈ A_bar, (A_K.filter (fun a => π_N a = q)).card := hsum
      _ ≤ ∑ _ ∈ A_bar, d := Finset.sum_le_sum hfib_le
      _ = A_bar.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hr_lt_Abar : r + 1 ≤ A_bar.card := by
    by_contra hle
    have hA_le : A_bar.card ≤ r := by omega
    have h1 : k ≤ r * d := hk_le_Abar.trans (Nat.mul_le_mul_right d hA_le)
    omega
  have hlift : ∀ S_bar : Finset Q, S_bar ⊆ A_bar →
      ∃ B ⊆ A_K, B.card = S_bar.card ∧ B.image π_N = S_bar := by
    intro S_bar
    induction S_bar using Finset.induction_on with
    | empty => intro _; exact ⟨∅, Finset.empty_subset _, rfl, rfl⟩
    | @insert q S hq ih =>
      intro hS
      rcases ih (Finset.Subset.trans (Finset.subset_insert _ _) hS) with ⟨B, hBA, hBc, hBim⟩
      rcases Finset.mem_image.mp (hS (Finset.mem_insert_self q S)) with ⟨a, ha, rfl⟩
      have haB : a ∉ B := fun hm => hq (hBim ▸ Finset.mem_image_of_mem _ hm)
      exact ⟨insert a B, Finset.insert_subset ha hBA,
        by rw [Finset.card_insert_of_notMem haB, hBc, Finset.card_insert_of_notMem hq],
        by rw [Finset.image_insert, hBim]⟩
  have hpush_mul : ∀ {B : Finset K} {m : ℕ} {w : K}
      (hBA : B ⊆ A_K) (hBim_card : B.card = (B.image π_N).card)
      (hm_eq : m + (A_K \ B).card = k - 1) (hw : w ∈ distinctProdSet (A_K \ B).card (A_K \ B)),
      (distinctProdSet m (B.image π_N)).card ≤ r := by
    intro B m w hBA hBim_card hm_eq hw
    have hinj_B : ∀ a ∈ B, ∀ b ∈ B, π_N a = π_N b → a = b :=
      Finset.card_image_iff.mp hBim_card.symm
    have hsub_X : (distinctProdSet m B).image (· * w) ⊆ X_K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      have h1 := distinctProdSet_add_mul (disjoint_sdiff_self_right : Disjoint B (A_K \ B)) hu hw
      rwa [hm_eq, Finset.union_sdiff_of_subset hBA] at h1
    have hsub_bar : ((distinctProdSet m B).image π_N).image (· * π_N w) ⊆ X_bar := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
      rw [← map_mul]
      exact Finset.mem_image_of_mem π_N (hsub_X (Finset.mem_image_of_mem _ hu))
    rw [distinctProdSet_injOn π_N hinj_B m]
    calc ((distinctProdSet m B).image π_N).card
        = (((distinctProdSet m B).image π_N).image (· * π_N w)).card :=
          (Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)).symm
      _ ≤ X_bar.card := Finset.card_le_card hsub_bar
  have hpush_mul_rem : ∀ {B : Finset K} {m s : ℕ} {w : K}
      (hBA : B ⊆ A_K) (hBim_card : B.card = (B.image π_N).card)
      (hm_eq : m + s = k - 1) (hw : w ∈ distinctProdSet s (A_K \ B)),
      (distinctProdSet m (B.image π_N)).card ≤ r := by
    intro B m s w hBA hBim_card hm_eq hw
    have hinj_B : ∀ a ∈ B, ∀ b ∈ B, π_N a = π_N b → a = b :=
      Finset.card_image_iff.mp hBim_card.symm
    have hsub_X : (distinctProdSet m B).image (· * w) ⊆ X_K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      have h1 := distinctProdSet_add_mul (disjoint_sdiff_self_right : Disjoint B (A_K \ B)) hu hw
      rwa [hm_eq, Finset.union_sdiff_of_subset hBA] at h1
    have hsub_bar : ((distinctProdSet m B).image π_N).image (· * π_N w) ⊆ X_bar := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
      rw [← map_mul]
      exact Finset.mem_image_of_mem π_N (hsub_X (Finset.mem_image_of_mem _ hu))
    rw [distinctProdSet_injOn π_N hinj_B m]
    calc ((distinctProdSet m B).image π_N).card
        = (((distinctProdSet m B).image π_N).image (· * π_N w)).card :=
          (Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)).symm
      _ ≤ X_bar.card := Finset.card_le_card hsub_bar
  by_cases hA_d3 : IsD3Triple A_bar
  · have hA_bar_c : A_bar.card = 3 := by
      rcases hA_d3 with ⟨a, h, hh1, hh3, _, heq⟩
      have hd' := d3_distinct a hh1 hh3
      rw [heq, Finset.card_insert_of_notMem (by simp [hd'.1, hd'.2.1]), Finset.card_pair hd'.2.2]
    rcases (by omega : r = 1 ∨ r = 2) with hr1 | hr2
    · obtain ⟨S_bar, hSA, hSc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ A_bar.card)
      obtain ⟨B, hBA, hBc, hBim⟩ := hlift S_bar hSA
      obtain ⟨w, hw⟩ := distinctProdSet_full_nonempty (A_K \ B)
      have hle1 := hpush_mul (m := 1) hBA (by rw [hBc, hBim, hSc])
        (by rw [Finset.card_sdiff_of_subset hBA, hAcard, hBc]; omega) hw
      have h2 := hIH S_bar (by omega) (by omega) (fun ⟨a, h, hh1, hh3, _, heq⟩ => by
        have hd' := d3_distinct a hh1 hh3
        have h3 : S_bar.card = 3 := by
          rw [heq, Finset.card_insert_of_notMem (by simp [hd'.1, hd'.2.1]), Finset.card_pair hd'.2.2]
        omega)
      rw [hBim] at hle1
      rw [hSc, show (2 : ℕ) - 1 = 1 by rfl] at h2
      rw [hr1] at hle1
      omega
    · have hk5 : 5 ≤ k := by
        rw [hr2] at hrd
        omega
      obtain ⟨B, hBA, hBc, hBim⟩ := hlift A_bar Finset.Subset.rfl
      have hrem_card : (A_K \ B).card = k - 3 := by
        rw [Finset.card_sdiff_of_subset hBA, hAcard, hBc, hA_bar_c]
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (A_K \ B).card)
      let R' := (A_K \ B).erase c₀
      have hR'_card : R'.card = k - 4 := by rw [Finset.card_erase_of_mem hc₀, hrem_card]; omega
      have hw : R'.toList.prod ∈ distinctProdSet (k - 4) (A_K \ B) := mem_distinctProdSet.mpr
        ⟨R'.toList, Finset.nodup_toList R', fun x hx => Finset.mem_of_mem_erase (Finset.mem_toList.mp hx),
          by rw [Finset.length_toList, hR'_card], rfl⟩
      have hle2 := hpush_mul_rem (m := 3) (s := k - 4) hBA (by rw [hBc, hBim, hA_bar_c]) (by omega) hw
      rw [hBim] at hle2
      rcases hA_d3 with ⟨a, h, hh1, hh3, hhc, heq⟩
      rw [heq, distinctProdSet_three_of_isD3Triple hh1 hh3 hhc] at hle2
      have hd' := d3_distinct (a ^ 3) hh1 hh3
      have hcard3 : ({a ^ 3, a ^ 3 * h, a ^ 3 * h ^ 2} : Finset Q).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hd'.1, hd'.2.1]), Finset.card_pair hd'.2.2]
      rw [hcard3, hr2] at hle2
      omega
  · by_cases hA_3 : A_bar.card = 3
    · rcases (by omega : r = 1 ∨ r = 2) with hr1 | hr2
      · obtain ⟨S_bar, hSA, hSc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ A_bar.card)
        obtain ⟨B, hBA, hBc, hBim⟩ := hlift S_bar hSA
        obtain ⟨w, hw⟩ := distinctProdSet_full_nonempty (A_K \ B)
        have hle1 := hpush_mul (m := 1) hBA (by rw [hBc, hBim, hSc])
          (by rw [Finset.card_sdiff_of_subset hBA, hAcard, hBc]; omega) hw
        rw [hBim, distinctProdSet_one, hSc, hr1] at hle1
        omega
      · have hk5 : 5 ≤ k := by
          rw [hr2] at hrd
          omega
        obtain ⟨B, hBA, hBc, hBim⟩ := hlift A_bar Finset.Subset.rfl
        obtain ⟨w, hw⟩ := distinctProdSet_full_nonempty (A_K \ B)
        have hle2 := hpush_mul (m := 2) hBA (by rw [hBc, hBim, hA_3])
          (by rw [Finset.card_sdiff_of_subset hBA, hAcard, hBc, hA_3]; omega) hw
        have h3 := hIH A_bar (by omega) (by omega) hA_d3
        rw [hBim, hr2] at hle2
        rw [hA_3, show (3 : ℕ) - 1 = 2 by rfl] at h3
        omega
    · let t := if r = 1 then 2 else if r = 2 then 4 else r + 1
      have ht_le : t ≤ A_bar.card := by dsimp [t]; split_ifs <;> omega
      have ht_ne3 : t ≠ 3 := by dsimp [t]; split_ifs <;> omega
      have ht_lt_k : t < k := by
        dsimp [t]
        split_ifs with hr1 hr2
        · omega
        · rw [hr2] at hrd; omega
        · have h2r : 2 * r ≤ r * d := by nlinarith [Nat.mul_le_mul_left r hd2]
          omega
      have hr_lt_t : r < t := by dsimp [t]; split_ifs <;> omega
      obtain ⟨S_bar, hSA, hSc⟩ := Finset.exists_subset_card_eq ht_le
      obtain ⟨B, hBA, hBc, hBim⟩ := hlift S_bar hSA
      obtain ⟨w, hw⟩ := distinctProdSet_full_nonempty (A_K \ B)
      have hle_r := hpush_mul (m := t - 1) hBA (by rw [hBc, hBim, hSc])
        (by rw [Finset.card_sdiff_of_subset hBA, hAcard, hBc]; omega) hw
      have h_not_d3 : ¬ IsD3Triple S_bar := fun ⟨a, h, hh1, hh3, _, heq⟩ => by
        have hd' := d3_distinct a hh1 hh3
        have h3 : S_bar.card = 3 := by
          rw [heq, Finset.card_insert_of_notMem (by simp [hd'.1, hd'.2.1]), Finset.card_pair hd'.2.2]
        omega
      have ht_ge : t ≤ (distinctProdSet (t - 1) S_bar).card := by
        have h1 := hIH S_bar (by omega) (hSc ▸ ht_lt_k) h_not_d3
        rwa [hSc] at h1
      rw [hBim] at hle_r
      omega

/-- **Step C(ii)**: Rules out `[K, K] ≤ ⟨g⟩` with `S₁ ⊆ {g, g⁻¹}`. Conjugation invariance gives
`a₀⁻¹ * g * a₀ ∈ {g, g⁻¹}`: centralizing `g` makes `K` abelian (`g = 1`), while inverting `g`
forces `[a₀, a₀ * y] = y^2 ∈ {1, g, g⁻¹}` for `y ∈ a₀⁻¹ * A_K`, bounding `k = |A_K| ≤ 3`. -/
private lemma stepC_cyclic_impossible {K : Type*} [Group K] [DecidableEq K]
    {k : ℕ} (hk4 : 4 ≤ k) (A_K : Finset K) (hAcard : A_K.card = k) (hAK_gen : Subgroup.closure (A_K : Set K) = ⊤)
    (a₀ : K) (ha₀A : a₀ ∈ A_K) (hAM : ∀ b ∈ A_K, a₀⁻¹ * b ∈ commutator K)
    (g : K) (hgM : g ∈ commutator K) (hg1 : g ≠ 1) (hM_le : commutator K ≤ Subgroup.zpowers g)
    (X_K : Finset K)
    (hS_sub : ∀ r ∈ commutator K, r ≠ 1 → (X_K \ X_K.image (· * r)).card = 1 → r = g ∨ r = g⁻¹)
    (hS_inv : ∀ u : K, (X_K \ X_K.image (· * (u⁻¹ * g * u))).card = (X_K \ X_K.image (· * g)).card)
    (hg_b1 : (X_K \ X_K.image (· * g)).card = 1)
    (hcomm_b1 : ∀ a ∈ A_K, ∀ b ∈ A_K, a ≠ b → (X_K \ X_K.image (· * (a⁻¹ * b⁻¹ * a * b))).card ≤ 1)
    (hN_bot : ∀ r ∈ commutator K, (X_K \ X_K.image (· * r)).card = 0 → r = 1) : False := by
  have hconj_g : a₀⁻¹ * g * a₀ = g ∨ a₀⁻¹ * g * a₀ = g⁻¹ := by
    refine hS_sub (a₀⁻¹ * g * a₀) ((Subgroup.commutator_normal ⊤ ⊤).conj_mem' g hgM a₀) ?_ ?_
    · intro h1; apply hg1
      calc g = a₀ * (a₀⁻¹ * g * a₀) * a₀⁻¹ := by group
        _ = 1 := by rw [h1]; group
    · rw [hS_inv a₀, hg_b1]
  rcases hconj_g with hcomm_g | hinv_g
  · have ha₀_comm_g : a₀ * g = g * a₀ := by
      calc a₀ * g = a₀ * (a₀⁻¹ * g * a₀) := by rw [hcomm_g]
        _ = g * a₀ := by group
    have h_zpowers_comm : ∀ x ∈ Subgroup.zpowers g, ∀ y ∈ Subgroup.zpowers g, x * y = y * x := by
      intro x hx y hy
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨ix, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hy with ⟨iy, rfl⟩
      rw [← zpow_add, add_comm ix iy, zpow_add]
    have h_a0_zpow : ∀ x ∈ Subgroup.zpowers g, a₀ * x = x * a₀ := fun x hx => by
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨z, rfl⟩
      exact Commute.zpow_right ha₀_comm_g z
    have hgen_comm : ∀ u ∈ A_K, ∀ v ∈ A_K, u * v = v * u := fun u hu v hv => by
      have huM : a₀⁻¹ * u ∈ Subgroup.zpowers g := hM_le (hAM u hu)
      have hvM : a₀⁻¹ * v ∈ Subgroup.zpowers g := hM_le (hAM v hv)
      have hu_eq : u = a₀ * (a₀⁻¹ * u) := by group
      have hv_eq : v = a₀ * (a₀⁻¹ * v) := by group
      rw [hu_eq, hv_eq]
      calc a₀ * (a₀⁻¹ * u) * (a₀ * (a₀⁻¹ * v))
          = a₀ * ((a₀⁻¹ * u) * a₀) * (a₀⁻¹ * v) := by group
        _ = a₀ * (a₀ * (a₀⁻¹ * u)) * (a₀⁻¹ * v) := by rw [h_a0_zpow _ huM]
        _ = a₀ * a₀ * ((a₀⁻¹ * u) * (a₀⁻¹ * v)) := by group
        _ = a₀ * a₀ * ((a₀⁻¹ * v) * (a₀⁻¹ * u)) := by rw [h_zpowers_comm _ huM _ hvM]
        _ = a₀ * (a₀ * (a₀⁻¹ * v)) * (a₀⁻¹ * u) := by group
        _ = a₀ * ((a₀⁻¹ * v) * a₀) * (a₀⁻¹ * u) := by rw [h_a0_zpow _ hvM]
        _ = a₀ * (a₀⁻¹ * v) * (a₀ * (a₀⁻¹ * u)) := by group
    have hK_comm : ∀ x y : K, x * y = y * x := by
      have step1 : ∀ u ∈ A_K, ∀ y : K, u * y = y * u := fun u hu y => by
        let Cu : Subgroup K :=
          { carrier := {y : K | u * y = y * u}
            one_mem' := by simp
            mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
              change u * y₁ = y₁ * u at hy₁; change u * y₂ = y₂ * u at hy₂
              change u * (y₁ * y₂) = y₁ * y₂ * u
              rw [← mul_assoc, hy₁, mul_assoc, hy₂, mul_assoc]
            inv_mem' := fun {y} hy => by
              change u * y = y * u at hy
              change u * y⁻¹ = y⁻¹ * u
              calc u * y⁻¹ = y⁻¹ * (y * u) * y⁻¹ := by group
                _ = y⁻¹ * (u * y) * y⁻¹ := by rw [hy]
                _ = y⁻¹ * u := by group }
        exact ((Subgroup.closure_le Cu).mpr fun v hv => hgen_comm u hu v hv) (hAK_gen ▸ Subgroup.mem_top y)
      intro x y
      let Cy : Subgroup K :=
        { carrier := {x : K | x * y = y * x}
          one_mem' := by simp
          mul_mem' := fun {x₁ x₂} hx₁ hx₂ => by
            change x₁ * y = y * x₁ at hx₁; change x₂ * y = y * x₂ at hx₂
            change x₁ * x₂ * y = y * (x₁ * x₂)
            rw [mul_assoc, hx₂, ← mul_assoc, hx₁, mul_assoc]
          inv_mem' := fun {x} hx => by
            change x * y = y * x at hx
            change x⁻¹ * y = y * x⁻¹
            calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
              _ = x⁻¹ * (x * y) * x⁻¹ := by rw [hx]
              _ = y * x⁻¹ := by group }
      exact ((Subgroup.closure_le Cy).mpr fun u hu => step1 u hu y) (hAK_gen ▸ Subgroup.mem_top x)
    have hbot : commutator K = ⊥ := by
      rw [eq_bot_iff]; change ⁅(⊤ : Subgroup K), ⊤⁆ ≤ ⊥; rw [Subgroup.commutator_le]
      rintro x - y -; rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hK_comm x y
    rw [hbot, Subgroup.mem_bot] at hgM
    exact hg1 hgM
  · let A_M : Finset K := A_K.image (fun b => a₀⁻¹ * b)
    have hAM_card : A_M.card = k := by
      rw [Finset.card_image_of_injective _ (fun x y hm => mul_left_cancel hm), hAcard]
    have hconj_zpow : ∀ z : ℤ, a₀⁻¹ * (g ^ z)⁻¹ * a₀ = g ^ z := fun z => by
      have hgi : a₀⁻¹ * g⁻¹ * a₀ = g := by
        calc a₀⁻¹ * g⁻¹ * a₀ = (a₀⁻¹ * g * a₀)⁻¹ := by group
          _ = g := by rw [hinv_g, inv_inv]
      have hnat : ∀ n : ℕ, a₀⁻¹ * g ^ n * a₀ = (g⁻¹) ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          calc a₀⁻¹ * g ^ (n + 1) * a₀ = (a₀⁻¹ * g ^ n * a₀) * (a₀⁻¹ * g * a₀) := by
                rw [pow_succ]; group
            _ = (g⁻¹) ^ n * g⁻¹ := by rw [ih, hinv_g]
            _ = (g⁻¹) ^ (n + 1) := (pow_succ _ _).symm
      cases z with
      | ofNat n =>
        have h1 := congrArg (·⁻¹) (hnat n)
        simpa [inv_pow, mul_assoc] using h1
      | negSucc n =>
        calc a₀⁻¹ * (g ^ Int.negSucc n)⁻¹ * a₀ = a₀⁻¹ * g ^ (n + 1) * a₀ := by
              rw [zpow_negSucc, inv_inv]
          _ = (g⁻¹) ^ (n + 1) := hnat (n + 1)
          _ = g ^ Int.negSucc n := by rw [zpow_negSucc, inv_pow]
    have hAM_sq : ∀ y ∈ A_M, y ∈ Subgroup.zpowers g ∧ (y ^ 2 = 1 ∨ y ^ 2 = g ∨ y ^ 2 = g⁻¹) := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have hyM : a₀⁻¹ * b ∈ commutator K := hAM b hb
      have hyZ : a₀⁻¹ * b ∈ Subgroup.zpowers g := hM_le hyM
      refine ⟨hyZ, ?_⟩
      by_cases hy2 : (a₀⁻¹ * b) ^ 2 = 1
      · left; exact hy2
      · right
        have hba : b ≠ a₀ := fun heq => hy2 (by rw [heq, inv_mul_cancel, one_pow])
        rcases Subgroup.mem_zpowers_iff.mp hyZ with ⟨z, hz⟩
        have hcomm_eq : a₀⁻¹ * b⁻¹ * a₀ * b = (a₀⁻¹ * b) ^ 2 := by
          have hb_eq : b = a₀ * g ^ z := by rw [hz]; group
          calc a₀⁻¹ * b⁻¹ * a₀ * b = a₀⁻¹ * (a₀ * g ^ z)⁻¹ * a₀ * (a₀ * g ^ z) := by rw [hb_eq]
            _ = (a₀⁻¹ * (g ^ z)⁻¹ * a₀) * g ^ z := by group
            _ = (a₀⁻¹ * b) ^ 2 := by rw [hconj_zpow z, hz, sq]
        have hcle1 := hcomm_b1 a₀ ha₀A b hb hba.symm
        rw [hcomm_eq] at hcle1
        have hce1 : (X_K \ X_K.image (· * (a₀⁻¹ * b) ^ 2)).card = 1 := by
          by_contra hcne
          have h0 : (X_K \ X_K.image (· * (a₀⁻¹ * b) ^ 2)).card = 0 := by omega
          exact hy2 (hN_bot _ ((commutator K).pow_mem hyM 2) h0)
        exact hS_sub _ ((commutator K).pow_mem hyM 2) hy2 hce1
    by_cases hno_inv : ∀ t : K, t ∈ Subgroup.zpowers g → t ^ 2 = 1 → t = 1
    · have hinj_sq : Set.InjOn (fun y : K => y ^ 2) A_M := fun y₁ hy₁ y₂ hy₂ heq => by
        rcases hAM_sq y₁ hy₁ with ⟨hz1, _⟩
        rcases hAM_sq y₂ hy₂ with ⟨hz2, _⟩
        rcases Subgroup.mem_zpowers_iff.mp hz1 with ⟨z₁, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp hz2 with ⟨z₂, rfl⟩
        have hcomm12 : g ^ z₁ * (g ^ z₂)⁻¹ = (g ^ z₂)⁻¹ * g ^ z₁ := by
          rw [← zpow_neg, ← zpow_add, add_comm z₁ (-z₂), zpow_add]
        have hsq1 : (g ^ z₁ * (g ^ z₂)⁻¹) ^ 2 = 1 := by
          calc (g ^ z₁ * (g ^ z₂)⁻¹) ^ 2 = (g ^ z₁ * (g ^ z₂)⁻¹) * (g ^ z₁ * (g ^ z₂)⁻¹) := sq _
            _ = (g ^ z₁ * g ^ z₁) * ((g ^ z₂)⁻¹ * (g ^ z₂)⁻¹) := by
                rw [mul_assoc (g ^ z₁) _ _, ← mul_assoc (g ^ z₂)⁻¹ (g ^ z₁), ← hcomm12]; group
            _ = (g ^ z₁) ^ 2 * ((g ^ z₂) ^ 2)⁻¹ := by rw [← sq, ← sq, inv_pow]
            _ = 1 := by dsimp only at heq; rw [heq, mul_inv_cancel]
        exact mul_inv_eq_one.mp (hno_inv _ (Subgroup.mul_mem _ hz1 (Subgroup.inv_mem _ hz2)) hsq1)
      have hsub3 : A_M.image (fun y => y ^ 2) ⊆ {1, g, g⁻¹} := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        rcases (hAM_sq y hy).2 with h | h | h <;> simp [h]
      have hle3 : A_M.card ≤ 3 := calc A_M.card
          = (A_M.image (fun y => y ^ 2)).card := (Finset.card_image_of_injOn hinj_sq).symm
        _ ≤ ({1, g, g⁻¹} : Finset K).card := Finset.card_le_card hsub3
        _ ≤ 3 := Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    · push Not at hno_inv
      rcases hno_inv with ⟨t, htZ, ht2, ht1⟩
      rcases Subgroup.mem_zpowers_iff.mp htZ with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun h => ht1 (by rw [h, zpow_zero])
      have h2m_pos : 0 < (2 * m).natAbs := Int.natAbs_pos.mpr (by omega)
      have hgn_pos : g ^ (2 * m).natAbs = 1 := by
        have h1 : g ^ (2 * m) = 1 := by rw [mul_comm, zpow_mul]; exact_mod_cast ht2
        have h2 : g ^ ((2 * m).natAbs : ℤ) = 1 := by
          rcases Int.natAbs_eq (2 * m) with heq | heq
          · rwa [← heq]
          · have hneg : ((2 * m).natAbs : ℤ) = -(2 * m) := by omega
            rw [hneg, zpow_neg, h1, inv_one]
        exact_mod_cast h2
      have hd_pos : 0 < orderOf g := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hgn_pos) h2m_pos
      have hd_zpow : ∀ r : ℤ, g ^ r = 1 ↔ (orderOf g : ℤ) ∣ r := fun r =>
        orderOf_dvd_iff_zpow_eq_one.symm
      have hdm : ¬ (orderOf g : ℤ) ∣ m := fun hd => ht1 ((hd_zpow m).mpr hd)
      have hd2m : (orderOf g : ℤ) ∣ 2 * m := (hd_zpow (2 * m)).mp (by rw [mul_comm, zpow_mul]; exact_mod_cast ht2)
      have heven_d : 2 ∣ orderOf g := by
        by_contra hodd
        let k0 : ℤ := (orderOf g / 2 : ℕ)
        have hmod : (orderOf g : ℤ) = 2 * k0 + 1 := by omega
        rcases hd2m with ⟨q, hq⟩
        have hmul : (orderOf g : ℤ) * (m - k0 * q) = m := by
          calc (orderOf g : ℤ) * (m - k0 * q) = (orderOf g : ℤ) * m - k0 * ((orderOf g : ℤ) * q) := by ring
            _ = (orderOf g : ℤ) * m - k0 * (2 * m) := by rw [← hq]
            _ = (2 * k0 + 1) * m - k0 * (2 * m) := by rw [hmod]
            _ = m := by ring
        exact hdm ⟨m - k0 * q, hmul.symm⟩
      obtain ⟨s, hs⟩ := heven_d
      have hs' : (orderOf g : ℤ) = 2 * s := by exact_mod_cast hs
      have hs_pos : 0 < s := by omega
      have h_no_g : ∀ r : ℤ, (g ^ r) ^ 2 ≠ g ∧ (g ^ r) ^ 2 ≠ g⁻¹ := fun r => by
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have h1 : g ^ (2 * r - 1) = 1 := by
            rw [zpow_sub, zpow_one, mul_comm 2 r, zpow_mul]
            exact_mod_cast (by rw [heq, mul_inv_cancel] : (g ^ r) ^ 2 * g⁻¹ = 1)
          have hdvd := (hd_zpow (2 * r - 1)).mp h1
          rw [hs'] at hdvd
          rcases hdvd with ⟨q, hq⟩
          have : 2 * r - 1 = 2 * ((s : ℤ) * q) := by linarith
          omega
        · have h1 : g ^ (2 * r + 1) = 1 := by
            rw [zpow_add, zpow_one, mul_comm 2 r, zpow_mul]
            exact_mod_cast (by rw [heq, inv_mul_cancel] : (g ^ r) ^ 2 * g = 1)
          have hdvd := (hd_zpow (2 * r + 1)).mp h1
          rw [hs'] at hdvd
          rcases hdvd with ⟨q, hq⟩
          have : 2 * r + 1 = 2 * ((s : ℤ) * q) := by linarith
          omega
      have hsm : (s : ℤ) ∣ m := by
        rw [hs'] at hd2m
        rcases hd2m with ⟨q, hq⟩
        exact ⟨q, by linarith⟩
      have hm_odd_quot : m / (s : ℤ) % 2 = 1 := by
        have h1 : m = (s : ℤ) * (m / (s : ℤ)) := (Int.mul_ediv_cancel' hsm).symm
        by_contra hne
        have hev : m / (s : ℤ) % 2 = 0 := by omega
        have hdiv : m / (s : ℤ) = 2 * (m / (s : ℤ) / 2) := by omega
        have h2d : (2 * (s : ℤ)) ∣ m := ⟨m / (s : ℤ) / 2, by
          calc m = (s : ℤ) * (m / (s : ℤ)) := h1
            _ = (s : ℤ) * (2 * (m / (s : ℤ) / 2)) := by conv_lhs => rw [hdiv]
            _ = 2 * (s : ℤ) * (m / (s : ℤ) / 2) := by ring⟩
        exact hdm (hs' ▸ h2d)
      have hAM_sub2 : A_M ⊆ {1, g ^ m} := fun y hy => by
        rcases hAM_sq y hy with ⟨hz, hsq_cases⟩
        rcases Subgroup.mem_zpowers_iff.mp hz with ⟨r, rfl⟩
        rcases hsq_cases with hr2 | hrg | hrgi
        · have hd2r : (orderOf g : ℤ) ∣ 2 * r := (hd_zpow (2 * r)).mp (by
            rw [mul_comm, zpow_mul]; exact_mod_cast hr2)
          have hsr : (s : ℤ) ∣ r := by
            rw [hs'] at hd2r; rcases hd2r with ⟨q, hq⟩; exact ⟨q, by linarith⟩
          have hr_eq : r = (s : ℤ) * (r / (s : ℤ)) := (Int.mul_ediv_cancel' hsr).symm
          by_cases hev : r / (s : ℤ) % 2 = 0
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            left
            have hdiv : r / (s : ℤ) = 2 * (r / (s : ℤ) / 2) := by omega
            have hr_mul : r = 2 * (s : ℤ) * (r / (s : ℤ) / 2) := by
              calc r = (s : ℤ) * (r / (s : ℤ)) := hr_eq
                _ = (s : ℤ) * (2 * (r / (s : ℤ) / 2)) := by conv_lhs => rw [hdiv]
                _ = 2 * (s : ℤ) * (r / (s : ℤ) / 2) := by ring
            exact (hd_zpow r).mpr (hs' ▸ ⟨r / (s : ℤ) / 2, hr_mul⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            have hm_eq : m = (s : ℤ) * (m / (s : ℤ)) := (Int.mul_ediv_cancel' hsm).symm
            have hdiv : r / (s : ℤ) - m / (s : ℤ) = 2 * ((r / (s : ℤ) - m / (s : ℤ)) / 2) := by omega
            have hrm : r - m = 2 * (s : ℤ) * ((r / (s : ℤ) - m / (s : ℤ)) / 2) := by
              calc r - m = (s : ℤ) * (r / (s : ℤ) - m / (s : ℤ)) := by
                    conv_lhs => rw [hr_eq, hm_eq]
                    ring
                _ = (s : ℤ) * (2 * ((r / (s : ℤ) - m / (s : ℤ)) / 2)) := by conv_lhs => rw [hdiv]
                _ = 2 * (s : ℤ) * ((r / (s : ℤ) - m / (s : ℤ)) / 2) := by ring
            have h1 : g ^ (r - m) = 1 := (hd_zpow (r - m)).mpr (hs' ▸ ⟨(r / (s : ℤ) - m / (s : ℤ)) / 2, hrm⟩)
            calc g ^ r = g ^ (r - m) * g ^ m := by rw [← zpow_add, sub_add_cancel]
              _ = g ^ m := by rw [h1, one_mul]
        · exfalso; exact (h_no_g r).1 hrg
        · exfalso; exact (h_no_g r).2 hrgi
      have hle2 : A_M.card ≤ 2 := (Finset.card_le_card hAM_sub2).trans Finset.card_le_two
      omega

/-- Strong induction on `k = |A|`: Steps A–C reduce a minimal counterexample to a full coset
`A_K = a₀ * [K, K]` of size `k = |[K, K]|`, contradicting `full_coset_impossible`. -/
private lemma card_distinctProdSet_pred_ge_ind :
    ∀ k : ℕ, ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G),
      A.card = k → 1 ≤ k → ¬ IsD3Triple A → k ≤ (distinctProdSet (k - 1) A).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G _ _ A hAcard hpos hnot
    classical
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
    · simp [distinctProdSet_zero]
    · rw [show 2 - 1 = 1 by rfl, distinctProdSet_one, hAcard]
    · by_contra hlt
      have h2 := card_distinctProdSet_two_ge (A := A) hAcard
      have heq2 : (distinctProdSet 2 A).card = 2 := by
        rw [show (3 : ℕ) - 1 = 2 by rfl] at hlt; omega
      exact hnot (isD3Triple_of_card_distinctProdSet_two_eq_two hAcard heq2)
    · by_contra hlt
      have hX_lt : (distinctProdSet (k - 1) A).card < k := by omega
      have hIH : ∀ {H : Type u} [Group H] [DecidableEq H] (B : Finset H),
          1 ≤ B.card → B.card < k → ¬ IsD3Triple B → B.card ≤ (distinctProdSet (B.card - 1) B).card :=
        fun B hB1 hBlt hBnot => ih B.card hBlt B rfl hB1 hBnot
      obtain ⟨hX_card, hR_eq, _, hnorm_G⟩ := stepA_conj_invar hk4 A hAcard hnot hIH hX_lt
      let K : Subgroup G := Subgroup.closure (A : Set G)
      let A_K : Finset ↥K := A.subtype (fun x => x ∈ (K : Set G))
      have hAK_im : A_K.image K.subtype = A := by
        ext x; simp only [A_K, Finset.mem_image, Finset.mem_subtype]
        exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hx => ⟨⟨x, Subgroup.subset_closure hx⟩, hx, rfl⟩⟩
      have hAK_card : A_K.card = k := by
        rw [← hAcard, ← hAK_im]
        exact (Finset.card_image_of_injective _ K.subtype_injective).symm
      have hAK_not : ¬ IsD3Triple A_K := fun ⟨a, h, hh1, hh3, hhc, heq⟩ => hnot
        ⟨a.1, h.1, fun h1 => hh1 (Subtype.ext h1),
          by rw [← Subgroup.coe_pow, hh3]; rfl,
          by rw [← InvMemClass.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, hhc]; rfl,
          by
            rw [← hAK_im, heq]
            ext x; simp [Finset.mem_insert]⟩
      have hAK_gen : Subgroup.closure (A_K : Set ↥K) = ⊤ := by
        rw [eq_top_iff]; intro u _
        have hu : u.1 ∈ Subgroup.closure (A : Set G) := u.2
        have hset : (K.subtype '' (A_K : Set ↥K)) = (A : Set G) := by
          rw [← Finset.coe_image, hAK_im]
        rw [← hset, ← MonoidHom.map_closure] at hu
        rcases Subgroup.mem_map.mp hu with ⟨v, hv, hv_eq⟩
        exact (Subtype.ext hv_eq) ▸ hv
      let X_K := distinctProdSet (k - 1) A_K
      have hXK_im : X_K.image K.subtype = distinctProdSet (k - 1) A := by
        rw [← hAK_im]
        exact (distinctProdSet_injOn K.subtype (fun _ _ _ _ h => K.subtype_injective h) (k - 1)).symm
      have hXK_card : X_K.card = k - 1 := by
        rw [← hX_card, ← hXK_im]
        exact (Finset.card_image_of_injective _ K.subtype_injective).symm
      have hR_eq_K : ∀ a ∈ A_K, (distinctProdSet (k - 2) (A_K.erase a)).image (· * a) = X_K := fun a ha => by
        apply Finset.image_injective K.subtype_injective
        have h1 : (A_K.erase a).image K.subtype = A.erase a.1 := by
          ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_subtype, A_K]
          constructor
          · rintro ⟨u, ⟨hne, hu⟩, rfl⟩; exact ⟨fun h => hne (Subtype.ext h), hu⟩
          · rintro ⟨hne, hx⟩; exact ⟨⟨x, Subgroup.subset_closure hx⟩, ⟨fun h => hne (congrArg Subtype.val h), hx⟩, rfl⟩
        have haA : a.1 ∈ A := hAK_im ▸ Finset.mem_image_of_mem K.subtype ha
        have hL_im : ((distinctProdSet (k - 2) (A_K.erase a)).image (· * a)).image K.subtype =
            (distinctProdSet (k - 2) (A.erase a.1)).image (· * a.1) := by
          have hstep : ((distinctProdSet (k - 2) (A_K.erase a)).image (· * a)).image K.subtype =
              ((distinctProdSet (k - 2) (A_K.erase a)).image K.subtype).image (· * a.1) := by
            ext z; simp only [Finset.mem_image]
            constructor
            · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨K.subtype y, ⟨y, hy, rfl⟩, rfl⟩
            · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y * a, ⟨y, hy, rfl⟩, rfl⟩
          rw [hstep, ← distinctProdSet_injOn K.subtype (fun _ _ _ _ h => K.subtype_injective h) (k - 2), h1]
        rw [hL_im, hXK_im]
        exact hR_eq a.1 haA
      obtain ⟨a₀, ha₀A, hAM⟩ := stepB_single_coset hk4 A_K hAK_card hAK_gen hXK_card hR_eq_K hIH
      have hX_conj : ∀ u : ↥K, X_K.image (u * ·) = X_K.image (· * u) := fun u => by
        apply Finset.image_injective K.subtype_injective
        have hL : (X_K.image (u * ·)).image K.subtype = (distinctProdSet (k - 1) A).image (u.1 * ·) := by
          rw [← hXK_im]; ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨K.subtype y, ⟨y, hy, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨u * y, ⟨y, hy, rfl⟩, rfl⟩
        have hR : (X_K.image (· * u)).image K.subtype = (distinctProdSet (k - 1) A).image (· * u.1) := by
          rw [← hXK_im]; ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨K.subtype y, ⟨y, hy, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y * u, ⟨y, hy, rfl⟩, rfl⟩
        rw [hL, hR]
        exact hnorm_G u.1 u.2
      have hcomm_b1 : ∀ a ∈ A_K, ∀ b ∈ A_K, a ≠ b →
          (X_K \ X_K.image (· * (a⁻¹ * b⁻¹ * a * b))).card ≤ 1 := fun a ha b hb hab => by
        let B := (A_K.erase a).erase b
        have hbEa : b ∈ A_K.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have hBc : B.card = k - 2 := by
          rw [Finset.card_erase_of_mem hbEa, Finset.card_erase_of_mem ha, hAK_card]; omega
        have hBnot : ¬ IsD3Triple B := by
          by_cases hk5 : k = 5
          · subst hk5
            have hXK_le4 : (distinctProdSet 4 A_K).card ≤ 4 := by simpa using hXK_card.le
            exact fun hT => no_d3Triple_subset_of_card_five hAK_card hXK_le4
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hT
          · intro ⟨x, h, hh1, hh3, _, heq⟩
            have hd := d3_distinct x hh1 hh3
            have h3 : B.card = 3 := by
              rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
            omega
        have hBge := hIH B (by omega) (by omega) hBnot
        rw [hBc, show k - 2 - 1 = k - 3 by omega] at hBge
        let YB := distinctProdSet (k - 3) B
        have h_ab_in : YB.image (· * (a * b)) ⊆ X_K := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have h1 : y * a ∈ distinctProdSet (k - 2) (A_K.erase b) := by
            rcases mem_distinctProdSet.mp hy with ⟨L, hnd, hLB, hlen, rfl⟩
            have ha_notL : a ∉ L := fun hm =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hLB a hm))).1 rfl
            refine mem_distinctProdSet.mpr ⟨L ++ [a], hnd.append (List.nodup_singleton a) (fun x hx1 hx2 => by
              simp only [List.mem_singleton] at hx2; subst hx2; exact ha_notL hx1),
              fun x hx => by
                rcases List.mem_append.mp hx with hx1 | hx2
                · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hLB x hx1)).1,
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLB x hx1))⟩
                · simp only [List.mem_singleton] at hx2; subst hx2; exact Finset.mem_erase.mpr ⟨hab, ha⟩,
              by simp [hlen]; omega, by simp⟩
          have h2 := mul_right_mem_distinctProdSet_succ h1 hb
          rw [show k - 2 + 1 = k - 1 by omega, mul_assoc] at h2
          exact h2
        have h_ba_in : YB.image (· * (b * a)) ⊆ X_K := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have h1 : y * b ∈ distinctProdSet (k - 2) (A_K.erase a) := by
            have h1' := mul_right_mem_distinctProdSet_succ hy hbEa
            rwa [show k - 3 + 1 = k - 2 by omega] at h1'
          have h2 := mul_right_mem_distinctProdSet_succ h1 ha
          rw [show k - 2 + 1 = k - 1 by omega, mul_assoc] at h2
          exact h2
        have h_shift : YB.image (· * (a * b)) ⊆ X_K ∩ X_K.image (· * (a⁻¹ * b⁻¹ * a * b)) := by
          intro z hz
          refine Finset.mem_inter.mpr ⟨h_ab_in hz, ?_⟩
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          refine Finset.mem_image.mpr ⟨y * (b * a), h_ba_in (Finset.mem_image_of_mem _ hy), ?_⟩
          group
        have hinter : k - 2 ≤ (X_K ∩ X_K.image (· * (a⁻¹ * b⁻¹ * a * b))).card :=
          hBge.trans (calc YB.card = (YB.image (· * (a * b))).card :=
                (Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)).symm
            _ ≤ (X_K ∩ X_K.image (· * (a⁻¹ * b⁻¹ * a * b))).card := Finset.card_le_card h_shift)
        have hsdiff := Finset.card_sdiff_add_card_inter X_K (X_K.image (· * (a⁻¹ * b⁻¹ * a * b)))
        omega
      let M : Subgroup ↥K := commutator ↥K
      have hconj_diff : ∀ u g : ↥K,
          (X_K \ X_K.image (· * (u⁻¹ * g * u))).card = (X_K \ X_K.image (· * g)).card := fun u g => by
        have himg_eq : (X_K ∩ X_K.image (· * (u⁻¹ * g * u))).image (· * u⁻¹) =
            (X_K ∩ X_K.image (· * g)).image (u⁻¹ * ·) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_inter]
          constructor
          · rintro ⟨x, ⟨hxX, y, hyX, hy⟩, rfl⟩
            have hyu : y * u⁻¹ ∈ X_K.image (· * u⁻¹) := Finset.mem_image_of_mem _ hyX
            rw [← hX_conj u⁻¹] at hyu
            rcases Finset.mem_image.mp hyu with ⟨y', hy'X, hy'eq⟩
            have hxu : x * u⁻¹ ∈ X_K.image (· * u⁻¹) := Finset.mem_image_of_mem _ hxX
            rw [← hX_conj u⁻¹] at hxu
            rcases Finset.mem_image.mp hxu with ⟨x', hx'X, hx'eq⟩
            refine ⟨x', ⟨hx'X, ⟨y', hy'X, ?_⟩⟩, hx'eq⟩
            apply mul_left_cancel (a := u⁻¹)
            calc u⁻¹ * (y' * g) = (u⁻¹ * y') * g := (mul_assoc _ _ _).symm
              _ = (y * u⁻¹) * g := by rw [hy'eq]
              _ = y * (u⁻¹ * g * u) * u⁻¹ := by group
              _ = x * u⁻¹ := by rw [hy]
              _ = u⁻¹ * x' := hx'eq.symm
          · rintro ⟨x', ⟨hx'X, y', hy'X, hy'⟩, rfl⟩
            have hx'u : u⁻¹ * x' ∈ X_K.image (u⁻¹ * ·) := Finset.mem_image_of_mem _ hx'X
            rw [hX_conj u⁻¹] at hx'u
            rcases Finset.mem_image.mp hx'u with ⟨x, hxX, hxeq⟩
            have hy'u : u⁻¹ * y' ∈ X_K.image (u⁻¹ * ·) := Finset.mem_image_of_mem _ hy'X
            rw [hX_conj u⁻¹] at hy'u
            rcases Finset.mem_image.mp hy'u with ⟨y, hyX, hyeq⟩
            refine ⟨x, ⟨hxX, ⟨y, hyX, ?_⟩⟩, hxeq⟩
            calc y * (u⁻¹ * g * u) = (y * u⁻¹) * g * u := by group
              _ = (u⁻¹ * y') * g * u := by rw [hyeq]
              _ = u⁻¹ * (y' * g) * u := by group
              _ = (u⁻¹ * x') * u := by rw [hy']
              _ = (x * u⁻¹) * u := by rw [hxeq]
              _ = x := by group
        have hc_inter : (X_K ∩ X_K.image (· * (u⁻¹ * g * u))).card = (X_K ∩ X_K.image (· * g)).card := by
          calc (X_K ∩ X_K.image (· * (u⁻¹ * g * u))).card
              = ((X_K ∩ X_K.image (· * (u⁻¹ * g * u))).image (· * u⁻¹)).card :=
                (Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)).symm
            _ = ((X_K ∩ X_K.image (· * g)).image (u⁻¹ * ·)).card := by rw [himg_eq]
            _ = (X_K ∩ X_K.image (· * g)).card :=
                Finset.card_image_of_injective _ (fun x y hm => mul_left_cancel hm)
        have h1 := Finset.card_sdiff_add_card_inter X_K (X_K.image (· * (u⁻¹ * g * u)))
        have h2 := Finset.card_sdiff_add_card_inter X_K (X_K.image (· * g))
        omega
      let N : Subgroup ↥K :=
        { carrier := {n : ↥K | n ∈ M ∧ X_K.image (· * n) = X_K}
          one_mem' := ⟨M.one_mem, by simp⟩
          mul_mem' := fun {n₁ n₂} hn₁ hn₂ => ⟨M.mul_mem hn₁.1 hn₂.1, by
            change X_K.image (· * (n₁ * n₂)) = X_K
            calc X_K.image (· * (n₁ * n₂)) = (X_K.image (· * n₁)).image (· * n₂) := by
                  ext z; simp only [Finset.mem_image]; constructor
                  · rintro ⟨x, hx, rfl⟩; exact ⟨x * n₁, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩
                  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (mul_assoc _ _ _).symm⟩
              _ = X_K := by rw [hn₁.2, hn₂.2]⟩
          inv_mem' := fun {n} hn => ⟨M.inv_mem hn.1, by
            change X_K.image (· * n⁻¹) = X_K
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
              rw [← hn.2] at hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
              simpa [← hyx] using hy
            · rw [Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)]⟩ }
      have hN_norm : N.Normal := by
        constructor
        intro n hn u
        refine ⟨(Subgroup.commutator_normal ⊤ ⊤).conj_mem n hn.1 u, ?_⟩
        change X_K.image (· * (u * n * u⁻¹)) = X_K
        have hc : (X_K \ X_K.image (· * (u * n * u⁻¹))).card = (X_K \ X_K.image (· * n)).card := by
          have h1 := hconj_diff u⁻¹ n
          simpa using h1
        have h0 : (X_K \ X_K.image (· * n)).card = 0 := by
          rw [hn.2, Finset.sdiff_self, Finset.card_empty]
        rw [h0, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc
        exact (Finset.eq_of_subset_of_card_le hc
          (by rw [Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)])).symm
      by_cases hN_ne : N ≠ ⊥
      · exact @stepC_quotient_impossible _ _ _ _ hk4 A_K hAK_card hXK_card N hN_norm hN_ne (fun n hn => hn.2) hIH
      · have hN_bot : ∀ r ∈ M, (X_K \ X_K.image (· * r)).card = 0 → r = 1 := fun r hrM h0 => by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
          have hr_eq : X_K.image (· * r) = X_K := (Finset.eq_of_subset_of_card_le h0
            (by rw [Finset.card_image_of_injective _ (fun x y hm => mul_right_cancel hm)])).symm
          have hrN : r ∈ N := ⟨hrM, hr_eq⟩
          rw [not_not.mp hN_ne] at hrN
          exact Subgroup.mem_bot.mp hrN
        let S_all : Set ↥K := {g : ↥K | g ∈ M ∧ (X_K \ X_K.image (· * g)).card ≤ 1}
        let L := Subgroup.closure S_all
        have hL_norm : L.Normal := by
          constructor
          intro l hl u
          induction hl using Subgroup.closure_induction with
          | mem x hx =>
            refine Subgroup.subset_closure ⟨(Subgroup.commutator_normal ⊤ ⊤).conj_mem x hx.1 u, ?_⟩
            have h1 := hconj_diff u⁻¹ x
            simp only [inv_inv, mul_assoc] at h1 ⊢
            rw [h1]
            exact hx.2
          | one => simp
          | mul x y _ _ ihx ihy => simpa [mul_assoc] using L.mul_mem ihx ihy
          | inv x _ ihx => simpa [mul_assoc] using L.inv_mem ihx
        have hM_le_L : M ≤ L := by
          let π_L : ↥K →* ↥K ⧸ L := QuotientGroup.mk' L
          have hgen_comm_L : ∀ u ∈ A_K, ∀ v ∈ A_K, π_L (u * v) = π_L (v * u) := fun u hu v hv => by
            by_cases huv : u = v
            · rw [huv]
            · have hcomm_mem : u⁻¹ * v⁻¹ * u * v ∈ M := by
                rw [show u⁻¹ * v⁻¹ * u * v = ⁅u⁻¹, v⁻¹⁆ by rw [commutatorElement_def]; group]
                exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
              have hS : u⁻¹ * v⁻¹ * u * v ∈ S_all := ⟨hcomm_mem, hcomm_b1 u hu v hv huv⟩
              have h1 : π_L (u⁻¹ * v⁻¹ * u * v) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure hS)
              calc π_L (u * v) = π_L (v * u) * π_L (u⁻¹ * v⁻¹ * u * v) := by
                    rw [← map_mul]; congr 1; group
                _ = π_L (v * u) := by rw [h1, mul_one]
          have hK_comm_L : ∀ x y : ↥K, π_L (x * y) = π_L (y * x) := by
            have step1 : ∀ u ∈ A_K, ∀ y : ↥K, π_L (u * y) = π_L (y * u) := fun u hu y => by
              let Cu : Subgroup ↥K :=
                { carrier := {y : ↥K | π_L (u * y) = π_L (y * u)}
                  one_mem' := by simp
                  mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
                    change π_L (u * y₁) = π_L (y₁ * u) at hy₁; change π_L (u * y₂) = π_L (y₂ * u) at hy₂
                    change π_L (u * (y₁ * y₂)) = π_L (y₁ * y₂ * u)
                    rw [map_mul, map_mul] at hy₁ hy₂
                    rw [map_mul, map_mul, map_mul, map_mul]
                    calc π_L u * (π_L y₁ * π_L y₂) = (π_L u * π_L y₁) * π_L y₂ := (mul_assoc _ _ _).symm
                      _ = π_L y₁ * (π_L u * π_L y₂) := by rw [hy₁, mul_assoc]
                      _ = π_L y₁ * π_L y₂ * π_L u := by rw [hy₂, mul_assoc]
                  inv_mem' := fun {y} hy => by
                    change π_L (u * y) = π_L (y * u) at hy
                    change π_L (u * y⁻¹) = π_L (y⁻¹ * u)
                    rw [map_mul, map_mul] at hy
                    rw [map_mul, map_mul, map_inv]
                    calc π_L u * (π_L y)⁻¹ = (π_L y)⁻¹ * (π_L y * π_L u) * (π_L y)⁻¹ := by group
                      _ = (π_L y)⁻¹ * (π_L u * π_L y) * (π_L y)⁻¹ := by rw [hy]
                      _ = (π_L y)⁻¹ * π_L u := by group }
              exact ((Subgroup.closure_le Cu).mpr fun v hv => hgen_comm_L u hu v hv) (hAK_gen ▸ Subgroup.mem_top y)
            intro x y
            let Cy : Subgroup ↥K :=
              { carrier := {x : ↥K | π_L (x * y) = π_L (y * x)}
                one_mem' := by simp
                mul_mem' := fun {x₁ x₂} hx₁ hx₂ => by
                  change π_L (x₁ * y) = π_L (y * x₁) at hx₁; change π_L (x₂ * y) = π_L (y * x₂) at hx₂
                  change π_L (x₁ * x₂ * y) = π_L (y * (x₁ * x₂))
                  rw [map_mul, map_mul] at hx₁ hx₂
                  rw [map_mul, map_mul, map_mul, map_mul]
                  calc π_L x₁ * π_L x₂ * π_L y = π_L x₁ * (π_L x₂ * π_L y) := mul_assoc _ _ _
                    _ = (π_L x₁ * π_L y) * π_L x₂ := by rw [hx₂, mul_assoc]
                    _ = π_L y * (π_L x₁ * π_L x₂) := by rw [hx₁, mul_assoc]
                inv_mem' := fun {x} hx => by
                  change π_L (x * y) = π_L (y * x) at hx
                  change π_L (x⁻¹ * y) = π_L (y * x⁻¹)
                  rw [map_mul, map_mul] at hx
                  rw [map_mul, map_mul, map_inv]
                  calc (π_L x)⁻¹ * π_L y = (π_L x)⁻¹ * (π_L y * π_L x) * (π_L x)⁻¹ := by group
                    _ = (π_L x)⁻¹ * (π_L x * π_L y) * (π_L x)⁻¹ := by rw [hx]
                    _ = π_L y * (π_L x)⁻¹ := by group }
            exact ((Subgroup.closure_le Cy).mpr fun u hu => step1 u hu y) (hAK_gen ▸ Subgroup.mem_top x)
          change ⁅(⊤ : Subgroup ↥K), ⊤⁆ ≤ L
          rw [Subgroup.commutator_le]
          rintro x - y -
          exact (QuotientGroup.eq_one_iff _).mp (by
            change π_L (x * y * x⁻¹ * y⁻¹) = 1
            rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← map_mul π_L x y, hK_comm_L x y, map_mul]; group)
        let S_1 : Set ↥K := {g : ↥K | g ∈ M ∧ g ≠ 1 ∧ (X_K \ X_K.image (· * g)).card = 1}
        have hgen : M ≤ Subgroup.closure S_1 := by
          refine hM_le_L.trans ((Subgroup.closure_le (Subgroup.closure S_1)).mpr fun g hg => ?_)
          by_cases hg1 : g = 1
          · exact hg1 ▸ (Subgroup.closure S_1).one_mem
          · refine Subgroup.subset_closure ⟨hg.1, hg1, ?_⟩
            by_contra hne1
            have h0 : (X_K \ X_K.image (· * g)).card = 0 := by have := hg.2; omega
            exact hg1 (hN_bot g hg.1 h0)
        have hXM : ∀ x ∈ X_K, (a₀ ^ (k - 1))⁻¹ * x ∈ M := fun x hx => by
          let Q := ↥K ⧸ M
          let π_M : ↥K →* Q := QuotientGroup.mk' M
          rcases mem_distinctProdSet.mp hx with ⟨L, hLnd, hLA, hlen, rfl⟩
          have h1 : π_M ((a₀ ^ (k - 1))⁻¹ * L.prod) = 1 := by
            rw [map_mul, map_inv, map_pow, MonoidHom.map_list_prod]
            have hall : ∀ y ∈ L, π_M y = π_M a₀ := fun y hy => by
              have hyM := hAM y (hLA y hy)
              have h1 : π_M (a₀⁻¹ * y) = 1 := by
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact hyM
              rw [map_mul, map_inv] at h1
              exact (eq_inv_of_mul_eq_one_right h1).trans (inv_inv (π_M a₀))
            have hprod : (L.map π_M).prod = (π_M a₀) ^ (k - 1) := by
              rw [← hlen]
              clear hx hLnd hlen hLA
              induction L with
              | nil => simp
              | cons y ys ih =>
                rw [List.map_cons, List.prod_cons, hall y List.mem_cons_self,
                  ih (fun z hz => hall z (List.mem_cons_of_mem y hz)), List.length_cons, pow_succ']
            rw [hprod, inv_mul_cancel]
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
          exact h1
        have hnb := normal_boundary_one_generation M (a₀ ^ (k - 1)) X_K (by omega) hXM
          (fun u _ => hX_conj u) hgen
        rcases hnb with ⟨g, hgM, hg1, hgb1, hS_sub⟩ | ⟨z, hz_not, hz_cover⟩
        · have hM_cyc : M ≤ Subgroup.zpowers g := hgen.trans ((Subgroup.closure_le (Subgroup.zpowers g)).mpr fun r hr => by
            rcases hS_sub r hr.1 hr.2.1 hr.2.2 with hrg | hrg
            · rw [hrg]; exact Subgroup.mem_zpowers g
            · rw [hrg]; exact (Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g))
          exact stepC_cyclic_impossible hk4 A_K hAK_card hAK_gen a₀ ha₀A hAM g hgM hg1 hM_cyc
            X_K hS_sub (fun u => hconj_diff u g) hgb1 hcomm_b1 hN_bot
        · let c := a₀ ^ (k - 1)
          have hfin_M : Finite ↥M := by
            refine Finite.of_injective (fun m : ↥M => (⟨c * m.1, by
              have hc : c⁻¹ * (c * m.1) ∈ M := by simp [c]
              rcases hz_cover (c * m.1) hc with h | h
              · exact Finset.mem_insert_of_mem h
              · exact h ▸ Finset.mem_insert_self z X_K⟩ : ↥(insert z X_K : Finset ↥K))) ?_
            intro m₁ m₂ hm
            exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hm))
          have : Fintype ↥M := Fintype.ofFinite ↥M
          have hAK_sub_M : A_K ⊆ (Finset.univ : Finset ↥M).image (fun m => a₀ * m.1) := fun b hb =>
            Finset.mem_image.mpr ⟨⟨a₀⁻¹ * b, hAM b hb⟩, Finset.mem_univ _, by group⟩
          have hk_le_M : k ≤ Fintype.card ↥M := calc k = A_K.card := hAK_card.symm
            _ ≤ ((Finset.univ : Finset ↥M).image (fun m => a₀ * m.1)).card := Finset.card_le_card hAK_sub_M
            _ ≤ (Finset.univ : Finset ↥M).card := Finset.card_image_le
          by_cases hzM : c⁻¹ * z ∈ M
          · have himg_M : (Finset.univ : Finset ↥M).image (fun m => c * m.1) = insert z X_K := by
              ext w
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨m, rfl⟩
                exact (hz_cover (c * m.1) (by simp [c])).symm
              · rintro (hwz | hwX)
                · rw [hwz]; exact ⟨⟨c⁻¹ * z, hzM⟩, by group⟩
                · exact ⟨⟨c⁻¹ * w, hXM w hwX⟩, by group⟩
            have hm_eq_k : Fintype.card ↥M = k := by
              have hc1 : Fintype.card ↥M = (insert z X_K).card := by
                rw [← himg_M, Finset.card_image_of_injective _ (fun a b hm => Subtype.ext (mul_left_cancel hm)),
                  Finset.card_univ]
              rw [hc1, Finset.card_insert_of_notMem hz_not, hXK_card]
              omega
            have hAK_eq_coset : A_K = (Finset.univ : Finset ↥M).image (fun m => a₀ * m.1) :=
              Finset.eq_of_subset_of_card_le hAK_sub_M (by
                rw [Finset.card_image_of_injective _ (fun a b hm => Subtype.ext (mul_left_cancel hm)),
                  Finset.card_univ, hm_eq_k, hAK_card])
            have hK_gen : ∀ u : ↥K, ∃ r : ℤ, ∃ m ∈ M, u = a₀ ^ r * m := fun u => by
              let Hgen : Subgroup ↥K :=
                { carrier := {u : ↥K | ∃ r : ℤ, ∃ m ∈ M, u = a₀ ^ r * m}
                  one_mem' := ⟨0, 1, M.one_mem, by simp⟩
                  mul_mem' := fun {u₁ u₂} ⟨r₁, m₁, hm₁, hu₁⟩ ⟨r₂, m₂, hm₂, hu₂⟩ => by
                    have hconj1 : a₀ ^ (-r₂) * m₁ * a₀ ^ r₂ ∈ M := by
                      change a₀ ^ (-r₂) * m₁ * a₀ ^ r₂ ∈ ⁅(⊤ : Subgroup ↥K), ⊤⁆
                      rw [zpow_neg]
                      exact (Subgroup.commutator_normal ⊤ ⊤).conj_mem' m₁ hm₁ (a₀ ^ r₂)
                    refine ⟨r₁ + r₂, (a₀ ^ (-r₂) * m₁ * a₀ ^ r₂) * m₂, M.mul_mem hconj1 hm₂, ?_⟩
                    rw [hu₁, hu₂, zpow_add]
                    group
                  inv_mem' := fun {u} ⟨r, m, hm, hu⟩ => by
                    have hconj2 : a₀ ^ r * m⁻¹ * a₀ ^ (-r) ∈ M := by
                      change a₀ ^ r * m⁻¹ * a₀ ^ (-r) ∈ ⁅(⊤ : Subgroup ↥K), ⊤⁆
                      rw [zpow_neg]
                      exact (Subgroup.commutator_normal ⊤ ⊤).conj_mem m⁻¹ (M.inv_mem hm) (a₀ ^ r)
                    refine ⟨-r, a₀ ^ r * m⁻¹ * a₀ ^ (-r), hconj2, ?_⟩
                    rw [hu, mul_inv_rev, ← zpow_neg]
                    group }
              exact ((Subgroup.closure_le Hgen).mpr fun b hb => ⟨1, a₀⁻¹ * b, hAM b hb, by group⟩)
                (hAK_gen ▸ Subgroup.mem_top u)
            have hX_le : (distinctProdSet (Fintype.card ↥M - 1)
                ((Finset.univ : Finset ↥M).image (fun m => a₀ * m.1))).card ≤ Fintype.card ↥M - 1 := by
              rw [← hAK_eq_coset, hm_eq_k, hXK_card]
            exact full_coset_impossible a₀ M rfl hK_gen (by omega)
              (fun B hB1 hBlt hBnot => hIH B hB1 (hm_eq_k ▸ hBlt) hBnot) hX_le
          · have himg_M : (Finset.univ : Finset ↥M).image (fun m => c * m.1) = X_K := by
              ext w
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨m, rfl⟩
                rcases hz_cover (c * m.1) (by simp [c]) with hwX | hwz
                · exact hwX
                · exfalso; apply hzM; rw [← hwz]; simp [c]
              · intro hwX
                exact ⟨⟨c⁻¹ * w, hXM w hwX⟩, by group⟩
            have hm_eq_k1 : Fintype.card ↥M = k - 1 := by
              rw [← hXK_card, ← himg_M,
                Finset.card_image_of_injective _ (fun a b hm => Subtype.ext (mul_left_cancel hm)),
                Finset.card_univ]
            omega

theorem card_distinctProdSet_pred_ge {G : Type u} [Group G] [DecidableEq G]
    (A : Finset G) (hpos : 1 ≤ A.card) (hnot : ¬ IsD3Triple A) :
    A.card ≤ (distinctProdSet (A.card - 1) A).card :=
  card_distinctProdSet_pred_ge_ind A.card A rfl hpos hnot

theorem card_distinctProdSet_pred_ge_sub_one {G : Type u} [Group G] [DecidableEq G]
    (A : Finset G) (hpos : 1 ≤ A.card) :
    A.card - 1 ≤ (distinctProdSet (A.card - 1) A).card := by
  by_cases hnot : IsD3Triple A
  · rcases hnot with ⟨a, h, hh1, hh3, _, heq⟩
    have hd := d3_distinct a hh1 hh3
    have hcard : A.card = 3 := by
      rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
    have h2 := card_distinctProdSet_two_ge (A := A) hcard
    rw [hcard]
    exact h2
  · exact (Nat.sub_le _ _).trans (card_distinctProdSet_pred_ge A hpos hnot)

/-- For any `A : Finset G` and `4 ≤ m ≤ |A|`, `m ≤ |Π_{m-1}(A)|` because every `m`-subset
of `A` avoids `D₃`-triples. -/
theorem card_distinctProdSet_ge_of_four_le {G : Type u} [Group G] [DecidableEq G]
    (A : Finset G) {m : ℕ} (hm4 : 4 ≤ m) (hmA : m ≤ A.card) :
    m ≤ (distinctProdSet (m - 1) A).card := by
  obtain ⟨B, hBA, hBm⟩ := Finset.exists_subset_card_eq hmA
  have hnot : ¬ IsD3Triple B := by
    rintro ⟨a, h, hh1, hh3, _, heq⟩
    have hd := d3_distinct a hh1 hh3
    have hcard : B.card = 3 := by
      rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]), Finset.card_pair hd.2.2]
    omega
  have hB := card_distinctProdSet_pred_ge B (by omega) hnot
  rw [hBm] at hB
  exact hB.trans (Finset.card_le_card (distinctProdSet_mono hBA))

end DistinctProdPredBound

end GaoNonabelian
