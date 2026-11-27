import GaoNonabelian.DistinctProdSet
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-!
# Odd-Order Abelian Subset Product Bounds

This file proves helper lemmas and the odd-order commutative subset-product lower bound
`card_subsetProd_ge_of_odd_comm` (`|S_p(B)| ≥ |B|`).
-/

namespace GaoNonabelian

open scoped Pointwise

section Helpers

lemma distinctProdSet_coset_mem {G : Type*} [Group G] [DecidableEq G]
    (M : Subgroup G) [hM : M.Normal] (a₀ : G) (B : Finset G)
    (hBM : ∀ x ∈ B, a₀⁻¹ * x ∈ M) (r : ℕ) {z : G} (hz : z ∈ distinctProdSet r B) :
    (a₀ ^ r)⁻¹ * z ∈ M := by
  rcases mem_distinctProdSet.mp hz with ⟨L, hnd, hLsub, hlen, rfl⟩
  subst hlen
  induction L with
  | nil => simp [M.one_mem]
  | cons x rest ih =>
    have hrest : ∀ y ∈ rest, y ∈ B := fun y hy => hLsub y (List.mem_cons_of_mem x hy)
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hrest_prod : rest.prod ∈ distinctProdSet rest.length B :=
      mem_distinctProdSet.mpr ⟨rest, hrest_nd, hrest, rfl, rfl⟩
    have ih' := ih hrest_nd hrest hrest_prod
    have hxB : x ∈ B := hLsub x List.mem_cons_self
    have hxM : a₀⁻¹ * x ∈ M := hBM x hxB
    have hconj : (a₀ ^ rest.length)⁻¹ * (a₀⁻¹ * x) * ((a₀ ^ rest.length)⁻¹)⁻¹ ∈ M :=
      hM.conj_mem _ hxM (a₀ ^ rest.length)⁻¹
    have hmul : (a₀ ^ (x :: rest).length)⁻¹ * (x :: rest).prod =
        ((a₀ ^ rest.length)⁻¹ * (a₀⁻¹ * x) * ((a₀ ^ rest.length)⁻¹)⁻¹) *
        ((a₀ ^ rest.length)⁻¹ * rest.prod) := by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      group
    rw [hmul]
    exact M.mul_mem hconj ih'

lemma list_prod_two_subset_three {G : Type*} [Group G] [DecidableEq G]
    (x y z : G) :
    ∀ L : List G, L.Nodup → (∀ w ∈ L, w ∈ ({x, y, z} : Finset G)) → L.length = 2 →
    L = [x, y] ∨ L = [x, z] ∨ L = [y, x] ∨ L = [y, z] ∨ L = [z, x] ∨ L = [z, y] := by
  intro L hnd hsub hlen
  obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hlen
  have huv : u ≠ v := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hu : u = x ∨ u = y ∨ u = z := by simpa using hsub u (by simp)
  have hv : v = x ∨ v = y ∨ v = z := by simpa using hsub v (by simp)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd rfl huv
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact absurd rfl huv

end Helpers

section CyclicSubBounds

/-- A 4-element subset `{a, b, c, d}` of an abelian group `M` having at most one involution
cannot have `|{x * y * z⁻¹ | x, y, z ∈ S distinct}| ≤ 3`. -/
lemma card_alt_three_of_card_four_abelian_unique_inv {M : Type*} [CommGroup M] [DecidableEq M]
    (hinv : ∀ x y : M, x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → y ≠ 1 → x = y)
    {S : Finset M} (hcard : S.card = 4) :
    4 ≤ ((S.product (S.product S)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) |>.image
      (fun t => t.1 * t.2.1 * t.2.2⁻¹)).card := by
  by_contra hlt
  let W := (S.product (S.product S)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) |>.image
      (fun t => t.1 * t.2.1 * t.2.2⁻¹)
  have hle : W.card ≤ 3 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
  have memW : ∀ x y z : M, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
      x * y * z⁻¹ ∈ W := by
    intro x y z hx hy hz hxy hxz hyz
    exact Finset.mem_image.mpr ⟨(x, (y, z)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hxy, hxz, hyz⟩, rfl⟩
  have comm_sq1 : ∀ u v : M, u * v⁻¹ = v * u⁻¹ → (u * v⁻¹) ^ 2 = 1 := fun u v hsq => by
    calc (u * v⁻¹) ^ 2 = (u * v⁻¹) * (u * v⁻¹) := sq _
      _ = (u * v⁻¹) * (v * u⁻¹) := by rw [← hsq]
      _ = u * (v⁻¹ * v) * u⁻¹ := by simp only [mul_assoc]
      _ = 1 := by simp
  have three_no_inv : ∀ x y z : M, x ∈ S → y ∈ S → z ∈ S →
      x ≠ y → x ≠ z → y ≠ z →
      (x * y⁻¹) ^ 2 ≠ 1 → (x * z⁻¹) ^ 2 ≠ 1 → (y * z⁻¹) ^ 2 ≠ 1 →
      W = {x * y * z⁻¹, x * z * y⁻¹, y * z * x⁻¹} := by
    intro x y z hx hy hz hxy hxz hyz h1 h2 h3
    have hsub : ({x * y * z⁻¹, x * z * y⁻¹, y * z * x⁻¹} : Finset M) ⊆ W := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact memW x y z hx hy hz hxy hxz hyz
      · exact memW x z y hx hz hy hxz hxy hyz.symm
      · exact memW y z x hy hz hx hyz hxy.symm hxz.symm
    have ne12 : x * y * z⁻¹ ≠ x * z * y⁻¹ := fun heq => h3 (comm_sq1 y z (mul_left_cancel (a := x) (by
      calc x * (y * z⁻¹) = x * y * z⁻¹ := (mul_assoc _ _ _).symm
        _ = x * z * y⁻¹ := heq
        _ = x * (z * y⁻¹) := mul_assoc _ _ _)))
    have ne13 : x * y * z⁻¹ ≠ y * z * x⁻¹ := fun heq => h2 (comm_sq1 x z (mul_left_cancel (a := y) (by
      calc y * (x * z⁻¹) = x * y * z⁻¹ := by simp only [mul_assoc, mul_left_comm]
        _ = y * z * x⁻¹ := heq
        _ = y * (z * x⁻¹) := mul_assoc _ _ _)))
    have ne23 : x * z * y⁻¹ ≠ y * z * x⁻¹ := fun heq => h1 (comm_sq1 x y (mul_left_cancel (a := z) (by
      calc z * (x * y⁻¹) = x * z * y⁻¹ := by simp only [mul_assoc, mul_left_comm]
        _ = y * z * x⁻¹ := heq
        _ = z * (y * x⁻¹) := by simp only [mul_assoc, mul_left_comm])))
    have hcard3 : ({x * y * z⁻¹, x * z * y⁻¹, y * z * x⁻¹} : Finset M).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ne12, ne13]), Finset.card_pair ne23]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have extract2 : ∀ u v : M, u ∈ S → v ∈ S → u ≠ v →
      ∃ c d : M, c ∈ S ∧ d ∈ S ∧ u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d := by
    intro u v hu hv huv
    have hc1 : (S.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu, hcard]
    have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hc2 : ((S.erase u).erase v).card = 2 := by rw [Finset.card_erase_of_mem hv', hc1]
    obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hc2
    have hc_mem : c ∈ (S.erase u).erase v := hcd_eq ▸ by simp
    have hd_mem : d ∈ (S.erase u).erase v := hcd_eq ▸ by simp
    rw [Finset.mem_erase, Finset.mem_erase] at hc_mem hd_mem
    exact ⟨c, d, hc_mem.2.2, hd_mem.2.2, hc_mem.2.1.symm, hd_mem.2.1.symm,
      hc_mem.1.symm, hd_mem.1.symm, hcd⟩
  by_cases hno : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u * v⁻¹) ^ 2 ≠ 1
  · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨a, ha⟩
    have ha1 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
    rcases Finset.card_pos.mp (by omega : 0 < (S.erase a).card) with ⟨b, hb'⟩
    have hb_pair := Finset.mem_erase.mp hb'
    have hb : b ∈ S := hb_pair.2
    have hab : a ≠ b := hb_pair.1.symm
    obtain ⟨c, d, hc, hd, hac, had, hbc, hbd, hcd⟩ := extract2 a b ha hb hab
    have hW1 := three_no_inv a b c ha hb hc hab hac hbc
      (hno a ha b hb hab) (hno a ha c hc hac) (hno b hb c hc hbc)
    have hW2 := three_no_inv a b d ha hb hd hab had hbd
      (hno a ha b hb hab) (hno a ha d hd had) (hno b hb d hd hbd)
    have case_eq2 : ∀ u v : M, u ∈ S → v ∈ S → u ≠ v → u ≠ c → u ≠ d → v ≠ c → v ≠ d →
        (u * v⁻¹) ^ 2 ≠ 1 → (u * c⁻¹) ^ 2 ≠ 1 → (v * c⁻¹) ^ 2 ≠ 1 →
        (u * d⁻¹) ^ 2 ≠ 1 → (v * d⁻¹) ^ 2 ≠ 1 →
        u * v * c⁻¹ = u * d * v⁻¹ → False := by
      intro u v hu hv huv huc hud hvc hvd h1 h2 _h3 h4 h5 heq
      have hWu := three_no_inv u v d hu hv hd huv hud hvd h1 h4 h5
      have hvc' : v * c⁻¹ = d * v⁻¹ := mul_left_cancel (a := u) (by
        calc u * (v * c⁻¹) = u * v * c⁻¹ := (mul_assoc _ _ _).symm
          _ = u * d * v⁻¹ := heq
          _ = u * (d * v⁻¹) := mul_assoc _ _ _)
      have hv2 : v * v = c * d := by
        calc v * v = v * (v * c⁻¹) * c := by rw [mul_assoc, inv_mul_cancel_right]
          _ = v * (d * v⁻¹) * c := by rw [hvc']
          _ = c * d := by
              rw [mul_comm v (d * v⁻¹), mul_assoc d v⁻¹ v, inv_mul_cancel, mul_one, mul_comm d c]
      have hm : v * c * u⁻¹ ∈ W := memW v c u hv hc hu hvc huv.symm huc.symm
      rw [hWu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with heq2 | heq2 | heq2
      · apply h1
        have h1' : u * u * v = v * v * v := by
          calc u * u * v = (u * v * d⁻¹) * (u * d) := by
                rw [mul_comm u v, mul_assoc (v * u) d⁻¹ (u * d),
                  ← mul_assoc d⁻¹ u d, mul_comm d⁻¹ u, mul_assoc u d⁻¹ d, inv_mul_cancel, mul_one]
                simp only [mul_left_comm, mul_comm]
            _ = (v * c * u⁻¹) * (u * d) := by rw [heq2]
            _ = v * (c * d) := by
                rw [mul_assoc (v * c) u⁻¹ (u * d), ← mul_assoc u⁻¹ u d, inv_mul_cancel, one_mul, mul_assoc]
            _ = v * (v * v) := by rw [← hv2]
            _ = v * v * v := (mul_assoc _ _ _).symm
        have hu2 : u * u = v * v := mul_right_cancel h1'
        calc (u * v⁻¹) ^ 2 = (u * u) * (v⁻¹ * v⁻¹) := by
              rw [sq]; simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (v * v) * (v⁻¹ * v⁻¹) := by rw [hu2]
          _ = 1 := by simp [mul_assoc]
      · apply h2
        have h1' : u * u * d = c * c * d := by
          calc u * u * d = (u * d * v⁻¹) * (u * v) := by
                rw [mul_assoc (u * d) v⁻¹ (u * v), mul_comm u v, ← mul_assoc v⁻¹ v u,
                  inv_mul_cancel, one_mul]
                simp only [mul_left_comm, mul_comm]
            _ = (v * c * u⁻¹) * (u * v) := by rw [heq2]
            _ = (v * v) * c := by
                rw [mul_assoc (v * c) u⁻¹ (u * v), ← mul_assoc u⁻¹ u v, inv_mul_cancel, one_mul]
                simp only [mul_left_comm, mul_comm]
            _ = (c * d) * c := by rw [hv2]
            _ = c * c * d := by simp only [mul_left_comm, mul_comm]
        have hu2 : u * u = c * c := mul_right_cancel h1'
        calc (u * c⁻¹) ^ 2 = (u * u) * (c⁻¹ * c⁻¹) := by
              rw [sq]; simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (c * c) * (c⁻¹ * c⁻¹) := by rw [hu2]
          _ = 1 := by simp [mul_assoc]
      · exact hcd (mul_left_cancel (a := v) (mul_right_cancel (b := u⁻¹) heq2))
    have hmem : a * b * c⁻¹ ∈ W := memW a b c ha hb hc hab hac hbc
    rw [hW2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | heq | heq
    · exact hcd (inv_injective (mul_left_cancel (a := a * b) heq))
    · exact case_eq2 a b ha hb hab hac had hbc hbd
        (hno a ha b hb hab) (hno a ha c hc hac) (hno b hb c hc hbc)
        (hno a ha d hd had) (hno b hb d hd hbd) heq
    · have heq' : b * a * c⁻¹ = b * d * a⁻¹ := by simpa [mul_comm a b] using heq
      exact case_eq2 b a hb ha hab.symm hbc hbd hac had
        (hno b hb a ha hab.symm) (hno b hb c hc hbc) (hno a ha c hc hac)
        (hno b hb d hd hbd) (hno a ha d hd had) heq'
  · push Not at hno
    rcases hno with ⟨a, ha, b, hb, hab, hab_sq⟩
    obtain ⟨c, d, hc, hd, hac, had, hbc, hbd, hcd⟩ := extract2 a b ha hb hab
    let j : M := a * b⁻¹
    have hj_ne : j ≠ 1 := fun h1 => hab (mul_inv_eq_one.mp h1)
    have hj_sq1 : j * j = 1 := by simpa [sq] using hab_sq
    have hj_inv : j⁻¹ = j := inv_eq_of_mul_eq_one_right hj_sq1
    have hb_eq : b = a * j := by
      calc b = b * (a * a⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = a * (b * a⁻¹) := by simp only [mul_left_comm]
        _ = a * j⁻¹ := by simp [j, mul_inv_rev]
        _ = a * j := by rw [hj_inv]
    by_cases hcd_sq : (c * d⁻¹) ^ 2 = 1
    · have hcd_eq : c * d⁻¹ = j := hinv (c * d⁻¹) j hcd_sq hab_sq (fun h1 => hcd (mul_inv_eq_one.mp h1)) hj_ne
      have hd_eq : d = c * j := by
        calc d = d * (c * c⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = c * (d * c⁻¹) := by simp only [mul_left_comm]
          _ = c * (c * d⁻¹)⁻¹ := by simp [mul_inv_rev]
          _ = c * j⁻¹ := by rw [hcd_eq]
          _ = c * j := by rw [hj_inv]
      have hSsub : ({a, b, c, d} : Finset M) ⊆ W := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwa | hwb | hwc | hwd
        · rw [hwa]
          have ha_eq : c * b * d⁻¹ = a := by
            rw [hb_eq, hd_eq, mul_inv_rev, hj_inv]
            calc c * (a * j) * (j * c⁻¹) = (c * c⁻¹) * a * (j * j) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = a := by rw [mul_inv_cancel, one_mul, hj_sq1, mul_one]
          rw [← ha_eq]; exact memW c b d hc hb hd hbc.symm hcd hbd
        · rw [hwb]
          have hb_eq' : c * a * d⁻¹ = b := by
            rw [hb_eq, hd_eq, mul_inv_rev, hj_inv]
            calc c * a * (j * c⁻¹) = (c * c⁻¹) * (a * j) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = a * j := by rw [mul_inv_cancel, one_mul]
          rw [← hb_eq']; exact memW c a d hc ha hd hac.symm hcd had
        · rw [hwc]
          have hc_eq : a * d * b⁻¹ = c := by
            rw [hb_eq, hd_eq, mul_inv_rev, hj_inv]
            calc a * (c * j) * (j * a⁻¹) = (a * a⁻¹) * c * (j * j) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = c := by rw [mul_inv_cancel, one_mul, hj_sq1, mul_one]
          rw [← hc_eq]; exact memW a d b ha hd hb had hab hbd.symm
        · rw [hwd]
          have hd_eq' : a * c * b⁻¹ = d := by
            rw [hb_eq, hd_eq, mul_inv_rev, hj_inv]
            calc a * c * (j * a⁻¹) = (a * a⁻¹) * (c * j) := by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = c * j := by rw [mul_inv_cancel, one_mul]
          rw [← hd_eq']; exact memW a c b ha hc hb hac hab hbc.symm
      have h4 : ({a, b, c, d} : Finset M).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      have hle4 := Finset.card_le_card hSsub
      omega
    · have hba_sq : (b * a⁻¹) ^ 2 = 1 := by
        have hba : b * a⁻¹ = j⁻¹ := by simp [j, mul_inv_rev]
        rw [hba, hj_inv, hab_sq]
      have hac_sq : (a * c⁻¹) ^ 2 ≠ 1 := fun h1 => hbc (by
        have h := hinv (a * c⁻¹) j h1 hab_sq (fun hz => hac (mul_inv_eq_one.mp hz)) hj_ne
        have h' : a * c⁻¹ = a * b⁻¹ := h
        exact (inv_injective (mul_left_cancel h')).symm)
      have had_sq : (a * d⁻¹) ^ 2 ≠ 1 := fun h1 => hbd (by
        have h := hinv (a * d⁻¹) j h1 hab_sq (fun hz => had (mul_inv_eq_one.mp hz)) hj_ne
        have h' : a * d⁻¹ = a * b⁻¹ := h
        exact (inv_injective (mul_left_cancel h')).symm)
      have hbc_sq : (b * c⁻¹) ^ 2 ≠ 1 := fun h1 => hac (by
        have h := hinv (b * c⁻¹) (b * a⁻¹) h1 hba_sq
          (fun hz => hbc (mul_inv_eq_one.mp hz)) (fun hz => hab.symm (mul_inv_eq_one.mp hz))
        exact (inv_injective (mul_left_cancel h)).symm)
      have hbd_sq : (b * d⁻¹) ^ 2 ≠ 1 := fun h1 => had (by
        have h := hinv (b * d⁻¹) (b * a⁻¹) h1 hba_sq
          (fun hz => hbd (mul_inv_eq_one.mp hz)) (fun hz => hab.symm (mul_inv_eq_one.mp hz))
        exact (inv_injective (mul_left_cancel h)).symm)
      have hWa := three_no_inv a c d ha hc hd hac had hcd hac_sq had_sq hcd_sq
      have hWb := three_no_inv b c d hb hc hd hbc hbd hcd hbc_sq hbd_sq hcd_sq
      have prod_three : ∀ x y z : M, x * y * z⁻¹ ≠ x * z * y⁻¹ →
          x * y * z⁻¹ ≠ y * z * x⁻¹ → x * z * y⁻¹ ≠ y * z * x⁻¹ →
          Finset.prod {x * y * z⁻¹, x * z * y⁻¹, y * z * x⁻¹} id = x * y * z := by
        intro x y z n12 n13 n23
        rw [Finset.prod_insert (by simp [n12, n13]), Finset.prod_pair n23]
        calc (x * y * z⁻¹) * ((x * z * y⁻¹) * (y * z * x⁻¹))
            = (x * y * z) * ((x * x⁻¹) * (y * y⁻¹) * (z * z⁻¹)) := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = x * y * z := by simp
      have pa : Finset.prod W id = a * c * d := by
        rw [hWa]
        exact prod_three a c d
          (fun heq => hcd_sq (comm_sq1 c d (mul_left_cancel (a := a) (by
            simpa [mul_assoc] using heq))))
          (fun heq => had_sq (comm_sq1 a d (mul_left_cancel (a := c) (by
            calc c * (a * d⁻¹) = a * c * d⁻¹ := by simp only [mul_assoc, mul_left_comm]
              _ = c * d * a⁻¹ := heq
              _ = c * (d * a⁻¹) := mul_assoc _ _ _))))
          (fun heq => hac_sq (comm_sq1 a c (mul_left_cancel (a := d) (by
            calc d * (a * c⁻¹) = a * d * c⁻¹ := by simp only [mul_assoc, mul_left_comm]
              _ = c * d * a⁻¹ := heq
              _ = d * (c * a⁻¹) := by simp only [mul_assoc, mul_left_comm]))))
      have pb : Finset.prod W id = b * c * d := by
        rw [hWb]
        exact prod_three b c d
          (fun heq => hcd_sq (comm_sq1 c d (mul_left_cancel (a := b) (by
            simpa [mul_assoc] using heq))))
          (fun heq => hbd_sq (comm_sq1 b d (mul_left_cancel (a := c) (by
            calc c * (b * d⁻¹) = b * c * d⁻¹ := by simp only [mul_assoc, mul_left_comm]
              _ = c * d * b⁻¹ := heq
              _ = c * (d * b⁻¹) := mul_assoc _ _ _))))
          (fun heq => hbc_sq (comm_sq1 b c (mul_left_cancel (a := d) (by
            calc d * (b * c⁻¹) = b * d * c⁻¹ := by simp only [mul_assoc, mul_left_comm]
              _ = c * d * b⁻¹ := heq
              _ = d * (c * b⁻¹) := by simp only [mul_assoc, mul_left_comm]))))
      exact hab (mul_right_cancel (mul_right_cancel (pa.symm.trans pb)))

/-- **Odd-Order Cyclic `p`-Subset-Sum Bound**:
For odd `n ≥ 1`, any `B ⊆ ZMod n` and `1 ≤ p ≤ B.card - 1`, the set of `p`-element subset
sums of `B` has cardinality at least `B.card`. Proved via `normal_boundary_one_generation`. -/
lemma card_subsetSum_ge {n : ℕ} (hn_odd : Odd n) :
    ∀ (r : ℕ) (B : Finset (ZMod n)) (p : ℕ), B.card = r → 1 ≤ p → p ≤ r - 1 →
      r ≤ ((B.powersetCard p).image (fun P => ∑ x ∈ P, x)).card := by
  have : NeZero n := ⟨hn_odd.pos.ne'⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    classical
    intro B p hcard hp1 hp_le
    let S_p : Finset (ZMod n) → ℕ → Finset (ZMod n) := fun C q =>
      (C.powersetCard q).image (fun P => ∑ x ∈ P, x)
    change r ≤ (S_p B p).card
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have himg : S_p B 1 = B := by
        ext x
        simp only [S_p, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨P, ⟨hPB, hP1⟩, rfl⟩
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hP1
          simpa using hPB (Finset.mem_singleton_self y)
        · intro hx
          refine ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩, ?_⟩
          simp
      rw [himg, hcard]
    · by_cases hp_top : p = r - 1
      · have hbij : S_p B p = B.image (fun x => (∑ y ∈ B, y) - x) := by
          ext z
          simp only [S_p, Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨P, ⟨hPB, hPc⟩, rfl⟩
            have hrem : (B \ P).card = 1 := by
              rw [Finset.card_sdiff_of_subset hPB, hcard, hPc]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrem
            have hxB : x ∈ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
            have hxP : x ∉ P := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
            have hPu : insert x P = B := by
              apply Finset.eq_of_subset_of_card_le
              · exact Finset.insert_subset hxB hPB
              · rw [Finset.card_insert_of_notMem hxP, hPc, hcard]; omega
            refine ⟨x, hxB, ?_⟩
            rw [← hPu, Finset.sum_insert hxP]
            abel
          · rintro ⟨x, hxB, rfl⟩
            refine ⟨B.erase x, ⟨Finset.erase_subset _ _, ?_⟩, ?_⟩
            · rw [Finset.card_erase_of_mem hxB, hcard, hp_top]
            · have hsum : (∑ y ∈ B.erase x, y) + x = ∑ y ∈ B, y := Finset.sum_erase_add _ _ hxB
              rw [← hsum]
              abel
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by
          have : -a = -b := add_left_cancel (a := ∑ y ∈ B, y) (by simpa [sub_eq_add_neg] using hab)
          exact neg_inj.mp this), hcard]
      · -- Now `4 ≤ r` and `2 ≤ p ≤ r - 2`
        have hr4 : 4 ≤ r := by omega
        have hp2 : 2 ≤ p := by omega
        have hp_lt : p ≤ r - 2 := by omega
        by_contra hlt
        let K := S_p B p
        have hKle : K.card ≤ r - 1 := by
          dsimp [K]
          omega
        have hK_erase : ∀ u ∈ B, S_p (B.erase u) p = K := by
          intro u hu
          have hsub : S_p (B.erase u) p ⊆ K := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPB, hPc⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr
              ⟨hPB.trans (Finset.erase_subset _ _), hPc⟩, rfl⟩
          have hih : r - 1 ≤ (S_p (B.erase u) p).card :=
            ih (r - 1) (by omega) (B.erase u) p
              (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          have hcard_eq : (S_p (B.erase u) p).card = K.card := by
            have hle := Finset.card_le_card hsub
            omega
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        have hK_card : K.card = r - 1 := by
          rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨u, hu⟩
          have hih : r - 1 ≤ (S_p (B.erase u) p).card :=
            ih (r - 1) (by omega) (B.erase u) p
              (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          rw [hK_erase u hu] at hih
          omega
        have hK_pred_erase : ∀ u ∈ B, S_p (B.erase u) (p - 1) = K.image (· - u) := by
          intro u hu
          have hsub : (S_p (B.erase u) (p - 1)).image (u + ·) ⊆ K := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            rcases Finset.mem_image.mp hw with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPB, hPc⟩
            have huP : u ∉ P := fun hm => (Finset.mem_erase.mp (hPB hm)).1 rfl
            refine Finset.mem_image.mpr ⟨insert u P, Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset hu (hPB.trans (Finset.erase_subset _ _)), ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem huP, hPc]; omega
            · rw [Finset.sum_insert huP]
          have hih : r - 1 ≤ (S_p (B.erase u) (p - 1)).card :=
            ih (r - 1) (by omega) (B.erase u) (p - 1)
              (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          have himg_card : ((S_p (B.erase u) (p - 1)).image (u + ·)).card = (S_p (B.erase u) (p - 1)).card :=
            Finset.card_image_of_injective _ (add_right_injective u)
          have heq : (S_p (B.erase u) (p - 1)).image (u + ·) = K :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          ext y
          constructor
          · intro hy
            have hy_img : u + y ∈ (S_p (B.erase u) (p - 1)).image (u + ·) :=
              Finset.mem_image_of_mem (u + ·) hy
            have hy' : u + y ∈ K := heq ▸ hy_img
            exact Finset.mem_image.mpr ⟨u + y, hy', by abel⟩
          · intro hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hk' : k ∈ (S_p (B.erase u) (p - 1)).image (u + ·) := heq.symm ▸ hk
            rcases Finset.mem_image.mp hk' with ⟨w, hw, hwk⟩
            have : k - u = w := by rw [← hwk]; abel
            rwa [this]
        have hdiff_le1 : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
            (K \ K.image (· + (u - v))).card ≤ 1 := by
          intro u hu v hv huv
          let T := (B.erase u).erase v
          have hv' : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
          have hTcard : T.card = r - 2 := by
            rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hcard]; omega
          have hih : r - 2 ≤ (S_p T (p - 1)).card :=
            ih (r - 2) (by omega) T (p - 1) hTcard (by omega) (by omega)
          have hsub1 : S_p T (p - 1) ⊆ K.image (· - u) := by
            intro z hz
            rw [← hK_pred_erase u hu]
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPc⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr
              ⟨hPT.trans (Finset.erase_subset _ _), hPc⟩, rfl⟩
          have hsub2 : S_p T (p - 1) ⊆ K.image (· - v) := by
            intro z hz
            rw [← hK_pred_erase v hv]
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPc⟩
            have hPBv : P ⊆ B.erase v := fun y hy => by
              have hyT := Finset.mem_erase.mp (hPT hy)
              exact Finset.mem_erase.mpr ⟨hyT.1, (Finset.mem_erase.mp hyT.2).2⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPBv, hPc⟩, rfl⟩
          have hinter : r - 2 ≤ ((K.image (· - u)) ∩ (K.image (· - v))).card :=
            hih.trans (Finset.card_le_card (Finset.subset_inter hsub1 hsub2))
          have hshift : ((K.image (· - u)) ∩ (K.image (· - v))).image (· + u) =
              K ∩ K.image (· + (u - v)) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_inter]
            constructor
            · rintro ⟨w, ⟨⟨k₁, hk₁, hkw₁⟩, ⟨k₂, hk₂, hkw₂⟩⟩, rfl⟩
              have hz1 : w + u = k₁ := by rw [← hkw₁]; abel
              refine ⟨hz1 ▸ hk₁, ⟨k₂, hk₂, ?_⟩⟩
              rw [← hkw₂]; abel
            · rintro ⟨hzK, ⟨k₂, hk₂, hkz⟩⟩
              refine ⟨z - u, ⟨⟨z, hzK, rfl⟩, ⟨k₂, hk₂, ?_⟩⟩, by abel⟩
              rw [← hkz]; abel
          have hcard_inter : (K ∩ K.image (· + (u - v))).card ≥ r - 2 := by
            rw [← hshift, Finset.card_image_of_injective _ (add_left_injective u)]
            exact hinter
          have hsdiff := Finset.card_sdiff_add_card_inter K (K.image (· + (u - v)))
          omega
        let toM : ZMod n → Multiplicative (ZMod n) := Multiplicative.ofAdd
        have htoM : Function.Injective toM := Multiplicative.ofAdd.injective
        rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨b₀, hb₀⟩
        let fsub : ZMod n → ZMod n := (· - b₀)
        have hfsub : Function.Injective fsub := fun x y h => by
          simpa [fsub] using congrArg (· + b₀) h
        let fsubK : ZMod n → ZMod n := (· - p • b₀)
        have hfsubK : Function.Injective fsubK := fun x y h => by
          simpa [fsubK] using congrArg (· + p • b₀) h
        let B' : Finset (ZMod n) := B.image fsub
        have hB'0 : (0 : ZMod n) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, sub_self b₀⟩
        have hB'card : B'.card = r := by
          rw [Finset.card_image_of_injective B hfsub, hcard]
        let K' : Finset (ZMod n) := K.image fsubK
        have hK'card : K'.card = r - 1 := by
          rw [Finset.card_image_of_injective K hfsubK, hK_card]
        have hK'_sp : K' = S_p B' p := by
          ext z
          simp only [K', K, S_p, B', Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨w, ⟨P, ⟨hPB, hPc⟩, rfl⟩, rfl⟩
            refine ⟨P.image fsub, ⟨Finset.image_subset_image hPB, ?_⟩, ?_⟩
            · rw [Finset.card_image_of_injective P hfsub, hPc]
            · rw [Finset.sum_image (fun x _ y _ hxy => hfsub hxy)]
              dsimp [fsubK]
              simp [fsub, Finset.sum_sub_distrib, hPc]
          · rintro ⟨P', ⟨hP'B, hP'c⟩, rfl⟩
            have hP_pre : ∃ P ⊆ B, P.card = p ∧ P.image fsub = P' := by
              refine ⟨P'.image (· + b₀), fun x hx => ?_, ?_, ?_⟩
              · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                rcases Finset.mem_image.mp (hP'B hy) with ⟨b, hb, rfl⟩
                simpa [fsub] using hb
              · rw [Finset.card_image_of_injective _ (add_left_injective b₀), hP'c]
              · ext y
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨x, ⟨w, hwP', rfl⟩, rfl⟩
                  simpa [fsub] using hwP'
                · intro hyP'
                  exact ⟨y + b₀, ⟨y, hyP', rfl⟩, by dsimp [fsub]; abel⟩
            rcases hP_pre with ⟨P, hPB, hPc, rfl⟩
            refine ⟨∑ x ∈ P, x, ⟨P, ⟨hPB, hPc⟩, rfl⟩, ?_⟩
            rw [Finset.sum_image (fun x _ y _ hxy => hfsub hxy)]
            dsimp [fsubK]
            simp [fsub, Finset.sum_sub_distrib, hPc]
        have hdiff'_le1 : ∀ g ∈ B', g ≠ 0 → (K' \ K'.image (· + g)).card ≤ 1 := by
          intro g hg hg0
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have hub₀ : u ≠ b₀ := fun heq => hg0 (sub_eq_zero.mpr heq)
          have hsub_le := hdiff_le1 u hu b₀ hb₀ hub₀
          have himg_eq : (K' \ K'.image (· + fsub u)) =
              (K \ K.image (· + (u - b₀))).image fsubK := by
            ext z
            simp only [K', fsub, fsubK, Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
              refine ⟨k, ⟨hk, ?_⟩, rfl⟩
              rintro ⟨k', hk', hk'eq⟩
              apply hnot
              refine ⟨k' - p • b₀, ⟨k', hk', rfl⟩, ?_⟩
              rw [← hk'eq]; abel
            · rintro ⟨k, ⟨hk, hnot⟩, rfl⟩
              refine ⟨⟨k, hk, rfl⟩, ?_⟩
              rintro ⟨_, ⟨k', hk', rfl⟩, hk'eq⟩
              apply hnot
              refine ⟨k', hk', ?_⟩
              calc k' + (u - b₀) = (k' - p • b₀ + (u - b₀)) + p • b₀ := by abel
                _ = (k - p • b₀) + p • b₀ := by rw [hk'eq]
                _ = k := by abel
          dsimp only [fsub]
          rw [himg_eq, Finset.card_image_of_injective _ hfsubK]
          exact hsub_le
        let H_stab : AddSubgroup (ZMod n) :=
          { carrier := {d : ZMod n | K'.image (· + d) = K'}
            zero_mem' := by change K'.image (· + 0) = K'; simp
            add_mem' := fun {a b} ha hb => by
              change K'.image (· + (a + b)) = K'
              have hcomp : K'.image (· + (a + b)) = (K'.image (· + a)).image (· + b) := by
                ext z
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨x, hx, rfl⟩
                  exact ⟨x + a, ⟨x, hx, rfl⟩, by abel⟩
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                  exact ⟨x, hx, by abel⟩
              rw [hcomp, ha, hb]
            neg_mem' := fun {a} ha => by
              change K'.image (· + -a) = K'
              have h1 : (K'.image (· + a)).image (· + -a) = K' := by
                ext z
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                  simpa using hx
                · intro hz
                  exact ⟨z + a, ⟨z, hz, rfl⟩, by abel⟩
              calc K'.image (· + -a) = (K'.image (· + a)).image (· + -a) := by rw [ha]
                _ = K' := h1 }
        have hH_le_K' : Nat.card ↥H_stab ≤ K'.card := by
          rcases Finset.card_pos.mp (by omega : 0 < K'.card) with ⟨k₀, hk₀⟩
          have hinj : Function.Injective (fun h : H_stab => k₀ + (h : ZMod n)) :=
            fun h₁ h₂ heq => Subtype.ext (add_left_cancel heq)
          have hsub : (Finset.univ : Finset H_stab).image (fun h : H_stab => k₀ + (h : ZMod n)) ⊆ K' := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨h, _, rfl⟩
            have hh : K'.image (· + (h : ZMod n)) = K' := h.2
            rw [← hh]
            exact Finset.mem_image_of_mem _ hk₀
          have hcard_le := (Finset.card_image_of_injective Finset.univ hinj).symm.trans_le
            (Finset.card_le_card hsub)
          simpa [Nat.card_eq_fintype_card] using hcard_le
        have hB'_not_H : ∃ g₀ ∈ B', g₀ ∉ H_stab := by
          by_contra hno
          push Not at hno
          have hsub : B' ⊆ (Finset.univ : Finset H_stab).image (fun h : H_stab => (h : ZMod n)) := by
            intro x hx
            exact Finset.mem_image.mpr ⟨⟨x, hno x hx⟩, Finset.mem_univ _, rfl⟩
          have hle := Finset.card_le_card hsub |>.trans Finset.card_image_le
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
          omega
        rcases hB'_not_H with ⟨g₀, hg₀B', hg₀H⟩
        have hg₀0 : g₀ ≠ 0 := fun h0 => hg₀H (h0 ▸ H_stab.zero_mem)
        have hg₀_diff1 : (K' \ K'.image (· + g₀)).card = 1 := by
          have hle1 := hdiff'_le1 g₀ hg₀B' hg₀0
          have hpos : 0 < (K' \ K'.image (· + g₀)).card := by
            by_contra h0
            have h0' : (K' \ K'.image (· + g₀)).card = 0 := by omega
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0'
            have heq := Finset.eq_of_subset_of_card_le h0'
              (Finset.card_image_of_injective K' (add_left_injective g₀)).le
            exact hg₀H heq.symm
          omega
        have hH_triv : ∀ h ∈ H_stab, h = (0 : ZMod n) := by
          intro h hh
          have hcoset : (K' \ K'.image (· + g₀)).image (· + h) = K' \ K'.image (· + g₀) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_sdiff]
            constructor
            · rintro ⟨w, ⟨hwK, hwnot⟩, rfl⟩
              have hhK : K'.image (· + h) = K' := hh
              refine ⟨hhK ▸ Finset.mem_image_of_mem _ hwK, ?_⟩
              rintro ⟨k, hkK, hkeq⟩
              apply hwnot
              have hk' : k + -h ∈ K' := by
                have hhneg : K'.image (· + -h) = K' := H_stab.neg_mem hh
                exact hhneg ▸ Finset.mem_image_of_mem _ hkK
              refine ⟨k + -h, hk', ?_⟩
              have : k + -h + g₀ = (k + g₀) + -h := by abel
              rw [this, hkeq]; abel
            · intro ⟨hzK, hznot⟩
              have hhneg : K'.image (· + -h) = K' := H_stab.neg_mem hh
              refine ⟨z + -h, ⟨hhneg ▸ Finset.mem_image_of_mem _ hzK, ?_⟩, by abel⟩
              rintro ⟨k, hkK, hkeq⟩
              apply hznot
              have hhK : K'.image (· + h) = K' := hh
              refine ⟨k + h, hhK ▸ Finset.mem_image_of_mem _ hkK, ?_⟩
              have : (z + -h) + h = z := by abel
              rw [← this, ← hkeq]; abel
          obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hg₀_diff1
          have hz0_in : z₀ + h ∈ ({z₀} : Finset (ZMod n)) := by
            rw [← hz₀, ← hcoset]
            exact Finset.mem_image_of_mem _ (hz₀ ▸ Finset.mem_singleton_self z₀)
          rw [Finset.mem_singleton] at hz0_in
          exact add_left_cancel (a := z₀) (by simpa using hz0_in)
        have hall_diff1 : ∀ g ∈ B', g ≠ 0 → (K' \ K'.image (· + g)).card = 1 := by
          intro g hg hg0
          have hle1 := hdiff'_le1 g hg hg0
          have hpos : 0 < (K' \ K'.image (· + g)).card := by
            by_contra h0
            have h0' : (K' \ K'.image (· + g)).card = 0 := by omega
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0'
            have heq := Finset.eq_of_subset_of_card_le h0'
              (Finset.card_image_of_injective K' (add_left_injective g)).le
            exact hg0 (hH_triv g heq.symm)
          omega
        let B'_mul : Finset (Multiplicative (ZMod n)) := (B'.erase 0).image toM
        let K'_mul : Finset (Multiplicative (ZMod n)) := K'.image toM
        let M_mul : Subgroup (Multiplicative (ZMod n)) := Subgroup.closure (B'_mul : Set _)
        have hK'_in_M : ∀ x ∈ K'_mul, (1 : Multiplicative (ZMod n))⁻¹ * x ∈ M_mul := by
          intro x hx
          rw [inv_one, one_mul]
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [hK'_sp] at hk
          rcases Finset.mem_image.mp hk with ⟨P, hP, rfl⟩
          rcases Finset.mem_powersetCard.mp hP with ⟨hPB', _⟩
          have hsum_mem : ∀ Q : Finset (ZMod n), Q ⊆ B' → toM (∑ y ∈ Q, y) ∈ M_mul := by
            intro Q hQB'
            induction Q using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty]
              change Multiplicative.ofAdd 0 ∈ M_mul
              rw [ofAdd_zero]
              exact M_mul.one_mem
            | @insert a Q ha ih =>
              have hQB'' : Q ⊆ B' := fun y hy => hQB' (Finset.mem_insert_of_mem hy)
              have haB' : a ∈ B' := hQB' (Finset.mem_insert_self a Q)
              rw [Finset.sum_insert ha]
              change Multiplicative.ofAdd (a + ∑ x ∈ Q, x) ∈ M_mul
              rw [ofAdd_add]
              refine M_mul.mul_mem ?_ (ih hQB'')
              by_cases ha0 : a = 0
              · subst ha0
                rw [ofAdd_zero]
                exact M_mul.one_mem
              · exact Subgroup.subset_closure
                  (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha0, haB'⟩, rfl⟩)
          exact hsum_mem P hPB'
        have hM_gen : M_mul ≤ Subgroup.closure
            {g : Multiplicative (ZMod n) | g ∈ M_mul ∧ g ≠ 1 ∧
              (K'_mul \ K'_mul.image (· * g)).card = 1} := by
          rw [Subgroup.closure_le]
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
          rcases Finset.mem_erase.mp hx with ⟨hx0, hxB'⟩
          refine Subgroup.subset_closure ⟨Subgroup.subset_closure hg,
            fun h1 => hx0 (htoM (by simpa [toM] using h1)), ?_⟩
          have himg : (K'_mul \ K'_mul.image (· * toM x)) =
              (K' \ K'.image (· + x)).image toM := by
            ext z
            simp only [K'_mul, Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
              refine ⟨k, ⟨hk, ?_⟩, rfl⟩
              rintro ⟨k', hk', hk'eq⟩
              apply hnot
              exact ⟨toM k', ⟨k', hk', rfl⟩, by
                dsimp only [toM] at hk'eq ⊢
                rw [← ofAdd_add, hk'eq]⟩
            · rintro ⟨k, ⟨hk, hnot⟩, rfl⟩
              refine ⟨⟨k, hk, rfl⟩, ?_⟩
              rintro ⟨_, ⟨k', hk', rfl⟩, hk'eq⟩
              apply hnot
              refine ⟨k', hk', htoM ?_⟩
              dsimp only [toM] at hk'eq ⊢
              rw [ofAdd_add]
              exact hk'eq
          rw [himg, Finset.card_image_of_injective _ htoM]
          exact hall_diff1 x hxB' hx0
        have hnb := normal_boundary_one_generation M_mul (1 : Multiplicative (ZMod n)) K'_mul
          (by rw [Finset.card_image_of_injective _ htoM, hK'card]; omega)
          hK'_in_M
          (fun u _ => by ext z; simp [mul_comm])
          hM_gen
        rcases hnb with ⟨g, hgM, hg1, _, hg_all⟩ | ⟨z_m, hz_not, hcover⟩
        · have hsub_pair : B'_mul ⊆ {g, g⁻¹} := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
            rcases Finset.mem_erase.mp hx with ⟨hx0, hxB'⟩
            have hb_gen : toM x ∈ M_mul ∧ toM x ≠ 1 ∧ (K'_mul \ K'_mul.image (· * toM x)).card = 1 := by
              refine ⟨Subgroup.subset_closure hb,
                fun h1 => hx0 (htoM (by simpa [toM] using h1)), ?_⟩
              have himg : (K'_mul \ K'_mul.image (· * toM x)) =
                  (K' \ K'.image (· + x)).image toM := by
                ext z
                simp only [K'_mul, Finset.mem_sdiff, Finset.mem_image]
                constructor
                · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
                  refine ⟨k, ⟨hk, ?_⟩, rfl⟩
                  rintro ⟨k', hk', hk'eq⟩
                  exact hnot ⟨toM k', ⟨k', hk', rfl⟩, by
                    dsimp only [toM] at hk'eq ⊢
                    rw [← ofAdd_add, hk'eq]⟩
                · rintro ⟨k, ⟨hk, hnot⟩, rfl⟩
                  refine ⟨⟨k, hk, rfl⟩, ?_⟩
                  rintro ⟨_, ⟨k', hk', rfl⟩, hk'eq⟩
                  apply hnot
                  refine ⟨k', hk', htoM ?_⟩
                  dsimp only [toM] at hk'eq ⊢
                  rw [ofAdd_add]
                  exact hk'eq
              rw [himg, Finset.card_image_of_injective _ htoM]
              exact hall_diff1 x hxB' hx0
            rcases hg_all (toM x) hb_gen.1 hb_gen.2.1 hb_gen.2.2 with h1 | h2
            · simp [h1]
            · simp [h2]
          have hB'le : B'_mul.card ≤ 2 := (Finset.card_le_card hsub_pair).trans (Finset.card_le_two)
          have hB'eq : B'_mul.card = r - 1 := by
            rw [Finset.card_image_of_injective _ htoM, Finset.card_erase_of_mem hB'0, hB'card]
          omega
        · -- Case (b): `M_mul` has cardinality `≤ K'_mul.card + 1 = r`, and `B'.image toM ⊆ M_mul` has size `r`
          have hBM_sub : B'.image toM ⊆ (M_mul : Set (Multiplicative (ZMod n))).toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, haB', rfl⟩
            rw [Set.mem_toFinset]
            by_cases ha0 : a = 0
            · subst ha0; exact M_mul.one_mem
            · exact Subgroup.subset_closure
                (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha0, haB'⟩, rfl⟩)
          have hM_sub : (M_mul : Set (Multiplicative (ZMod n))).toFinset ⊆ insert z_m K'_mul := by
            intro w hw
            rw [Set.mem_toFinset] at hw
            have := hcover w (by simpa using hw)
            simp only [Finset.mem_insert]
            tauto
          have hM_card : (M_mul : Set (Multiplicative (ZMod n))).toFinset.card = r := by
            have h1 : r ≤ (M_mul : Set (Multiplicative (ZMod n))).toFinset.card := by
              calc r = B'.card := hB'card.symm
                _ = (B'.image toM).card := (Finset.card_image_of_injective _ htoM).symm
                _ ≤ _ := Finset.card_le_card hBM_sub
            have h2 : (M_mul : Set (Multiplicative (ZMod n))).toFinset.card ≤ r := by
              calc _ ≤ (insert z_m K'_mul).card := Finset.card_le_card hM_sub
                _ = K'_mul.card + 1 := Finset.card_insert_of_notMem hz_not
                _ = r := by rw [Finset.card_image_of_injective _ htoM, hK'card]; omega
            omega
          have hBM_eq : B'.image toM = (M_mul : Set (Multiplicative (ZMod n))).toFinset :=
            Finset.eq_of_subset_of_card_le hBM_sub (by
              rw [Finset.card_image_of_injective _ htoM, hB'card, hM_card])
          have hK'_in_z : K'_mul = (M_mul : Set (Multiplicative (ZMod n))).toFinset.erase z_m := by
            have hsub' : K'_mul ⊆ (M_mul : Set (Multiplicative (ZMod n))).toFinset.erase z_m := by
              intro x hx
              refine Finset.mem_erase.mpr ⟨fun heq => hz_not (by rw [← heq]; exact hx), ?_⟩
              rw [Set.mem_toFinset]
              simpa using hK'_in_M x hx
            have hz_in : z_m ∈ (M_mul : Set (Multiplicative (ZMod n))).toFinset := by
              by_contra hzM
              have hsub2 : (M_mul : Set (Multiplicative (ZMod n))).toFinset ⊆ K'_mul := by
                intro w hw
                rcases Finset.mem_insert.mp (hM_sub hw) with rfl | hwK
                · exact absurd hw hzM
                · exact hwK
              have := Finset.card_le_card hsub2
              rw [Finset.card_image_of_injective _ htoM, hK'card, hM_card] at this
              omega
            exact Finset.eq_of_subset_of_card_le hsub' (by
              rw [Finset.card_erase_of_mem hz_in, hM_card, Finset.card_image_of_injective _ htoM, hK'card])
          -- In the punctured-coset case `B' = M_mul`, shifting every `p`-subset by `g ∈ M_mul` adds `p • g`,
          -- making `K'` invariant under `g^p` and forcing `|M_mul| = r ∣ p` (`1 ≤ p ≤ r - 2`).
          have hpow_one : ∀ g : Multiplicative (ZMod n), g ∈ M_mul → g ^ p = 1 := by
            intro g hgM
            have hK'_inv : K'_mul.image (· * g ^ p) = K'_mul := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
                rcases Finset.mem_image.mp hk with ⟨k_a, hk_a, rfl⟩
                rw [hK'_sp] at hk_a
                rcases Finset.mem_image.mp hk_a with ⟨P, hP, rfl⟩
                rcases Finset.mem_powersetCard.mp hP with ⟨hPB', hPc⟩
                let g_a : ZMod n := Multiplicative.toAdd g
                have hgaM : ∀ y ∈ P, y + g_a ∈ B' := by
                  intro y hy
                  have hyM_fin : toM y ∈ (M_mul : Set (Multiplicative (ZMod n))).toFinset :=
                    hBM_eq ▸ Finset.mem_image_of_mem _ (hPB' hy)
                  have hyM : toM y ∈ M_mul := Set.mem_toFinset.mp hyM_fin
                  have hsumM : toM (y + g_a) ∈ M_mul := by
                    dsimp only [toM]
                    rw [ofAdd_add]
                    exact M_mul.mul_mem hyM hgM
                  have hsumB : toM (y + g_a) ∈ B'.image toM := by
                    rw [hBM_eq, Set.mem_toFinset]; exact hsumM
                  rcases Finset.mem_image.mp hsumB with ⟨w, hwB', hw⟩
                  rwa [htoM hw] at hwB'
                let P' := P.image (· + g_a)
                have hP'in : ∑ y ∈ P', y ∈ S_p B' p := by
                  refine Finset.mem_image.mpr ⟨P', Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩
                  · intro z hz
                    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
                    exact hgaM y hy
                  · rw [Finset.card_image_of_injective _ (add_left_injective g_a), hPc]
                have hsum_eq : ∑ y ∈ P', y = (∑ y ∈ P, y) + p • g_a := by
                  rw [Finset.sum_image (fun a _ b _ hab => add_left_injective g_a hab)]
                  simp [Finset.sum_add_distrib, hPc]
                refine Finset.mem_image.mpr ⟨∑ y ∈ P', y, hK'_sp ▸ hP'in, ?_⟩
                rw [hsum_eq]
                change Multiplicative.ofAdd (∑ y ∈ P, y + p • Multiplicative.toAdd g) =
                  Multiplicative.ofAdd (∑ x ∈ P, x) * g ^ p
                rw [ofAdd_add, ofAdd_nsmul]
                rfl
              · exact (Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel hab)).symm.le
            have hz_in_M : z_m ∈ M_mul := by
              by_contra hzM
              have hsub2 : (M_mul : Set (Multiplicative (ZMod n))).toFinset ⊆ K'_mul := by
                intro w hw
                rcases Finset.mem_insert.mp (hM_sub hw) with rfl | hwK
                · exact absurd (Set.mem_toFinset.mp hw) hzM
                · exact hwK
              have := Finset.card_le_card hsub2
              rw [Finset.card_image_of_injective _ htoM, hK'card, hM_card] at this
              omega
            have hz_mul_M : z_m * g ^ p ∈ M_mul := M_mul.mul_mem hz_in_M (M_mul.pow_mem hgM p)
            have hnot_in_K' : z_m * g ^ p ∉ K'_mul := by
              intro hin
              rw [← hK'_inv] at hin
              rcases Finset.mem_image.mp hin with ⟨k, hk, hkeq⟩
              exact hz_not (mul_right_cancel hkeq ▸ hk)
            have hm_cases := hcover (z_m * g ^ p) (by simpa using hz_mul_M)
            rcases hm_cases with h_in | h_eq
            · exact absurd h_in hnot_in_K'
            · exact mul_left_cancel (a := z_m) (by simpa using h_eq)
          have : IsCyclic (Multiplicative (ZMod n)) :=
            ⟨⟨Multiplicative.ofAdd 1, fun x => ⟨((Multiplicative.toAdd x).val : ℤ), by
              change (Multiplicative.ofAdd (1 : ZMod n)) ^ ((Multiplicative.toAdd x).val : ℤ) = x
              rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
              rfl⟩⟩⟩
          obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := ↥M_mul)
          have hord : orderOf gen = Nat.card ↥M_mul := orderOf_eq_card_of_forall_mem_zpowers hgen
          have hM_natcard : Nat.card ↥M_mul = r := by
            rw [Nat.card_eq_fintype_card]
            have hcoe : Fintype.card ↥M_mul = (M_mul : Set (Multiplicative (ZMod n))).toFinset.card := by
              rw [Set.toFinset_card]
              rfl
            rw [hcoe, hM_card]
          have hgen_p : gen ^ p = 1 := Subtype.ext (hpow_one gen.1 gen.2)
          have hdvd : orderOf gen ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hgen_p
          have hle : orderOf gen ≤ p := Nat.le_of_dvd (by omega) hdvd
          omega

/-- **General Odd-Order Abelian `p`-Subset-Product Bound**:
For any finite abelian group `G` of odd order, any `B : Finset G`, and `1 ≤ p ≤ B.card - 1`,
the set of `p`-element subset products of `B` has cardinality at least `B.card`. -/
lemma card_subsetProd_ge_of_odd_comm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) :
    ∀ (r : ℕ) (B : Finset G) (p : ℕ), B.card = r → 1 ≤ p → p ≤ r - 1 →
      r ≤ ((B.powersetCard p).image (fun P => P.prod id)).card := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    classical
    intro B p hcard hp1 hp_le
    let S_p : Finset G → ℕ → Finset G := fun C q =>
      (C.powersetCard q).image (fun P => P.prod id)
    change r ≤ (S_p B p).card
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have himg : S_p B 1 = B := by
        ext x
        simp only [S_p, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨P, ⟨hPB, hP1⟩, rfl⟩
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hP1
          simpa using hPB (Finset.mem_singleton_self y)
        · intro hx
          refine ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩, by simp⟩
      rw [himg, hcard]
    · by_cases hp_top : p = r - 1
      · have hbij : S_p B p = B.image (fun x => (B.prod id) * x⁻¹) := by
          ext z
          simp only [S_p, Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨P, ⟨hPB, hPc⟩, rfl⟩
            have hrem : (B \ P).card = 1 := by
              rw [Finset.card_sdiff_of_subset hPB, hcard, hPc]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrem
            have hxB : x ∈ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
            have hxP : x ∉ P := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
            have hPu : insert x P = B := Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hxB hPB)
              (by rw [Finset.card_insert_of_notMem hxP, hPc, hcard]; omega)
            refine ⟨x, hxB, ?_⟩
            rw [← hPu, Finset.prod_insert hxP]
            dsimp only [id_eq]
            rw [mul_comm x, mul_assoc, mul_inv_cancel, mul_one]
            rfl
          · rintro ⟨x, hxB, rfl⟩
            refine ⟨B.erase x, ⟨Finset.erase_subset _ _, ?_⟩, ?_⟩
            · rw [Finset.card_erase_of_mem hxB, hcard, hp_top]
            · have hprod : (B.erase x).prod id * x = B.prod id := by
                simpa [mul_comm] using Finset.mul_prod_erase B id hxB
              rw [← hprod, mul_assoc, mul_inv_cancel, mul_one]
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab =>
          inv_injective (mul_left_cancel hab)), hcard]
      · have hr4 : 4 ≤ r := by omega
        have hp2 : 2 ≤ p := by omega
        have hp_lt : p ≤ r - 2 := by omega
        by_contra hlt
        let K := S_p B p
        have hKle : K.card ≤ r - 1 := by dsimp [K]; omega
        have hK_erase : ∀ u ∈ B, S_p (B.erase u) p = K := by
          intro u hu
          have hsub : S_p (B.erase u) p ⊆ K := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPB, hPc⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr
              ⟨hPB.trans (Finset.erase_subset _ _), hPc⟩, rfl⟩
          have hih := ih (r - 1) (by omega) (B.erase u) p
            (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          change r - 1 ≤ (S_p (B.erase u) p).card at hih
          have hle := Finset.card_le_card hsub
          dsimp only [K] at hle ⊢
          exact Finset.eq_of_subset_of_card_le hsub (by dsimp only [K] at hKle; omega)
        have hK_card : K.card = r - 1 := by
          rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨u, hu⟩
          have hih := ih (r - 1) (by omega) (B.erase u) p
            (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          change r - 1 ≤ (S_p (B.erase u) p).card at hih
          rw [hK_erase u hu] at hih
          have hKle' : K.card ≤ r - 1 := hKle
          omega
        have hK_pred_erase : ∀ u ∈ B, S_p (B.erase u) (p - 1) = K.image (· * u⁻¹) := by
          intro u hu
          have hsub : (S_p (B.erase u) (p - 1)).image (u * ·) ⊆ K := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            rcases Finset.mem_image.mp hw with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPB, hPc⟩
            have huP : u ∉ P := fun hm => (Finset.mem_erase.mp (hPB hm)).1 rfl
            refine Finset.mem_image.mpr ⟨insert u P, Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset hu (hPB.trans (Finset.erase_subset _ _)), ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem huP, hPc]; omega
            · rw [Finset.prod_insert huP]; rfl
          have hih := ih (r - 1) (by omega) (B.erase u) (p - 1)
            (by rw [Finset.card_erase_of_mem hu, hcard]) (by omega) (by omega)
          change r - 1 ≤ (S_p (B.erase u) (p - 1)).card at hih
          have himg_card : ((S_p (B.erase u) (p - 1)).image (u * ·)).card = (S_p (B.erase u) (p - 1)).card :=
            Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel hab)
          have heq : (S_p (B.erase u) (p - 1)).image (u * ·) = K :=
            Finset.eq_of_subset_of_card_le hsub (by dsimp only [K] at hKle; rw [himg_card]; omega)
          ext y
          constructor
          · intro hy
            have hy_img : u * y ∈ (S_p (B.erase u) (p - 1)).image (u * ·) := Finset.mem_image_of_mem (u * ·) hy
            have hy' : u * y ∈ K := heq ▸ hy_img
            exact Finset.mem_image.mpr ⟨u * y, hy', by rw [mul_comm u y, mul_assoc, mul_inv_cancel, mul_one]⟩
          · intro hy
            rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
            have hk' : k ∈ (S_p (B.erase u) (p - 1)).image (u * ·) := heq.symm ▸ hk
            rcases Finset.mem_image.mp hk' with ⟨w, hw, hwk⟩
            have : k * u⁻¹ = w := by rw [← hwk, mul_comm u w, mul_assoc, mul_inv_cancel, mul_one]
            rwa [this]
        have hdiff_le1 : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
            (K \ K.image (· * (u * v⁻¹))).card ≤ 1 := by
          intro u hu v hv huv
          let T := (B.erase u).erase v
          have hv' : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
          have hTcard : T.card = r - 2 := by
            rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hcard]; omega
          have hih := ih (r - 2) (by omega) T (p - 1) hTcard (by omega) (by omega)
          have hsub1 : S_p T (p - 1) ⊆ K.image (· * u⁻¹) := by
            intro z hz
            rw [← hK_pred_erase u hu]
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPc⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr
              ⟨hPT.trans (Finset.erase_subset _ _), hPc⟩, rfl⟩
          have hsub2 : S_p T (p - 1) ⊆ K.image (· * v⁻¹) := by
            intro z hz
            rw [← hK_pred_erase v hv]
            rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPc⟩
            have hPBv : P ⊆ B.erase v := fun y hy => by
              have hyT := Finset.mem_erase.mp (hPT hy)
              exact Finset.mem_erase.mpr ⟨hyT.1, (Finset.mem_erase.mp hyT.2).2⟩
            exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPBv, hPc⟩, rfl⟩
          have hinter : r - 2 ≤ ((K.image (· * u⁻¹)) ∩ (K.image (· * v⁻¹))).card :=
            hih.trans (Finset.card_le_card (Finset.subset_inter hsub1 hsub2))
          have hshift : ((K.image (· * u⁻¹)) ∩ (K.image (· * v⁻¹))).image (· * u) =
              K ∩ K.image (· * (u * v⁻¹)) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_inter]
            constructor
            · rintro ⟨w, ⟨⟨k₁, hk₁, hkw₁⟩, ⟨k₂, hk₂, hkw₂⟩⟩, rfl⟩
              have hz1 : w * u = k₁ := by rw [← hkw₁, mul_assoc, inv_mul_cancel, mul_one]
              refine ⟨hz1 ▸ hk₁, ⟨k₂, hk₂, ?_⟩⟩
              rw [← hkw₂]
              simp only [mul_left_comm, mul_comm]
            · rintro ⟨hzK, ⟨k₂, hk₂, hkz⟩⟩
              refine ⟨z * u⁻¹, ⟨⟨z, hzK, rfl⟩, ⟨k₂, hk₂, ?_⟩⟩, by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
              calc k₂ * v⁻¹ = k₂ * (u * u⁻¹) * v⁻¹ := by simp
                _ = k₂ * (u * v⁻¹) * u⁻¹ := by simp only [mul_assoc, mul_left_comm, mul_comm]
                _ = z * u⁻¹ := by rw [hkz]
          have hcard_inter : (K ∩ K.image (· * (u * v⁻¹))).card ≥ r - 2 := by
            rw [← hshift, Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel hab)]
            exact hinter
          have hsdiff := Finset.card_sdiff_add_card_inter K (K.image (· * (u * v⁻¹)))
          omega
        rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨b₀, hb₀⟩
        let fmul : G → G := (· * b₀⁻¹)
        have hfmul : Function.Injective fmul := fun x y h => mul_right_cancel h
        let fmulK : G → G := (· * (b₀ ^ p)⁻¹)
        have hfmulK : Function.Injective fmulK := fun x y h => mul_right_cancel h
        let B' : Finset G := B.image fmul
        have hB'1 : (1 : G) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
        have hB'card : B'.card = r := by rw [Finset.card_image_of_injective B hfmul, hcard]
        let K' : Finset G := K.image fmulK
        have hK'card : K'.card = r - 1 := by rw [Finset.card_image_of_injective K hfmulK, hK_card]
        have hK'_sp : K' = S_p B' p := by
          ext z
          simp only [K', K, S_p, B', Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨w, ⟨P, ⟨hPB, hPc⟩, rfl⟩, rfl⟩
            refine ⟨P.image fmul, ⟨Finset.image_subset_image hPB, ?_⟩, ?_⟩
            · rw [Finset.card_image_of_injective P hfmul, hPc]
            · rw [Finset.prod_image (fun x _ y _ hxy => hfmul hxy)]
              simp [fmul, fmulK, id_eq, Finset.prod_mul_distrib, Finset.prod_const, hPc]
          · rintro ⟨P', ⟨hP'B, hP'c⟩, rfl⟩
            have hP_pre : ∃ P ⊆ B, P.card = p ∧ P.image fmul = P' := by
              refine ⟨P'.image (· * b₀), fun x hx => ?_, ?_, ?_⟩
              · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                rcases Finset.mem_image.mp (hP'B hy) with ⟨b, hb, rfl⟩
                simpa [fmul] using hb
              · rw [Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel hab), hP'c]
              · ext y
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨x, ⟨w, hwP', rfl⟩, rfl⟩
                  simpa [fmul] using hwP'
                · intro hyP'
                  exact ⟨y * b₀, ⟨y, hyP', rfl⟩, by dsimp [fmul]; group⟩
            rcases hP_pre with ⟨P, hPB, hPc, rfl⟩
            refine ⟨P.prod id, ⟨P, ⟨hPB, hPc⟩, rfl⟩, ?_⟩
            rw [Finset.prod_image (fun x _ y _ hxy => hfmul hxy)]
            simp [fmul, fmulK, id_eq, Finset.prod_mul_distrib, Finset.prod_const, hPc]
        have hdiff'_le1 : ∀ g ∈ B', g ≠ 1 → (K' \ K'.image (· * g)).card ≤ 1 := by
          intro g hg hg1
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have hub₀ : u ≠ b₀ := fun heq => hg1 (by simp [fmul, heq])
          have hsub_le := hdiff_le1 u hu b₀ hb₀ hub₀
          have himg_eq : (K' \ K'.image (· * fmul u)) =
              (K \ K.image (· * (u * b₀⁻¹))).image fmulK := by
            ext z
            simp only [K', fmul, fmulK, Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
              refine ⟨k, ⟨hk, ?_⟩, rfl⟩
              rintro ⟨k', hk', hk'eq⟩
              apply hnot
              refine ⟨k' * (b₀ ^ p)⁻¹, ⟨k', hk', rfl⟩, ?_⟩
              rw [← hk'eq]; simp only [mul_assoc, mul_left_comm, mul_comm]
            · rintro ⟨k, ⟨hk, hnot⟩, rfl⟩
              refine ⟨⟨k, hk, rfl⟩, ?_⟩
              rintro ⟨_, ⟨k', hk', rfl⟩, hk'eq⟩
              apply hnot
              refine ⟨k', hk', ?_⟩
              calc k' * (u * b₀⁻¹) = k' * ((b₀ ^ p)⁻¹ * b₀ ^ p) * (u * b₀⁻¹) := by rw [inv_mul_cancel, mul_one]
                _ = (k' * (b₀ ^ p)⁻¹ * (u * b₀⁻¹)) * b₀ ^ p := by simp only [mul_assoc, mul_left_comm, mul_comm]
                _ = (k * (b₀ ^ p)⁻¹) * b₀ ^ p := by rw [hk'eq]
                _ = k := by simp only [mul_assoc, inv_mul_cancel, mul_one]
          dsimp only [fmul]
          rw [himg_eq, Finset.card_image_of_injective _ hfmulK]
          exact hsub_le
        let H_stab : Subgroup G :=
          { carrier := {d : G | K'.image (· * d) = K'}
            one_mem' := by change K'.image (· * 1) = K'; simp
            mul_mem' := fun {a b} ha hb => by
              change K'.image (· * (a * b)) = K'
              have hcomp : K'.image (· * (a * b)) = (K'.image (· * a)).image (· * b) := by
                ext z; simp only [Finset.mem_image]
                exact ⟨fun ⟨x, hx, h⟩ => ⟨x * a, ⟨x, hx, rfl⟩, by rw [← h, mul_assoc]⟩,
                  fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, by rw [← h, mul_assoc]⟩⟩
              rw [hcomp, ha, hb]
            inv_mem' := fun {a} ha => by
              change K'.image (· * a⁻¹) = K'
              have h1 : (K'.image (· * a)).image (· * a⁻¹) = K' := by
                ext z; simp only [Finset.mem_image]
                exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => by
                    have hxz : x = z := by simpa [mul_assoc] using h
                    exact hxz ▸ hx,
                  fun hz => ⟨z * a, ⟨z, hz, rfl⟩, by simp⟩⟩
              calc K'.image (· * a⁻¹) = (K'.image (· * a)).image (· * a⁻¹) := by rw [ha]
                _ = K' := h1 }
        have hH_le_K' : Nat.card ↥H_stab ≤ K'.card := by
          rcases Finset.card_pos.mp (by omega : 0 < K'.card) with ⟨k₀, hk₀⟩
          have hinj : Function.Injective (fun h : H_stab => k₀ * (h : G)) :=
            fun h₁ h₂ heq => Subtype.ext (mul_left_cancel heq)
          have hsub : (Finset.univ : Finset H_stab).image (fun h : H_stab => k₀ * (h : G)) ⊆ K' := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨h, _, rfl⟩
            have hh : K'.image (· * (h : G)) = K' := h.2
            rw [← hh]
            exact Finset.mem_image_of_mem _ hk₀
          have hcard_le := (Finset.card_image_of_injective Finset.univ hinj).symm.trans_le
            (Finset.card_le_card hsub)
          simpa [Nat.card_eq_fintype_card] using hcard_le
        have hB'_not_H : ∃ g₀ ∈ B', g₀ ∉ H_stab := by
          by_contra hno
          push Not at hno
          have hsub : B' ⊆ (Finset.univ : Finset H_stab).image (fun h : H_stab => (h : G)) := fun x hx =>
            Finset.mem_image.mpr ⟨⟨x, hno x hx⟩, Finset.mem_univ _, rfl⟩
          have hle := Finset.card_le_card hsub |>.trans Finset.card_image_le
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
          omega
        rcases hB'_not_H with ⟨g₀, hg₀B', hg₀H⟩
        have hg₀1 : g₀ ≠ 1 := fun h1 => hg₀H (h1 ▸ H_stab.one_mem)
        have hg₀_diff1 : (K' \ K'.image (· * g₀)).card = 1 := by
          have hle1 := hdiff'_le1 g₀ hg₀B' hg₀1
          have hpos : 0 < (K' \ K'.image (· * g₀)).card := by
            by_contra h0
            have h0' : (K' \ K'.image (· * g₀)).card = 0 := by omega
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0'
            have heq := Finset.eq_of_subset_of_card_le h0'
              (Finset.card_image_of_injective K' (fun a b hab => mul_right_cancel hab)).le
            exact hg₀H heq.symm
          omega
        have hH_triv : ∀ h ∈ H_stab, h = (1 : G) := by
          intro h hh
          have hcoset : (K' \ K'.image (· * g₀)).image (· * h) = K' \ K'.image (· * g₀) := by
            ext z; simp only [Finset.mem_image, Finset.mem_sdiff]
            constructor
            · rintro ⟨w, ⟨hwK, hwnot⟩, rfl⟩
              have hhK : K'.image (· * h) = K' := hh
              refine ⟨hhK ▸ Finset.mem_image_of_mem _ hwK, ?_⟩
              rintro ⟨k, hkK, hkeq⟩
              apply hwnot
              have hk' : k * h⁻¹ ∈ K' := (H_stab.inv_mem hh : K'.image (· * h⁻¹) = K') ▸
                Finset.mem_image_of_mem _ hkK
              refine ⟨k * h⁻¹, hk', ?_⟩
              calc k * h⁻¹ * g₀ = k * g₀ * h⁻¹ := by simp only [mul_assoc, mul_comm]
                _ = w * h * h⁻¹ := by rw [hkeq]
                _ = w := by simp
            · intro ⟨hzK, hznot⟩
              have hhneg : K'.image (· * h⁻¹) = K' := H_stab.inv_mem hh
              refine ⟨z * h⁻¹, ⟨hhneg ▸ Finset.mem_image_of_mem _ hzK, ?_⟩, by simp⟩
              rintro ⟨k, hkK, hkeq⟩
              apply hznot
              have hhK : K'.image (· * h) = K' := hh
              refine ⟨k * h, hhK ▸ Finset.mem_image_of_mem _ hkK, ?_⟩
              calc k * h * g₀ = k * g₀ * h := by simp only [mul_left_comm, mul_comm]
                _ = z * h⁻¹ * h := by rw [hkeq]
                _ = z := by simp
          obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hg₀_diff1
          have hz0_in : z₀ * h ∈ ({z₀} : Finset G) := by
            rw [← hz₀, ← hcoset]
            exact Finset.mem_image_of_mem _ (hz₀ ▸ Finset.mem_singleton_self z₀)
          rw [Finset.mem_singleton] at hz0_in
          exact mul_left_cancel (a := z₀) (by simpa using hz0_in)
        have hall_diff1 : ∀ g ∈ B', g ≠ 1 → (K' \ K'.image (· * g)).card = 1 := by
          intro g hg hg1
          have hle1 := hdiff'_le1 g hg hg1
          have hpos : 0 < (K' \ K'.image (· * g)).card := by
            by_contra h0
            have h0' : (K' \ K'.image (· * g)).card = 0 := by omega
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0'
            have heq := Finset.eq_of_subset_of_card_le h0'
              (Finset.card_image_of_injective K' (fun a b hab => mul_right_cancel hab)).le
            exact hg1 (hH_triv g heq.symm)
          omega
        let M_mul : Subgroup G := Subgroup.closure ((B'.erase 1 : Finset G) : Set G)
        have hK'_in_M : ∀ x ∈ K', (1 : G)⁻¹ * x ∈ M_mul := by
          intro x hx
          rw [inv_one, one_mul, hK'_sp] at *
          rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
          rcases Finset.mem_powersetCard.mp hP with ⟨hPB', _⟩
          have hprod_mem : ∀ Q : Finset G, Q ⊆ B' → Q.prod id ∈ M_mul := by
            intro Q hQB'
            induction Q using Finset.induction_on with
            | empty => simp [M_mul.one_mem]
            | @insert a Q ha ih =>
              rw [Finset.prod_insert ha]
              refine M_mul.mul_mem ?_ (ih (fun y hy => hQB' (Finset.mem_insert_of_mem hy)))
              by_cases ha1 : a = 1
              · subst ha1; exact M_mul.one_mem
              · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨ha1, hQB' (Finset.mem_insert_self a Q)⟩)
          exact hprod_mem P hPB'
        have hM_gen : M_mul ≤ Subgroup.closure
            {g : G | g ∈ M_mul ∧ g ≠ 1 ∧ (K' \ K'.image (· * g)).card = 1} := by
          rw [Subgroup.closure_le]
          intro g hg
          rcases Finset.mem_erase.mp hg with ⟨hg1, hgB'⟩
          exact Subgroup.subset_closure ⟨Subgroup.subset_closure hg, hg1, hall_diff1 g hgB' hg1⟩
        have hnb := normal_boundary_one_generation M_mul (1 : G) K'
          (by rw [hK'card]; omega) hK'_in_M
          (fun u _ => by ext z; simp [mul_comm]) hM_gen
        rcases hnb with ⟨g, hgM, hg1, _, hg_all⟩ | ⟨z_m, hz_not, hcover⟩
        · have hsub_pair : B'.erase 1 ⊆ {g, g⁻¹} := by
            intro b hb
            rcases Finset.mem_erase.mp hb with ⟨hb1, hbB'⟩
            rcases hg_all b (Subgroup.subset_closure hb) hb1 (hall_diff1 b hbB' hb1) with rfl | rfl <;> simp
          have hB'le : (B'.erase 1).card ≤ 2 := (Finset.card_le_card hsub_pair).trans Finset.card_le_two
          have hB'eq : (B'.erase 1).card = r - 1 := by rw [Finset.card_erase_of_mem hB'1, hB'card]
          omega
        · have hBM_sub : B' ⊆ (M_mul : Set G).toFinset := by
            intro x hx
            rw [Set.mem_toFinset]
            by_cases hx1 : x = 1
            · subst hx1; exact M_mul.one_mem
            · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hx1, hx⟩)
          have hM_sub : (M_mul : Set G).toFinset ⊆ insert z_m K' := by
            intro w hw
            have := hcover w (by simpa using (Set.mem_toFinset.mp hw))
            simp only [Finset.mem_insert]; tauto
          have hM_card : (M_mul : Set G).toFinset.card = r := by
            have h1 : r ≤ (M_mul : Set G).toFinset.card := hB'card ▸ Finset.card_le_card hBM_sub
            have h2 : (M_mul : Set G).toFinset.card ≤ r := by
              calc _ ≤ (insert z_m K').card := Finset.card_le_card hM_sub
                _ = K'.card + 1 := Finset.card_insert_of_notMem hz_not
                _ = r := by rw [hK'card]; omega
            omega
          have hBM_eq : B' = (M_mul : Set G).toFinset :=
            Finset.eq_of_subset_of_card_le hBM_sub (by rw [hB'card, hM_card])
          have hz_in_M : z_m ∈ M_mul := by
            by_contra hzM
            have hsub2 : (M_mul : Set G).toFinset ⊆ K' := fun w hw => by
              rcases Finset.mem_insert.mp (hM_sub hw) with rfl | hwK
              · exact absurd (Set.mem_toFinset.mp hw) hzM
              · exact hwK
            have := Finset.card_le_card hsub2
            omega
          have hK'_inv : K'.image (·⁻¹) = K' := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
              rw [hK'_sp] at hy ⊢
              rcases Finset.mem_image.mp hy with ⟨P, hP, rfl⟩
              rcases Finset.mem_powersetCard.mp hP with ⟨hPB', hPc⟩
              refine Finset.mem_image.mpr ⟨P.image (·⁻¹), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
              · intro x hx
                rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
                have haM : a ∈ M_mul := Set.mem_toFinset.mp (hBM_eq ▸ hPB' ha)
                exact hBM_eq ▸ Set.mem_toFinset.mpr (M_mul.inv_mem haM)
              · rw [Finset.card_image_of_injective _ inv_injective, hPc]
              · calc (P.image (·⁻¹)).prod id
                    = ∏ a ∈ P, a⁻¹ := by
                      rw [Finset.prod_image (fun a _ b _ h => inv_injective h)]; rfl
                  _ = (∏ a ∈ P, id a)⁻¹ := (Finset.prod_inv_distrib (s := P) (f := id))
            · exact (Finset.card_image_of_injective _ inv_injective).symm.le
          have hz_inv : z_m⁻¹ = z_m := by
            have hzinv_not : z_m⁻¹ ∉ K' := fun hin => by
              have hin2 : z_m ∈ K'.image (·⁻¹) := Finset.mem_image.mpr ⟨z_m⁻¹, hin, inv_inv z_m⟩
              rw [hK'_inv] at hin2
              exact hz_not hin2
            have hzinv_M : (1 : G)⁻¹ * z_m⁻¹ ∈ M_mul := by simpa using M_mul.inv_mem hz_in_M
            rcases hcover z_m⁻¹ hzinv_M with h1 | h2
            · exact absurd h1 hzinv_not
            · exact h2
          have hz1 : z_m = 1 := by
            have hsq : z_m ^ 2 = 1 := by rw [sq]; nth_rw 2 [← hz_inv]; exact mul_inv_cancel z_m
            have hord2 : orderOf z_m ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
            have hordG : orderOf z_m ∣ Fintype.card G := orderOf_dvd_card
            have hodd_ord : Odd (orderOf z_m) := hodd.of_dvd_nat hordG
            have hle2 := Nat.le_of_dvd (by norm_num) hord2
            have hord1 : orderOf z_m = 1 := by
              interval_cases h : orderOf z_m
              · omega
              · rfl
              · exact absurd hodd_ord (by decide)
            exact orderOf_eq_one_iff.mp hord1
          have h1_not : (1 : G) ∉ K' := hz1 ▸ hz_not
          -- Yet `1 ∈ S_p B' p` since `B' = M_mul` has odd order `r` and `2 ≤ p ≤ r - 2`
          have hodd_r : Odd r := by
            have hdvd : r ∣ Fintype.card G := by
              have hsub_dvd := Subgroup.card_subgroup_dvd_card M_mul
              rw [Nat.card_eq_fintype_card, show Fintype.card ↥M_mul = (M_mul : Set G).toFinset.card from
                by rw [Set.toFinset_card]; rfl, hM_card, Nat.card_eq_fintype_card] at hsub_dvd
              exact hsub_dvd
            exact hodd.of_dvd_nat hdvd
          have hinv_pairs : ∀ k : ℕ, 2 * k ≤ r - 1 →
              ∃ Q ⊆ B'.erase 1, Q.card = 2 * k ∧ (∀ y ∈ Q, y⁻¹ ∈ Q) ∧ Q.prod id = 1 := by
            intro k
            induction k with
            | zero =>
              intro _
              exact ⟨∅, Finset.empty_subset _, by simp, fun _ h => by simp at h, by simp⟩
            | succ k ihk =>
              intro hk
              rcases ihk (by omega) with ⟨Q, hQB, hQc, hQinv, hQprod⟩
              have hdiff_eq : ((B'.erase 1) \ Q).card = r - 1 - 2 * k := by
                rw [Finset.card_sdiff_of_subset hQB, Finset.card_erase_of_mem hB'1, hB'card, hQc]
              have hcard_diff : 2 ≤ ((B'.erase 1) \ Q).card := by
                rw [hdiff_eq]
                have h2k : 2 * k + 2 ≤ r - 1 := by linarith
                exact Nat.le_sub_of_add_le (by linarith)
              rcases Finset.card_pos.mp (by omega : 0 < ((B'.erase 1) \ Q).card) with ⟨x, hx⟩
              rw [Finset.mem_sdiff, Finset.mem_erase] at hx
              rcases hx with ⟨⟨hx1, hxB'⟩, hxQ⟩
              have hx_not_sq1 : x⁻¹ ≠ x := fun h => by
                have hsq : x ^ 2 = 1 := by rw [sq]; nth_rw 2 [← h]; exact mul_inv_cancel x
                have hord1 : orderOf x = 1 := by
                  have hd1 := (orderOf_dvd_iff_pow_eq_one.mpr hsq)
                  have hd2 : Odd (orderOf x) := hodd.of_dvd_nat orderOf_dvd_card
                  have hle2 := Nat.le_of_dvd (by norm_num) hd1
                  interval_cases ho : orderOf x
                  · omega
                  · rfl
                  · exact absurd hd2 (by decide)
                exact hx1 (orderOf_eq_one_iff.mp hord1)
              have hxinv_B' : x⁻¹ ∈ B'.erase 1 := by
                refine Finset.mem_erase.mpr ⟨fun h1 => hx1 (inv_eq_one.mp h1), ?_⟩
                exact hBM_eq ▸ Set.mem_toFinset.mpr (M_mul.inv_mem (Set.mem_toFinset.mp (hBM_eq ▸ hxB')))
              have hxinv_Q : x⁻¹ ∉ Q := fun h => hxQ (by simpa using hQinv x⁻¹ h)
              have hx_not_ins : x ∉ insert x⁻¹ Q := by
                intro hm
                rcases Finset.mem_insert.mp hm with h | h
                · exact hx_not_sq1 h.symm
                · exact hxQ h
              refine ⟨insert x (insert x⁻¹ Q), ?_, ?_, ?_, ?_⟩
              · exact Finset.insert_subset (Finset.mem_erase.mpr ⟨hx1, hxB'⟩)
                  (Finset.insert_subset hxinv_B' hQB)
              · rw [Finset.card_insert_of_notMem hx_not_ins,
                  Finset.card_insert_of_notMem hxinv_Q, hQc]; omega
              · intro y hy
                simp only [Finset.mem_insert] at hy ⊢
                rcases hy with rfl | rfl | hyQ
                · right; left; rfl
                · left; simp
                · right; right; exact hQinv y hyQ
              · rw [Finset.prod_insert hx_not_ins, Finset.prod_insert hxinv_Q]
                change x * (x⁻¹ * Q.prod id) = 1
                rw [hQprod, mul_one, mul_inv_cancel]
          have h1_in : (1 : G) ∈ K' := by
            rw [hK'_sp]
            rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hk2 : 2 * k ≤ r - 1 := by omega
              rcases hinv_pairs k hk2 with ⟨Q, hQB, hQc, _, hQprod⟩
              exact Finset.mem_image.mpr ⟨Q, Finset.mem_powersetCard.mpr
                ⟨hQB.trans (Finset.erase_subset _ _), by rw [hQc, hk]; omega⟩, hQprod⟩
            · have hk2 : 2 * k ≤ r - 1 := by omega
              rcases hinv_pairs k hk2 with ⟨Q, hQB, hQc, _, hQprod⟩
              have h1Q : (1 : G) ∉ Q := fun h => (Finset.mem_erase.mp (hQB h)).1 rfl
              refine Finset.mem_image.mpr ⟨insert 1 Q, Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset hB'1 (hQB.trans (Finset.erase_subset _ _)),
                 by rw [Finset.card_insert_of_notMem h1Q, hQc, hk]⟩, ?_⟩
              rw [Finset.prod_insert h1Q]
              change 1 * Q.prod id = 1
              rw [hQprod, one_mul]
          exact h1_not h1_in

end CyclicSubBounds

end GaoNonabelian
