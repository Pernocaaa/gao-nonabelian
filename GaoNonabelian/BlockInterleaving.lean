import GaoNonabelian.PowerBlockExtraction
import GaoNonabelian.MinimalCounterexample

/-!
# Block Interleaving, Central-Intersection Cases, and `(2, 3)` Reservoirs

Proves power-block interleaving completions (`g₀ ^ k₀ ∈ Z(G)`), central-intersection criteria
at `h ≤ 2` and `h ≤ 3` (including the involution bound `|G| ≤ 2 * d(G) + |I(G)|`), and `(2, 3)`
product-one reservoir completions.
-/

namespace GaoNonabelian

/-! ## Section 1: Generalized Block-Interleaving -/

section GeneralizedBlockInterleaving

private def interleaveWithBlocks {G : Type*} [Mul G] (g₀ : G) :
    List G → List (List G) → List G
  | w :: ws, B :: Bs => (g₀ * w) :: (B ++ interleaveWithBlocks g₀ ws Bs)
  | _, _ => []

private theorem interleaveWithBlocks_length {G : Type*} [Mul G] (g₀ : G) :
    ∀ (L : List G) (Ls : List (List G)),
      L.length = Ls.length →
      (interleaveWithBlocks g₀ L Ls).length = L.length + (Ls.map List.length).sum
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | w :: ws, B :: Bs, h => by
    have htl : ws.length = Bs.length := by simpa using h
    have ih := interleaveWithBlocks_length g₀ ws Bs htl
    simp only [interleaveWithBlocks, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons, ih]
    omega

private theorem interleaveWithBlocks_coe {G : Type*} [Mul G] (g₀ : G) :
    ∀ (L : List G) (Ls : List (List G)),
      L.length = Ls.length →
      ((interleaveWithBlocks g₀ L Ls : List G) : Multiset G) =
        (L : Multiset G).map (g₀ * ·) + (Ls.map (fun B : List G => (B : Multiset G))).sum
  | [], [], _ => by simp [interleaveWithBlocks]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | w :: ws, B :: Bs, h => by
    have htl : ws.length = Bs.length := by simpa using h
    have ih := interleaveWithBlocks_coe g₀ ws Bs htl
    simp only [interleaveWithBlocks, List.map_cons, List.sum_cons, ← Multiset.cons_coe,
      ← Multiset.coe_add, Multiset.map_cons]
    rw [ih]
    simp only [← Multiset.singleton_add]
    ac_rfl

private theorem dvd_length_add_sum_length {G : Type*} {k₀ : ℕ} :
    ∀ (Ls : List (List G)),
      (∀ B ∈ Ls, k₀ ∣ (B.length + 1)) → k₀ ∣ (Ls.length + (Ls.map List.length).sum)
  | [], _ => by simp
  | B :: Bs, hLs => by
    have hB : k₀ ∣ (B.length + 1) := hLs B List.mem_cons_self
    have hBs : k₀ ∣ (Bs.length + (Bs.map List.length).sum) :=
      dvd_length_add_sum_length Bs (fun B' hB' => hLs B' (List.mem_cons_of_mem B hB'))
    have hsum : (B :: Bs).length + ((B :: Bs).map List.length).sum =
        (B.length + 1) + (Bs.length + (Bs.map List.length).sum) := by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    rw [hsum]
    exact Nat.dvd_add hB hBs

private theorem interleaveWithBlocks_prod {G : Type*} [Group G] {g₀ : G} {k₀ : ℕ}
    (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G) :
    ∀ (L : List G) (Ls : List (List G)),
      L.length = Ls.length →
      (∀ B ∈ Ls, B.prod = g₀ ^ B.length ∧ k₀ ∣ (B.length + 1)) →
      (interleaveWithBlocks g₀ L Ls).prod =
        g₀ ^ (L.length + (Ls.map List.length).sum) * (g₀ * L.prod * g₀⁻¹)
  | [], [], _, _ => by simp [interleaveWithBlocks]
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | w :: ws, B :: Bs, hlen, hLs => by
    have htl : ws.length = Bs.length := by simpa using hlen
    have hBs_prop : ∀ B' ∈ Bs, B'.prod = g₀ ^ B'.length ∧ k₀ ∣ (B'.length + 1) :=
      fun B' hB' => hLs B' (List.mem_cons_of_mem B hB')
    have hB_prop := hLs B List.mem_cons_self
    have ih := interleaveWithBlocks_prod hk₀_center ws Bs htl hBs_prop
    rcases hB_prop.2 with ⟨q, hq⟩
    have hc1_mem : g₀ ^ (B.length + 1) ∈ Subgroup.center G := by
      rw [hq, pow_mul]
      exact Subgroup.pow_mem _ hk₀_center q
    have hd_dvd : k₀ ∣ (ws.length + (Bs.map List.length).sum) := by
      rw [htl]
      exact dvd_length_add_sum_length Bs (fun B' hB' => (hBs_prop B' hB').2)
    rcases hd_dvd with ⟨r, hr⟩
    have hc2_mem : g₀ ^ (ws.length + (Bs.map List.length).sum) ∈ Subgroup.center G := by
      rw [hr, pow_mul]
      exact Subgroup.pow_mem _ hk₀_center r
    have hc1_comm : (g₀ * w * g₀⁻¹) * g₀ ^ (B.length + 1) =
        g₀ ^ (B.length + 1) * (g₀ * w * g₀⁻¹) :=
      Subgroup.mem_center_iff.mp hc1_mem (g₀ * w * g₀⁻¹)
    have hc2_comm : (g₀ * w * g₀⁻¹) * g₀ ^ (ws.length + (Bs.map List.length).sum) =
        g₀ ^ (ws.length + (Bs.map List.length).sum) * (g₀ * w * g₀⁻¹) :=
      Subgroup.mem_center_iff.mp hc2_mem (g₀ * w * g₀⁻¹)
    have hstep1 : (g₀ * w) * B.prod = g₀ ^ (B.length + 1) * (g₀ * w * g₀⁻¹) := by
      calc
        (g₀ * w) * B.prod = (g₀ * w) * g₀ ^ B.length := by rw [hB_prop.1]
        _ = (g₀ * w * g₀⁻¹) * (g₀ * g₀ ^ B.length) := by group
        _ = (g₀ * w * g₀⁻¹) * g₀ ^ (B.length + 1) := by rw [← pow_succ']
        _ = g₀ ^ (B.length + 1) * (g₀ * w * g₀⁻¹) := hc1_comm
    have hexp : (w :: ws).length + ((B :: Bs).map List.length).sum =
        (B.length + 1) + (ws.length + (Bs.map List.length).sum) := by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    calc
      (interleaveWithBlocks g₀ (w :: ws) (B :: Bs)).prod
          = ((g₀ * w) * B.prod) * (interleaveWithBlocks g₀ ws Bs).prod := by
              simp [interleaveWithBlocks, List.prod_cons, List.prod_append, mul_assoc]
      _ = (g₀ ^ (B.length + 1) * (g₀ * w * g₀⁻¹)) *
            (g₀ ^ (ws.length + (Bs.map List.length).sum) * (g₀ * ws.prod * g₀⁻¹)) := by
              rw [hstep1, ih]
      _ = g₀ ^ (B.length + 1) *
            (((g₀ * w * g₀⁻¹) * g₀ ^ (ws.length + (Bs.map List.length).sum)) *
              (g₀ * ws.prod * g₀⁻¹)) := by
              simp only [mul_assoc]
      _ = g₀ ^ (B.length + 1) *
            ((g₀ ^ (ws.length + (Bs.map List.length).sum) * (g₀ * w * g₀⁻¹)) *
              (g₀ * ws.prod * g₀⁻¹)) := by
              rw [hc2_comm]
      _ = (g₀ ^ (B.length + 1) * g₀ ^ (ws.length + (Bs.map List.length).sum)) *
            ((g₀ * w * g₀⁻¹) * (g₀ * ws.prod * g₀⁻¹)) := by
              simp only [mul_assoc]
      _ = g₀ ^ ((w :: ws).length + ((B :: Bs).map List.length).sum) *
            (g₀ * (w :: ws).prod * g₀⁻¹) := by
              rw [← pow_add, ← hexp, List.prod_cons]
              group

private theorem exists_powerBlock_list_witnesses {G : Type*} [Monoid G] {g₀ : G} {k₀ : ℕ} :
    ∀ Bs : List (Multiset G),
      (∀ B ∈ Bs, IsPowerBlock g₀ B ∧ k₀ ∣ (B.card + 1)) →
      ∃ Ls : List (List G),
        Ls.length = Bs.length ∧
        (Ls.map (fun L : List G => (L : Multiset G))).sum = Bs.sum ∧
        (∀ L ∈ Ls, L.prod = g₀ ^ L.length ∧ k₀ ∣ (L.length + 1))
  | [], _ => ⟨[], rfl, by simp, fun _ h => by simp at h⟩
  | B :: Bs, hBs => by
    have hB := hBs B List.mem_cons_self
    rcases hB.1 with ⟨LB, hLBcoe, hLBprod⟩
    have hLBlen : LB.length = B.card := by simpa using congrArg Multiset.card hLBcoe
    obtain ⟨Ls, hLs_len, hLs_sum, hLs_prop⟩ :=
      exists_powerBlock_list_witnesses Bs (fun B' hB' => hBs B' (List.mem_cons_of_mem B hB'))
    refine ⟨LB :: Ls, by simp [hLs_len], ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, hLBcoe, hLs_sum]
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hLmem
      · exact ⟨hLBprod, hLBlen.symm ▸ hB.2⟩
      · exact hLs_prop L hLmem

private theorem sum_card_eq_const_mul {G : Type*} (c : ℕ) :
    ∀ Ls : List (Multiset G), (∀ V ∈ Ls, V.card = c) → Ls.sum.card = c * Ls.length
  | [], _ => by simp
  | V :: rest, hLs => by
    rw [List.sum_cons, Multiset.card_add, hLs V List.mem_cons_self,
      sum_card_eq_const_mul c rest (fun V' hV' => hLs V' (List.mem_cons_of_mem V hV')),
      List.length_cons]
    ring

/-- **Generalized Block-Interleaving**:
Given `g₀ ^ k₀ ∈ Z(G)`, a product-one multiset `W'`, and a matching list `Bs` of `|W'|`
`g₀`-power blocks each satisfying `k₀ ∣ (|B| + 1)`, interleaving `Bs` between the shifted
elements `g₀ * w` merges `W'.map (g₀ * ·) + Bs.sum` into a single `g₀`-power block. -/
theorem isPowerBlock_of_block_interleaved {G : Type*} [Group G] {g₀ : G} {k₀ : ℕ}
    (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    {W' : Multiset G} (hW'prod : IsProductOne W')
    {Bs : List (Multiset G)} (hBlen : Bs.length = W'.card)
    (hBs : ∀ B ∈ Bs, IsPowerBlock g₀ B ∧ k₀ ∣ (B.card + 1)) :
    IsPowerBlock g₀ (W'.map (g₀ * ·) + Bs.sum) := by
  rcases hW'prod with ⟨LW, hLWcoe, hLWprod⟩
  have hLWlen : LW.length = W'.card := by simpa using congrArg Multiset.card hLWcoe
  obtain ⟨Ls, hLs_len, hLs_sum, hLs_prop⟩ := exists_powerBlock_list_witnesses Bs hBs
  have hlen : LW.length = Ls.length := by omega
  refine ⟨interleaveWithBlocks g₀ LW Ls, ?_, ?_⟩
  · rw [interleaveWithBlocks_coe g₀ LW Ls hlen, hLWcoe, hLs_sum]
  · rw [interleaveWithBlocks_prod hk₀_center LW Ls hlen hLs_prop, hLWprod, mul_one, mul_inv_cancel,
      mul_one, interleaveWithBlocks_length g₀ LW Ls hlen]

/-- Block-interleaving completion: if `S = Multiset.replicate h_pad g₀ + Qs.sum + Bs.sum + R`
with `g₀ ^ k₀ ∈ Z(G)`, `Qs` has `g₀`-power blocks of size `≤ m` (`0 < m`), `W' ≤ R.map (g₀⁻¹ * ·)`
is product-one, `Bs` has `W'.card` `g₀`-power blocks each satisfying `k₀ ∣ (B.card + 1)`,
`|G| - h_pad ≤ |Qs.sum| + |Bs.sum| + |W'|`, `|W'| + |Bs.sum| ≤ |G|`, and either
`|Qs.sum| + |Bs.sum| + |W'| ≤ |G|` or `m ≤ h_pad + 1`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem hasLenProductOneSubseq_of_block_interleaved {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Qs Bs : List (Multiset G)} {g₀ : G} {h_pad m k₀ : ℕ}
    (hsplit : Multiset.replicate h_pad g₀ + Qs.sum + Bs.sum + R = S)
    (hm_pos : 0 < m)
    (hQs : ∀ V ∈ Qs, IsPowerBlock g₀ V ∧ V.card ≤ m)
    (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G)
    {W' : Multiset G} (hW'le : W' ≤ R.map (g₀⁻¹ * ·)) (hW'prod : IsProductOne W')
    (hBlen : Bs.length = W'.card)
    (hBs : ∀ B ∈ Bs, IsPowerBlock g₀ B ∧ k₀ ∣ (B.card + 1))
    (hlo : Fintype.card G - h_pad ≤ Qs.sum.card + Bs.sum.card + W'.card)
    (hP_le_n : W'.card + Bs.sum.card ≤ Fintype.card G)
    (hm_or : Qs.sum.card + Bs.sum.card + W'.card ≤ Fintype.card G ∨ m ≤ h_pad + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  by_cases hn_le_h : n ≤ h_pad
  · refine ⟨Multiset.replicate n g₀, ?_, Multiset.card_replicate n g₀, ?_⟩
    · rw [← hsplit]
      have hrep : Multiset.replicate n g₀ ≤ Multiset.replicate h_pad g₀ := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = g₀
        · subst hx
          simp only [Multiset.count_replicate, ↓reduceIte]
          exact hn_le_h
        · simp [Multiset.count_replicate, Ne.symm hx]
      exact hrep.trans
        ((Multiset.le_add_right _ _).trans
          ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)))
    · exact ⟨List.replicate n g₀, Multiset.coe_replicate n g₀, by simp [n, pow_card_eq_one]⟩
  · have hh_lt_n : h_pad < n := not_le.mp hn_le_h
    let P_blk : Multiset G := W'.map (g₀ * ·) + Bs.sum
    have hPpow : IsPowerBlock g₀ P_blk :=
      isPowerBlock_of_block_interleaved hk₀_center hW'prod hBlen hBs
    have hPcard : P_blk.card = W'.card + Bs.sum.card := by simp [P_blk]
    have hW'R : W'.map (g₀ * ·) ≤ R := by
      have h1 := Multiset.map_le_map (f := (g₀ * ·)) hW'le
      have h2 : (R.map (g₀⁻¹ * ·)).map (g₀ * ·) = R := by
        rw [Multiset.map_map]
        simp
      rwa [h2] at h1
    have finish_with : ∀ (Q₀ : Multiset G),
        Q₀ ≤ Qs.sum → IsPowerBlock g₀ Q₀ →
        n - h_pad ≤ Q₀.card + P_blk.card → Q₀.card + P_blk.card ≤ n →
        HasLenProductOneSubseq n S := by
      intro Q₀ hQ₀le hQ₀pow hMlo hMhi
      let M : Multiset G := Q₀ + P_blk
      have hMpow : IsPowerBlock g₀ M := isPowerBlock_add hQ₀pow hPpow
      have hMle_n : M.card ≤ n := by simpa [M] using hMhi
      refine ⟨M + Multiset.replicate (n - M.card) g₀, ?_, ?_,
        isProductOne_of_isPowerBlock_pad hMpow hMle_n⟩
      · rw [← hsplit]
        have hrep : Multiset.replicate (n - M.card) g₀ ≤ Multiset.replicate h_pad g₀ := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = g₀
          · subst hx
            simp only [Multiset.count_replicate, ↓reduceIte, M, Multiset.card_add]
            dsimp [n] at hMlo ⊢
            omega
          · simp [Multiset.count_replicate, Ne.symm hx]
        have hrearr : Multiset.replicate h_pad g₀ + Qs.sum + Bs.sum + R =
            (Qs.sum + (R + Bs.sum)) + Multiset.replicate h_pad g₀ := by ac_rfl
        have hMsub : M ≤ Qs.sum + (R + Bs.sum) := by
          dsimp [M, P_blk]
          have hPsub : W'.map (g₀ * ·) + Bs.sum ≤ R + Bs.sum := add_le_add hW'R le_rfl
          exact add_le_add hQ₀le hPsub
        rw [hrearr]
        exact add_le_add hMsub hrep
      · simp [n, hMle_n]
    by_cases hdir : Qs.sum.card + P_blk.card ≤ n
    · refine finish_with Qs.sum le_rfl (isPowerBlock_list_sum fun V hV => (hQs V hV).1) ?_ hdir
      dsimp [n] at hlo ⊢
      omega
    · have hlt : n < Qs.sum.card + P_blk.card := not_le.mp hdir
      have hm_le : m ≤ h_pad + 1 := by
        rcases hm_or with hle | hm_ok
        · exfalso
          apply hdir
          rw [hPcard]
          dsimp [n] at hle ⊢
          omega
        · exact hm_ok
      let L := Qs.sum.card + P_blk.card - n
      have hLU : L ≤ Qs.sum.card := by
        dsimp [L]
        rw [hPcard]
        dsimp [n] at hP_le_n ⊢
        omega
      have hQs_card : ∀ V ∈ Qs, V.card ≤ m := fun V hV => (hQs V hV).2
      obtain ⟨P, hPpref, hPlo, hPhi⟩ :=
        exists_prefix_multiset_card_in_interval Qs m L hm_pos hQs_card hLU
      rcases hPpref with ⟨Q_tail, hPQ⟩
      have hQsplit : P.sum + Q_tail.sum = Qs.sum := by
        rw [← hPQ, List.sum_append]
      have hQcard : P.sum.card + Q_tail.sum.card = Qs.sum.card := by
        have hc := congrArg Multiset.card hQsplit
        simpa using hc
      have hQle : Q_tail.sum ≤ Qs.sum := by
        rw [← hQsplit]
        exact Multiset.le_add_left _ _
      have hQpow : IsPowerBlock g₀ Q_tail.sum := by
        apply isPowerBlock_list_sum
        intro V hV
        refine (hQs V ?_).1
        rw [← hPQ]
        exact List.mem_append_right P hV
      refine finish_with Q_tail.sum hQle hQpow ?_ ?_
      · dsimp [L, n] at hPhi hm_le hh_lt_n ⊢
        omega
      · dsimp [L, n] at hPlo ⊢
        omega

/-- **Critical-Length Uniform-Block Interleaving Threshold**:
At critical length `s(G) + |G| - 1`, if `S = g₀^h + Qs.sum + Bs.sum + R` has `u < |G| - h`,
`Bs` consists of `g₀`-power blocks of uniform size `b ≤ m` with `k₀ ∣ (b + 1)`, and
`|Bs| ≥ |G| - h - u + d(G)` with `(b + 1) * (|G| - h - u + d(G)) ≤ |G|`,
then `S` contains a length-`|G|` product-one submultiset. -/
theorem hasLenProductOneSubseq_of_block_interleaved_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Qs Bs : List (Multiset G)} {g₀ : G} {h m k₀ b : ℕ}
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hsplit : Multiset.replicate h g₀ + Qs.sum + Bs.sum + R = S)
    (hm_pos : 0 < m) (hm_le : m ≤ h + 1) (hb_le : b ≤ m)
    (hQs : ∀ V ∈ Qs, IsPowerBlock g₀ V ∧ V.card ≤ m)
    (hk₀_center : g₀ ^ k₀ ∈ Subgroup.center G) (hdvd : k₀ ∣ (b + 1))
    (hBs : ∀ B ∈ Bs, IsPowerBlock g₀ B ∧ B.card = b)
    (hUlt : Qs.sum.card + Bs.sum.card < Fintype.card G - h)
    (hBs_len : Fintype.card G - h - (Qs.sum.card + Bs.sum.card) + smallDavenport G ≤ Bs.length)
    (hthresh : (b + 1) * (Fintype.card G - h - (Qs.sum.card + Bs.sum.card) + smallDavenport G) ≤
      Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  have hS_add : h + (Qs.sum.card + Bs.sum.card) + R.card = S.card := by
    have hc := congrArg Multiset.card hsplit
    simpa [Multiset.card_add, Multiset.card_replicate, add_assoc] using hc
  have hRcard : ((n - h) - (Qs.sum.card + Bs.sum.card)) + smallDavenport G ≤
      (R.map (g₀⁻¹ * ·)).card := by
    rw [Multiset.card_map]
    rw [hcard, sConst_eq_smallDavenport_add_one] at hS_add
    have hn_pos : 0 < n := Fintype.card_pos
    dsimp [n] at hUlt ⊢
    omega
  obtain ⟨W', hW'le, hW'prod, hW'lo, hW'hi⟩ :=
    extract_productOne_in_window ((n - h) - (Qs.sum.card + Bs.sum.card)) (R.map (g₀⁻¹ * ·)) hRcard
  have hW'_le_Bs : W'.card ≤ Bs.length := by
    dsimp [n] at hW'hi hBs_len ⊢
    omega
  let Bs₁ := Bs.take W'.card
  let Bs₂ := Bs.drop W'.card
  have hsplit' : Multiset.replicate h g₀ + (Qs ++ Bs₂).sum + Bs₁.sum + R = S := by
    have hBs_eq : Bs₁.sum + Bs₂.sum = Bs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [List.sum_append]
    calc
      Multiset.replicate h g₀ + (Qs.sum + Bs₂.sum) + Bs₁.sum + R
          = Multiset.replicate h g₀ + Qs.sum + (Bs₁.sum + Bs₂.sum) + R := by ac_rfl
      _ = Multiset.replicate h g₀ + Qs.sum + Bs.sum + R := by rw [hBs_eq]
      _ = S := hsplit
  have hQs' : ∀ V ∈ Qs ++ Bs₂, IsPowerBlock g₀ V ∧ V.card ≤ m := by
    intro V hV
    rcases List.mem_append.mp hV with hVQ | hVB
    · exact hQs V hVQ
    · have hmem := List.mem_of_mem_drop hVB
      exact ⟨(hBs V hmem).1, (hBs V hmem).2 ▸ hb_le⟩
  have hBs₁_len : Bs₁.length = W'.card := by
    simp [Bs₁, hW'_le_Bs]
  have hBs₁ : ∀ B ∈ Bs₁, IsPowerBlock g₀ B ∧ k₀ ∣ (B.card + 1) := by
    intro B hB
    have hmem := List.mem_of_mem_take hB
    exact ⟨(hBs B hmem).1, (hBs B hmem).2 ▸ hdvd⟩
  have hBs₁_sum_card : Bs₁.sum.card = W'.card * b := by
    rw [sum_card_eq_const_mul b Bs₁ fun B hB => (hBs B (List.mem_of_mem_take hB)).2, hBs₁_len]
    ring
  have hsum_eq : (Qs ++ Bs₂).sum.card + Bs₁.sum.card = Qs.sum.card + Bs.sum.card := by
    have h1 := congrArg Multiset.card (show (Qs ++ Bs₂).sum + Bs₁.sum = Qs.sum + Bs.sum by
      have hBs_eq : Bs₁.sum + Bs₂.sum = Bs.sum := by rw [← List.sum_append, List.take_append_drop]
      rw [List.sum_append]
      calc
        Qs.sum + Bs₂.sum + Bs₁.sum = Qs.sum + (Bs₁.sum + Bs₂.sum) := by ac_rfl
        _ = Qs.sum + Bs.sum := by rw [hBs_eq])
    simpa using h1
  have hlo' : n - h ≤ (Qs ++ Bs₂).sum.card + Bs₁.sum.card + W'.card := by
    rw [hsum_eq]
    dsimp [n] at hW'lo hUlt ⊢
    omega
  have hP_le_n : W'.card + Bs₁.sum.card ≤ n := by
    rw [hBs₁_sum_card]
    have hprod : W'.card + W'.card * b = (b + 1) * W'.card := by ring
    rw [hprod]
    have hW'_le_bound : W'.card ≤ n - h - (Qs.sum.card + Bs.sum.card) + smallDavenport G := by
      dsimp [n] at hW'hi hUlt ⊢
      omega
    exact (Nat.mul_le_mul_left (b + 1) hW'_le_bound).trans hthresh
  exact hasLenProductOneSubseq_of_block_interleaved hsplit' hm_pos hQs' hk₀_center hW'le hW'prod
    hBs₁_len hBs₁ hlo' hP_le_n (Or.inr hm_le)

/-- **Mixed Separators for `k₀ = 2` (`g₀ ^ 2 ∈ Z(G)`)**:
When `g₀ ^ 2 ∈ Z(G)`, `3`-blocks (`Bs₃`) need zero `g₀`-padding as separators, and any excess
elements of `W'` beyond `|Bs₃|` can be separated by singleton `{g₀}` blocks from `g₀^h`. -/
theorem hasLenProductOneSubseq_of_sq_mem_center_mixed_separators {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Qs Bs₃ : List (Multiset G)} {g₀ : G} {h m : ℕ}
    (hsplit : Multiset.replicate h g₀ + Qs.sum + Bs₃.sum + R = S)
    (hm_pos : 0 < m)
    (hQs : ∀ V ∈ Qs, IsPowerBlock g₀ V ∧ V.card ≤ m)
    (hk₀_center : g₀ ^ 2 ∈ Subgroup.center G)
    (hBs₃ : ∀ B ∈ Bs₃, IsPowerBlock g₀ B ∧ B.card = 3)
    {W' : Multiset G} (hW'le : W' ≤ R.map (g₀⁻¹ * ·)) (hW'prod : IsProductOne W')
    (hlo : Fintype.card G - h ≤ Qs.sum.card + Bs₃.sum.card + W'.card)
    (hcases :
      (W'.card ≤ Bs₃.length ∧ 4 * W'.card ≤ Fintype.card G ∧ m ≤ h + 1 ∧
        (W'.card < Bs₃.length → 3 ≤ m)) ∨
      (Bs₃.length < W'.card ∧ W'.card ≤ Bs₃.length + h ∧
        2 * W'.card + 2 * Bs₃.length ≤ Fintype.card G ∧
        (Qs.sum.card + Bs₃.sum.card + 2 * W'.card - Bs₃.length ≤ Fintype.card G ∨
          W'.card - Bs₃.length + m - 1 ≤ h))) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let n := Fintype.card G
  rcases hcases with ⟨hWle, h4W, hm_le, h3m⟩ | ⟨hBlt, hWle, h2W, hm_or⟩
  · let Bs₁ := Bs₃.take W'.card
    let Bs₂ := Bs₃.drop W'.card
    have hsplit' : Multiset.replicate h g₀ + (Qs ++ Bs₂).sum + Bs₁.sum + R = S := by
      have hBs_eq : Bs₁.sum + Bs₂.sum = Bs₃.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [List.sum_append]
      calc
        Multiset.replicate h g₀ + (Qs.sum + Bs₂.sum) + Bs₁.sum + R
            = Multiset.replicate h g₀ + Qs.sum + (Bs₁.sum + Bs₂.sum) + R := by ac_rfl
        _ = Multiset.replicate h g₀ + Qs.sum + Bs₃.sum + R := by rw [hBs_eq]
        _ = S := hsplit
    have hQs' : ∀ V ∈ Qs ++ Bs₂, IsPowerBlock g₀ V ∧ V.card ≤ m := by
      intro V hV
      rcases List.mem_append.mp hV with hVQ | hVB
      · exact hQs V hVQ
      · have hne : W'.card < Bs₃.length := by
          by_contra hge
          have hge' : Bs₃.length ≤ W'.card := not_lt.mp hge
          have hnil : Bs₂ = [] := List.drop_eq_nil_of_le hge'
          rw [hnil] at hVB
          simp at hVB
        have hmem := List.mem_of_mem_drop hVB
        exact ⟨(hBs₃ V hmem).1, (hBs₃ V hmem).2 ▸ h3m hne⟩
    have hBs₁_len : Bs₁.length = W'.card := by simp [Bs₁, hWle]
    have hBs₁ : ∀ B ∈ Bs₁, IsPowerBlock g₀ B ∧ 2 ∣ (B.card + 1) := by
      intro B hB
      have hmem := List.mem_of_mem_take hB
      exact ⟨(hBs₃ B hmem).1, by rw [(hBs₃ B hmem).2]; decide⟩
    have hBs₁_sum_card : Bs₁.sum.card = 3 * W'.card := by
      rw [sum_card_eq_const_mul 3 Bs₁ fun B hB => (hBs₃ B (List.mem_of_mem_take hB)).2, hBs₁_len]
    have hsum_eq : (Qs ++ Bs₂).sum.card + Bs₁.sum.card = Qs.sum.card + Bs₃.sum.card := by
      have h1 := congrArg Multiset.card (show (Qs ++ Bs₂).sum + Bs₁.sum = Qs.sum + Bs₃.sum by
        have hBs_eq : Bs₁.sum + Bs₂.sum = Bs₃.sum := by
          rw [← List.sum_append, List.take_append_drop]
        rw [List.sum_append]
        calc
          Qs.sum + Bs₂.sum + Bs₁.sum = Qs.sum + (Bs₁.sum + Bs₂.sum) := by ac_rfl
          _ = Qs.sum + Bs₃.sum := by rw [hBs_eq])
      simpa using h1
    have hlo' : n - h ≤ (Qs ++ Bs₂).sum.card + Bs₁.sum.card + W'.card := by
      rw [hsum_eq]
      exact hlo
    have hP_le_n : W'.card + Bs₁.sum.card ≤ n := by
      rw [hBs₁_sum_card]
      dsimp [n] at h4W ⊢
      omega
    exact hasLenProductOneSubseq_of_block_interleaved hsplit' hm_pos hQs' hk₀_center hW'le hW'prod
      hBs₁_len hBs₁ hlo' hP_le_n (Or.inr hm_le)
  · let t := W'.card - Bs₃.length
    let h_pad := h - t
    let Bs := Bs₃ ++ List.replicate t ({g₀} : Multiset G)
    have ht_le_h : t ≤ h := by omega
    have hrep_split : Multiset.replicate h_pad g₀ + Bs.sum =
        Multiset.replicate h g₀ + Bs₃.sum := by
      have hsum_rep : (List.replicate t ({g₀} : Multiset G)).sum = Multiset.replicate t g₀ := by
        induction t with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.sum_cons, ih, Multiset.replicate_succ,
            ← Multiset.singleton_add]
      rw [show Bs = Bs₃ ++ List.replicate t ({g₀} : Multiset G) from rfl,
        List.sum_append, hsum_rep]
      calc
        Multiset.replicate h_pad g₀ + (Bs₃.sum + Multiset.replicate t g₀)
            = (Multiset.replicate h_pad g₀ + Multiset.replicate t g₀) + Bs₃.sum := by ac_rfl
        _ = Multiset.replicate (h_pad + t) g₀ + Bs₃.sum := by rw [Multiset.replicate_add]
        _ = Multiset.replicate h g₀ + Bs₃.sum := by congr 2; omega
    have hsplit' : Multiset.replicate h_pad g₀ + Qs.sum + Bs.sum + R = S := by
      calc
        Multiset.replicate h_pad g₀ + Qs.sum + Bs.sum + R
            = (Multiset.replicate h_pad g₀ + Bs.sum) + Qs.sum + R := by ac_rfl
        _ = (Multiset.replicate h g₀ + Bs₃.sum) + Qs.sum + R := by rw [hrep_split]
        _ = Multiset.replicate h g₀ + Qs.sum + Bs₃.sum + R := by ac_rfl
        _ = S := hsplit
    have hBlen : Bs.length = W'.card := by
      simp [Bs, t]
      omega
    have hBs : ∀ B ∈ Bs, IsPowerBlock g₀ B ∧ 2 ∣ (B.card + 1) := by
      intro B hB
      rcases List.mem_append.mp hB with hB3 | hBg
      · exact ⟨(hBs₃ B hB3).1, by rw [(hBs₃ B hB3).2]; decide⟩
      · have heq : B = ({g₀} : Multiset G) := List.eq_of_mem_replicate hBg
        subst heq
        refine ⟨⟨[g₀], by simp, by simp⟩, by simp⟩
    have hBs₃_sum_card : Bs₃.sum.card = 3 * Bs₃.length :=
      sum_card_eq_const_mul 3 Bs₃ fun B hB => (hBs₃ B hB).2
    have hBs_card : Bs.sum.card = Bs₃.sum.card + t := by
      have h1 := congrArg Multiset.card hrep_split
      simp only [Multiset.card_add, Multiset.card_replicate] at h1
      omega
    have hlo' : n - h_pad ≤ Qs.sum.card + Bs.sum.card + W'.card := by
      rw [hBs_card]
      dsimp [h_pad, t, n] at hlo ht_le_h hBlt ⊢
      omega
    have hP_le_n : W'.card + Bs.sum.card ≤ n := by
      rw [hBs_card, hBs₃_sum_card]
      dsimp [t, n] at h2W hBlt ⊢
      omega
    have hm_or' : Qs.sum.card + Bs.sum.card + W'.card ≤ n ∨ m ≤ h_pad + 1 := by
      rw [hBs_card]
      rcases hm_or with hdir | hm_ok
      · left
        dsimp [t, n] at hdir hBlt ⊢
        omega
      · right
        dsimp [h_pad, t] at hm_ok ⊢
        omega
    exact hasLenProductOneSubseq_of_block_interleaved hsplit' hm_pos hQs hk₀_center hW'le hW'prod
      hBlen hBs hlo' hP_le_n hm_or'

end GeneralizedBlockInterleaving

/-! ## Section 2: Central-Intersection Criteria for `max count ≤ 3` -/

section CentralClosure

/-- At cardinality `s(G) + |G| - 1`, if `∀ x, S.count x ≤ 2` and `S` contains an element of
`Subgroup.center G`, then `S` contains a length-`|G|` product-one submultiset. -/
theorem gao_of_max_count_le_two_of_mem_center {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 2) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases hcenter with ⟨z, hz, hzS⟩
  have hz_pos : 1 ≤ S.count z := Multiset.count_pos.mpr hzS
  exact central_near_majority_gao hz hcard fun g _ => (hmax g).trans (by omega)

/-- **`h ≤ 3` Central Closure from multiplicity `≥ 2` or one central-shifted product-one pair**:
If `S` has critical length, `max count ≤ 3`, and some `z ∈ Z(G) ∩ S` either appears at least
twice or has a product-one pair in `(S.map (z⁻¹ * ·)).erase 1`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem gao_of_max_count_le_three_of_center_and_pair {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) {z : G} (hz : z ∈ Subgroup.center G) (hzS : z ∈ S)
    (hpair : 2 ≤ S.count z ∨
      ∃ V₀ ≤ (S.map (z⁻¹ * ·)).erase 1, V₀.card = 2 ∧ IsProductOne V₀) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases hpair with hz2 | ⟨V₀, hV₀le, hV₀card, hV₀prod⟩
  · exact central_near_majority_gao hz hcard fun g _ => (hmax g).trans (by omega)
  · let S' : Multiset G := S.map (z⁻¹ * ·)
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
    by_cases hz2 : 2 ≤ S.count z
    · exact central_near_majority_gao hz hcard fun g _ => (hmax g).trans (by omega)
    · have hz1 : S.count z = 1 := by
        have := Multiset.count_pos.mpr hzS
        omega
      have h1T : (1 : G) ∉ S' - B := by
        rw [← Multiset.count_pos, not_lt, Multiset.count_sub]
        have hc1 : S'.count (1 : G) = 1 := by rw [multiset_count_map_inv_mul_one, hz1]
        have hB1 : 1 ≤ B.count (1 : G) := by
          simp [B]
        omega
      have hmaxT : ∀ g : G, (S' - B).count g ≤ B.card + 1 := by
        intro g
        have hc_le : (S' - B).count g ≤ S'.count g :=
          Multiset.le_iff_count.mp (Multiset.sub_le_self S' B) g
        have hS'g : S'.count g ≤ 3 := by
          rw [multiset_count_map_inv_mul]
          exact hmax (z * g)
        have hBcard : B.card = 3 := by simp [B, hV₀card]
        omega
      exact gao_of_central_reservoir_max_count hz hcard hBle hB h1T hmaxT

/-- Non-identity involutions of `G`. -/
def involutionFinset (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter (fun x : G => x ≠ 1 ∧ x * x = 1)

/-- If `1 ∉ T`, `max count ≤ 3`, and `2 * |T| > 3 * (|G| - 1) - |I(G)|`, then `T` contains a
product-one pair `V₀` of size `2`. -/
theorem exists_productOne_pair_of_card_gt_involution_bound {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {T : Multiset G} (h1 : (1 : G) ∉ T) (hmax : ∀ x : G, T.count x ≤ 3)
    (hcard : 3 * (Fintype.card G - 1) - (involutionFinset G).card < 2 * T.card) :
    ∃ V₀ ≤ T, V₀.card = 2 ∧ IsProductOne V₀ := by
  by_contra hnone
  have hno_pair : ∀ V₀ ≤ T, V₀.card = 2 → ¬ IsProductOne V₀ := by
    intro V₀ hle hVcard hprod
    exact hnone ⟨V₀, hle, hVcard, hprod⟩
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
      T.count x + T.count x⁻¹ ≤ if x ∈ involutionFinset G then 2 else 3 := by
    intro x hx
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    by_cases hinv : x ∈ involutionFinset G
    · simp only [hinv, ↓reduceIte]
      have hxx : x * x = 1 := (Finset.mem_filter.mp hinv).2.2
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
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
        exact hno_pair _ hle (by simp) ⟨[x, x], rfl, by simpa using hxx⟩
      rw [hxinv]
      omega
    · simp only [hinv, ↓reduceIte]
      have hxx : x * x ≠ 1 := by
        intro heq
        exact hinv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, heq⟩)
      have hxne : x ≠ x⁻¹ := by
        intro heq
        apply hxx
        calc
          x * x = x * x⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel x
      have hzero : T.count x = 0 ∨ T.count x⁻¹ = 0 := by
        by_contra hpos
        push Not at hpos
        have hc1 : 1 ≤ T.count x := by omega
        have hc2 : 1 ≤ T.count x⁻¹ := by omega
        have hle : (([x, x⁻¹] : List G) : Multiset G) ≤ T := by
          rw [Multiset.le_iff_count]
          intro y
          by_cases hyx : y = x <;> by_cases hyi : y = x⁻¹
          · exact absurd (hyx.symm.trans hyi) hxne
          · subst hyx
            simpa [Multiset.coe_count, List.count_cons, Ne.symm hyi] using hc1
          · subst hyi
            simpa [Multiset.coe_count, List.count_cons, Ne.symm hyx] using hc2
          · simp [Multiset.coe_count, Ne.symm hyx, Ne.symm hyi]
        exact hno_pair _ hle (by simp) ⟨[x, x⁻¹], rfl, by simp⟩
      have h1_le := hmax x
      have h2_le := hmax x⁻¹
      omega
  have hsum_le : 2 * T.card ≤
      ∑ x ∈ Finset.univ.erase (1 : G), (if x ∈ involutionFinset G then (2 : ℕ) else 3) := by
    calc
      2 * T.card = T.card + T.card := by omega
      _ = ∑ x ∈ Finset.univ.erase (1 : G), T.count x +
            ∑ x ∈ Finset.univ.erase (1 : G), T.count x⁻¹ := by rw [hsum_T, hsum_inv]
      _ = ∑ x ∈ Finset.univ.erase (1 : G), (T.count x + T.count x⁻¹) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ x ∈ Finset.univ.erase (1 : G), (if x ∈ involutionFinset G then 2 else 3) :=
            Finset.sum_le_sum hbound
  have hI_sub : involutionFinset G ⊆ Finset.univ.erase (1 : G) := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ _⟩
  have hsum_eval :
      ∑ x ∈ Finset.univ.erase (1 : G), (if x ∈ involutionFinset G then (2 : ℕ) else 3) +
        (involutionFinset G).card =
      3 * (Fintype.card G - 1) := by
    have hsplit_sum :
        ∑ x ∈ Finset.univ.erase (1 : G),
            ((if x ∈ involutionFinset G then (2 : ℕ) else 3) +
              (if x ∈ involutionFinset G then (1 : ℕ) else 0)) =
          ∑ _x ∈ Finset.univ.erase (1 : G), (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hsplit_sum
    have hI_sum : ∑ x ∈ Finset.univ.erase (1 : G), (if x ∈ involutionFinset G then (1 : ℕ) else 0) =
        (involutionFinset G).card := by
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hI_sub h, h⟩⟩
    rw [hI_sum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at hsplit_sum
    omega
  omega

/-- If `|G| ≤ 2 * d(G) + (involutionFinset G).card`, `S.card = s(G) + |G| - 1`,
`∀ x, S.count x ≤ 3`, and `S` meets `Subgroup.center G`, then `S` contains a length-`|G|`
product-one submultiset. -/
theorem gao_of_max_count_le_three_of_mem_center_of_involution_bound {G : Type*} [Group G]
    [Fintype G] [DecidableEq G]
    (hinv_bound : Fintype.card G ≤ 2 * smallDavenport G + (involutionFinset G).card)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rcases hcenter with ⟨z, hz, hzS⟩
  by_cases hcard1 : Fintype.card G = 1
  · refine ⟨Multiset.replicate 1 z, ?_, by simp [hcard1], ?_⟩
    · simpa using Multiset.singleton_le.mpr hzS
    · refine ⟨[z], by simp, ?_⟩
      simpa [hcard1] using pow_card_eq_one (x := z)
  · have hn2 : 2 ≤ Fintype.card G := by
      have hn1 : 0 < Fintype.card G := Fintype.card_pos
      omega
    apply gao_of_max_count_le_three_of_center_and_pair hcard hmax hz hzS
    by_cases hz2 : 2 ≤ S.count z
    · exact Or.inl hz2
    · right
      have hz1 : S.count z = 1 := by
        have := Multiset.count_pos.mpr hzS
        omega
      let S' := S.map (z⁻¹ * ·)
      let T := S'.erase 1
      have h1S' : S'.count (1 : G) = 1 := by rw [multiset_count_map_inv_mul_one, hz1]
      have h1T : (1 : G) ∉ T := by
        rw [← Multiset.count_pos, not_lt, Multiset.count_erase_self, h1S']
      have hmaxT : ∀ x : G, T.count x ≤ 3 := fun x => by
        have h1 := Multiset.le_iff_count.mp (Multiset.erase_le (1 : G) S') x
        rw [multiset_count_map_inv_mul] at h1
        exact h1.trans (hmax (z * x))
      have hTcard : T.card = Fintype.card G + smallDavenport G - 1 := by
        have hmem1 : (1 : G) ∈ S' := Multiset.count_pos.mp (by omega)
        rw [Multiset.card_erase_of_mem hmem1, Multiset.card_map, hcard,
          sConst_eq_smallDavenport_add_one, Nat.pred_eq_sub_one]
        omega
      have hgt : 3 * (Fintype.card G - 1) - (involutionFinset G).card < 2 * T.card := by
        rw [hTcard]
        omega
      exact exists_productOne_pair_of_card_gt_involution_bound h1T hmaxT hgt

end CentralClosure

/-! ## Section 3: Pair Decomposition and `(2, 3)` Product-One Reservoirs -/

section UnshiftedPhaseTwo

theorem isPowerBlock_one_iff_isProductOne {G : Type*} [Monoid G] (V : Multiset G) :
    IsPowerBlock (1 : G) V ↔ IsProductOne V := by
  simp [IsPowerBlock, IsProductOne]

/-- Every multiset `T` over `G \ {g₀}` with maximum multiplicity at most `2` decomposes as
`Vs.sum + R = T` where `Vs` consists of `2`-element `g₀`-power blocks and `R.card < |G|`. -/
theorem extract_powerBlocks_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g₀ : G) : ∀ (m : ℕ) (T : Multiset G),
      T.card = m → g₀ ∉ T → (∀ x : G, T.count x ≤ 2) →
      ∃ (Vs : List (Multiset G)) (R : Multiset G),
        Vs.sum + R = T ∧
        (∀ V ∈ Vs, V.card = 2 ∧ IsPowerBlock g₀ V) ∧
        R.card < Fintype.card G := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm hg₀ hmax
    by_cases hlt : T.card < Fintype.card G
    · exact ⟨[], T, by simp, fun V hV => by simp at hV, hlt⟩
    · have hge : Fintype.card G ≤ T.card := not_lt.mp hlt
      obtain ⟨V, hVle, hVcard, hVpow⟩ :=
        exists_powerBlock_of_max_count_le_two g₀ hg₀ hmax hge
      have hTV_card : (T - V).card < m := by
        rw [Multiset.card_sub hVle, hm, hVcard]
        have := Multiset.card_le_card hVle
        omega
      have hg₀_TV : g₀ ∉ T - V := fun hmem =>
        hg₀ (Multiset.mem_of_le (Multiset.sub_le_self T V) hmem)
      have hmax_TV : ∀ x : G, (T - V).count x ≤ 2 := fun x =>
        (Multiset.le_iff_count.mp (Multiset.sub_le_self T V) x).trans (hmax x)
      obtain ⟨Vs, R, hsum, hVs, hRlt⟩ :=
        ih (T - V).card hTV_card (T - V) rfl hg₀_TV hmax_TV
      refine ⟨V :: Vs, R, ?_, ?_, hRlt⟩
      · rw [List.sum_cons, add_assoc, hsum, add_comm V (T - V), Multiset.sub_add_cancel hVle]
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWmem
        · exact ⟨hVcard, hVpow⟩
        · exact hVs W hWmem

/-- When `S = Vs.sum + R` where `Vs` consists of product-one pairs, any product-one `W ≤ R`
with `|G| - |Vs.sum| ≤ |W| ≤ |G|` and `|W| % 2 = |G| % 2` completes to a length-`|G|` product-one
submultiset of `S`. -/
theorem hasLenProductOneSubseq_of_pair_blocks_parity {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs : List (Multiset G)}
    (hsplit : Vs.sum + R = S)
    (hVs : ∀ V ∈ Vs, V.card = 2 ∧ IsProductOne V)
    {W : Multiset G} (hWle : W ≤ R) (hWprod : IsProductOne W)
    (hWlo : Fintype.card G - Vs.sum.card ≤ W.card) (hWhi : W.card ≤ Fintype.card G)
    (hpar : W.card % 2 = Fintype.card G % 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  have hVs_sum_card : Vs.sum.card = 2 * Vs.length :=
    sum_card_eq_const_mul 2 Vs fun V hV => (hVs V hV).1
  let k := (Fintype.card G - W.card) / 2
  have hk_eq : 2 * k = Fintype.card G - W.card := by
    dsimp [k]
    omega
  have hk_le : k ≤ Vs.length := by
    rw [hVs_sum_card] at hWlo
    omega
  let P := Vs.take k
  have hP_len : P.length = k := by simp [P, hk_le]
  have hP_card : P.sum.card = 2 * k := by
    rw [sum_card_eq_const_mul 2 P fun V hV => (hVs V (List.mem_of_mem_take hV)).1, hP_len]
  have hP_le : P.sum ≤ Vs.sum := by
    have h1 : P.sum + (Vs.drop k).sum = Vs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [← h1]
    exact Multiset.le_add_right _ _
  have hP_prod : IsProductOne P.sum :=
    isProductOne_list_sum fun V hV => (hVs V (List.mem_of_mem_take hV)).2
  refine ⟨P.sum + W, ?_, ?_, isProductOne_add hP_prod hWprod⟩
  · rw [← hsplit]
    exact add_le_add hP_le hWle
  · rw [Multiset.card_add, hP_card, hk_eq]
    omega

private theorem exists_two_three_sum_eq :
    ∀ b a k : ℕ, 2 ≤ a → 1 ≤ b → 2 ≤ k → k ≤ 2 * a + 3 * b - 2 →
      ∃ x ≤ a, ∃ y ≤ b, 2 * x + 3 * y = k
  | 0, _, _, _, hb, _, _ => by omega
  | 1, a, k, ha, _, hk2, hkle => by
    by_cases heven : k % 2 = 0
    · refine ⟨k / 2, ?_, 0, by omega, ?_⟩ <;> omega
    · refine ⟨(k - 3) / 2, ?_, 1, le_rfl, ?_⟩ <;> omega
  | b' + 2, a, k, ha, _, hk2, hkle => by
    have ih := exists_two_three_sum_eq (b' + 1) a
    by_cases hlow : k ≤ 2 * a + 3 * (b' + 1) - 2
    · obtain ⟨x, hx, y, hy, hsum⟩ := ih k ha (by omega) hk2 hlow
      exact ⟨x, hx, y, by omega, hsum⟩
    · have hk3_lo : 2 ≤ k - 3 := by omega
      have hk3_hi : k - 3 ≤ 2 * a + 3 * (b' + 1) - 2 := by omega
      obtain ⟨x, hx, y, hy, hsum⟩ := ih (k - 3) ha (by omega) hk3_lo hk3_hi
      refine ⟨x, hx, y + 1, by omega, ?_⟩
      omega

/-- **2-and-3 Block Length Reservoir**:
If `Vs₂` has `≥ 2` product-one pairs and `Vs₃` has `≥ 1` product-one triples, then `Vs₂.sum + Vs₃.sum`
realizes EVERY product-one length `k ∈ {0} ∪ [2, u - 2] ∪ {u}` (`u = |Vs₂.sum| + |Vs₃.sum|`). -/
theorem hasProductOneLengths_two_three_blocks {G : Type*} [Group G]
    {Vs₂ Vs₃ : List (Multiset G)}
    (ha : 2 ≤ Vs₂.length) (hb : 1 ≤ Vs₃.length)
    (h₂ : ∀ V ∈ Vs₂, V.card = 2 ∧ IsProductOne V)
    (h₃ : ∀ V ∈ Vs₃, V.card = 3 ∧ IsProductOne V) :
    ∀ k : ℕ,
      k = 0 ∨ (2 ≤ k ∧ k ≤ Vs₂.sum.card + Vs₃.sum.card - 2) ∨
        k = Vs₂.sum.card + Vs₃.sum.card →
      ∃ U ≤ Vs₂.sum + Vs₃.sum, U.card = k ∧ IsProductOne U := by
  have h2sum : Vs₂.sum.card = 2 * Vs₂.length :=
    sum_card_eq_const_mul 2 Vs₂ (fun V hV => (h₂ V hV).1)
  have h3sum : Vs₃.sum.card = 3 * Vs₃.length :=
    sum_card_eq_const_mul 3 Vs₃ (fun V hV => (h₃ V hV).1)
  intro k hk
  rcases hk with rfl | ⟨hk2, hk_hi⟩ | rfl
  · exact ⟨0, Multiset.zero_le _, rfl, isProductOne_zero⟩
  · have hkle : k ≤ 2 * Vs₂.length + 3 * Vs₃.length - 2 := by
      rw [← h2sum, ← h3sum]
      exact hk_hi
    obtain ⟨x, hx, y, hy, hsum⟩ :=
      exists_two_three_sum_eq Vs₃.length Vs₂.length k ha hb hk2 hkle
    let P₂ := Vs₂.take x
    let P₃ := Vs₃.take y
    have hP₂_le : P₂.sum ≤ Vs₂.sum := by
      have h1 : P₂.sum + (Vs₂.drop x).sum = Vs₂.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [← h1]
      exact Multiset.le_add_right _ _
    have hP₃_le : P₃.sum ≤ Vs₃.sum := by
      have h1 : P₃.sum + (Vs₃.drop y).sum = Vs₃.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [← h1]
      exact Multiset.le_add_right _ _
    have hP₂_card : P₂.sum.card = 2 * x := by
      rw [sum_card_eq_const_mul 2 P₂ (fun V hV => (h₂ V (List.mem_of_mem_take hV)).1)]
      simp [P₂, hx]
    have hP₃_card : P₃.sum.card = 3 * y := by
      rw [sum_card_eq_const_mul 3 P₃ (fun V hV => (h₃ V (List.mem_of_mem_take hV)).1)]
      simp [P₃, hy]
    have hP₂_prod : IsProductOne P₂.sum :=
      isProductOne_list_sum fun V hV => (h₂ V (List.mem_of_mem_take hV)).2
    have hP₃_prod : IsProductOne P₃.sum :=
      isProductOne_list_sum fun V hV => (h₃ V (List.mem_of_mem_take hV)).2
    refine ⟨P₂.sum + P₃.sum, add_le_add hP₂_le hP₃_le, ?_, isProductOne_add hP₂_prod hP₃_prod⟩
    rw [Multiset.card_add, hP₂_card, hP₃_card, hsum]
  · refine ⟨Vs₂.sum + Vs₃.sum, le_rfl, Multiset.card_add _ _, isProductOne_add
      (isProductOne_list_sum fun V hV => (h₂ V hV).2)
      (isProductOne_list_sum fun V hV => (h₃ V hV).2)⟩

/-- When `S = Vs₂.sum + Vs₃.sum + R` with `2 ≤ Vs₂.length` product-one pairs and
`1 ≤ Vs₃.length` product-one triples (`u = |Vs₂.sum| + |Vs₃.sum| ≤ |G|`), any product-one
`W ≤ R` with `|G| - u ≤ |W| ≤ |G|` and `|W| ∉ {|G| - 1, |G| - u + 1}` completes to a
length-`|G|` product-one submultiset of `S`. -/
theorem hasLenProductOneSubseq_of_two_three_blocks {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S R : Multiset G} {Vs₂ Vs₃ : List (Multiset G)}
    (hsplit : Vs₂.sum + Vs₃.sum + R = S)
    (ha : 2 ≤ Vs₂.length) (hb : 1 ≤ Vs₃.length)
    (h₂ : ∀ V ∈ Vs₂, V.card = 2 ∧ IsProductOne V)
    (h₃ : ∀ V ∈ Vs₃, V.card = 3 ∧ IsProductOne V)
    (hu_le : Vs₂.sum.card + Vs₃.sum.card ≤ Fintype.card G)
    {W : Multiset G} (hWle : W ≤ R) (hWprod : IsProductOne W)
    (hWlo : Fintype.card G - (Vs₂.sum.card + Vs₃.sum.card) ≤ W.card)
    (hWhi : W.card ≤ Fintype.card G)
    (hnot_n1 : W.card ≠ Fintype.card G - 1)
    (hnot_u1 : W.card ≠ Fintype.card G - (Vs₂.sum.card + Vs₃.sum.card) + 1) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  let u := Vs₂.sum.card + Vs₃.sum.card
  let k := Fintype.card G - W.card
  have h2sum : Vs₂.sum.card = 2 * Vs₂.length :=
    sum_card_eq_const_mul 2 Vs₂ (fun V hV => (h₂ V hV).1)
  have h3sum : Vs₃.sum.card = 3 * Vs₃.length :=
    sum_card_eq_const_mul 3 Vs₃ (fun V hV => (h₃ V hV).1)
  have hk_range : k = 0 ∨ (2 ≤ k ∧ k ≤ u - 2) ∨ k = u := by
    dsimp [k, u] at hu_le hWlo hWhi hnot_n1 hnot_u1 ⊢
    omega
  obtain ⟨U, hUle, hUcard, hUprod⟩ :=
    hasProductOneLengths_two_three_blocks ha hb h₂ h₃ k hk_range
  refine ⟨U + W, ?_, ?_, isProductOne_add hUprod hWprod⟩
  · rw [← hsplit]
    exact add_le_add hUle hWle
  · rw [Multiset.card_add, hUcard]
    dsimp [k]
    omega

end UnshiftedPhaseTwo

end GaoNonabelian
