import GaoNonabelian.Defs
import Mathlib.Tactic.FinCases

/-!
# Shared Multiset, List, Subgroup-Instance, and `Fin 4` Utilities

Centralizes instance-diamond conversions, isomorphism/inversion invariances for `s`/`d`/`s'`,
multiset counting helpers, and `Fin 4` pigeonhole lemmas used across modules.
-/

namespace GaoNonabelian

/-! ## Section 1: Instance Diamonds and Subgroup Cardinalities -/

section InstanceDiamonds

theorem card_congr_fintype {α : Type*} (inst₁ inst₂ : Fintype α) :
    @Fintype.card α inst₁ = @Fintype.card α inst₂ :=
  congrArg (@Fintype.card α) (Subsingleton.elim inst₁ inst₂)

theorem sConst_congr_fintype {G : Type*} [Group G] (inst₁ inst₂ : Fintype G) :
    @sConst G _ inst₁ = @sConst G _ inst₂ :=
  congrArg (@sConst G _) (Subsingleton.elim inst₁ inst₂)

theorem smallDavenport_congr_fintype {G : Type*} [Group G] (inst₁ inst₂ : Fintype G) :
    @smallDavenport G _ inst₁ = @smallDavenport G _ inst₂ :=
  congrArg (@smallDavenport G _) (Subsingleton.elim inst₁ inst₂)

theorem sPrimeConst_congr_fintype {G : Type*} [Group G] (inst₁ inst₂ : Fintype G) :
    @sPrimeConst G _ inst₁ = @sPrimeConst G _ inst₂ :=
  congrArg (@sPrimeConst G _) (Subsingleton.elim inst₁ inst₂)

theorem filter_congr_decidable {α : Type*} (S : Multiset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    @Multiset.filter α p d₁ S = @Multiset.filter α p d₂ S :=
  congrArg (fun d => @Multiset.filter α p d S) (Subsingleton.elim d₁ d₂)

theorem count_congr_decidableEq {α : Type*} (d₁ d₂ : DecidableEq α) (a : α) (S : Multiset α) :
    @Multiset.count α d₁ a S = @Multiset.count α d₂ a S :=
  congrArg (fun d => @Multiset.count α d a S)
    (funext fun _ => funext fun _ => Subsingleton.elim _ _)

theorem decidableEq_eq_classical (α : Type*) (d : DecidableEq α) :
    d = Classical.decEq α :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

theorem subgroup_card_lt_of_ne_top {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (hH : H ≠ ⊤) :
    Fintype.card H < Fintype.card G := by
  have hnot_univ : ∃ x : G, x ∉ H := by
    by_contra hall; push Not at hall; exact hH (top_le_iff.mp fun x _ => hall x)
  rcases hnot_univ with ⟨x, hxH⟩
  exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective (by simpa using hxH)

theorem card_eq_card_quotient_mul_card_subgroup_fintype {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [Fintype N] [Fintype (G ⧸ N)] :
    Fintype.card G = Fintype.card (G ⧸ N) * Fintype.card N := by
  simpa [Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup N

theorem quotient_card_lt_of_ne_bot {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [Fintype N] [Fintype (G ⧸ N)] (hN : N ≠ ⊥) :
    Fintype.card (G ⧸ N) < Fintype.card G := by
  have hmem : ∃ x : G, x ∈ N ∧ x ≠ 1 := by
    by_contra hall; push Not at hall
    exact hN (le_antisymm (fun x hx => Subgroup.mem_bot.mpr (hall x hx)) bot_le)
  rcases hmem with ⟨x, hxN, hxne⟩
  have hN_gt1 : 1 < Fintype.card N :=
    Fintype.one_lt_card_iff.mpr ⟨⟨x, hxN⟩, 1, fun h => hxne (congrArg Subtype.val h)⟩
  rw [card_eq_card_quotient_mul_card_subgroup_fintype N]
  exact lt_mul_of_one_lt_right Fintype.card_pos hN_gt1

end InstanceDiamonds

/-! ## Section 2: Isomorphism and Inversion Invariance -/

section EquivAndInversion

/-- Multiplicative isomorphism preserves `IsProductOne`. -/
theorem isProductOne_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {S : Multiset G} : IsProductOne (S.map e) ↔ IsProductOne S := by
  constructor
  · intro h
    have h1 := isProductOne_map_monoidHom e.symm.toMonoidHom h
    simpa [Multiset.map_map] using h1
  · exact isProductOne_map_monoidHom e.toMonoidHom

private theorem sConst_le_of_mulEquiv {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (φ : A ≃* B) : sConst B ≤ sConst A := by
  classical
  apply Nat.find_min'
  intro S hScard
  have hS' : (S.map φ.symm).card = sConst A := by simpa using hScard
  rcases sConst_spec_eq hS' with ⟨T, hTle, hTne, hTprod⟩
  refine ⟨T.map φ, ?_, ?_, (isProductOne_map_mulEquiv φ).mpr hTprod⟩
  · have h1 := Multiset.map_le_map (f := φ) hTle
    simpa [Multiset.map_map] using h1
  · intro h0
    apply hTne
    have := congrArg Multiset.card h0
    simpa using this

/-- Multiplicative isomorphism preserves `sConst`. -/
theorem sConst_congr {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (e : G ≃* H) :
    sConst G = sConst H :=
  le_antisymm (sConst_le_of_mulEquiv e.symm) (sConst_le_of_mulEquiv e)

/-- Multiplicative isomorphism preserves `smallDavenport`. -/
theorem smallDavenport_congr {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) : smallDavenport G = smallDavenport H := by
  dsimp [smallDavenport]
  rw [sConst_congr e]

private theorem sPrimeConst_congr_le {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (f : A ≃* B) : sPrimeConst B ≤ sPrimeConst A := by
  apply sPrimeConst_le_of_forall
  intro S hScard
  have hcardA : (S.map f.symm).card = sPrimeConst A := by
    rw [Multiset.card_map, hScard]
  obtain ⟨T, hTle, hTcard, ⟨L, hLcoe, hLprod⟩⟩ := sPrimeConst_spec_eq hcardA
  refine ⟨T.map f, ?_, ?_, ⟨L.map f, ?_, ?_⟩⟩
  · have h1 := Multiset.map_le_map (f := f) hTle
    have h2 : (S.map f.symm).map f = S := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun x _ => f.apply_symm_apply x).trans (Multiset.map_id S)
    rwa [h2] at h1
  · rw [Multiset.card_map, hTcard, Fintype.card_congr f.toEquiv]
  · rw [← Multiset.map_coe, hLcoe]
  · have hmp : (L.map f.toMonoidHom).prod = f (L.prod) :=
      (MonoidHom.map_list_prod f.toMonoidHom L).symm
    change (L.map f.toMonoidHom).prod = 1
    rw [hmp, hLprod, map_one]

/-- Multiplicative isomorphism preserves `sPrimeConst`. -/
theorem sPrimeConst_congr {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) : sPrimeConst G = sPrimeConst H :=
  le_antisymm (sPrimeConst_congr_le e.symm) (sPrimeConst_congr_le e)

theorem list_prod_map_inv_reverse {G : Type*} [Group G] (L : List G) :
    (L.reverse.map Inv.inv).prod = (L.prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

theorem isProductOne_map_inv {G : Type*} [Group G] {S : Multiset G}
    (hS : IsProductOne S) : IsProductOne (S.map Inv.inv) := by
  rcases hS with ⟨L, rfl, hL⟩
  refine ⟨L.reverse.map Inv.inv, ?_, ?_⟩
  · rw [← Multiset.map_coe, Multiset.coe_reverse]
  · rw [list_prod_map_inv_reverse, hL, inv_one]

private theorem multiset_map_inv_inv {G : Type*} [InvolutiveInv G] (S : Multiset G) :
    (S.map Inv.inv).map Inv.inv = S := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' S]
  exact Multiset.map_congr rfl fun x _ => inv_inv x

theorem hasLenProductOneSubseq_map_inv {G : Type*} [Group G] (S : Multiset G) (k : ℕ) :
    HasLenProductOneSubseq k (S.map Inv.inv) ↔ HasLenProductOneSubseq k S := by
  have aux : ∀ T : Multiset G, HasLenProductOneSubseq k T → HasLenProductOneSubseq k (T.map Inv.inv) := by
    rintro T ⟨U, hUle, hUcard, hUprod⟩
    exact ⟨U.map Inv.inv, Multiset.map_le_map hUle, by simpa using hUcard,
      isProductOne_map_inv hUprod⟩
  constructor
  · intro h
    have h' := aux (S.map Inv.inv) h
    rwa [multiset_map_inv_inv] at h'
  · exact aux S

theorem hasNonemptyProductOneSubseq_map_inv {G : Type*} [Group G] (S : Multiset G) :
    HasNonemptyProductOneSubseq (S.map Inv.inv) ↔ HasNonemptyProductOneSubseq S := by
  have aux : ∀ T : Multiset G,
      HasNonemptyProductOneSubseq T → HasNonemptyProductOneSubseq (T.map Inv.inv) := by
    rintro T ⟨U, hUle, hUne, hUprod⟩
    refine ⟨U.map Inv.inv, Multiset.map_le_map hUle, ?_, isProductOne_map_inv hUprod⟩
    intro h0
    apply hUne
    have := congrArg Multiset.card h0
    simp only [Multiset.card_map, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp this
  constructor
  · intro h
    have h' := aux (S.map Inv.inv) h
    rwa [multiset_map_inv_inv] at h'
  · exact aux S

end EquivAndInversion

/-! ## Section 3: Multiset and List Counting Utilities -/

section MultisetAndListCounting

theorem multiset_sum_count_univ {α : Type*} [Fintype α] [DecidableEq α] (S : Multiset α) :
    ∑ x : α, S.count x = S.card := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have hsub : ∑ x : α, (a ::ₘ s).count x =
        ∑ x : α, (s.count x + if a = x then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Multiset.count_cons]
      by_cases hx : a = x
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [hsub, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

theorem multiset_count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (M : Multiset α) (a : α) :
    (M.map f).count (f a) = M.count a := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases hxa : a = x
    · subst hxa; simp
    · have hfne : f a ≠ f x := fun h => hxa (hf h)
      simp [hxa, hfne]

theorem multiset_count_map_disj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {b : β} (h : ∀ a, f a ≠ b) (M : Multiset α) :
    (M.map f).count b = 0 := by
  rw [Multiset.count_eq_zero]
  intro hb
  rcases Multiset.mem_map.mp hb with ⟨a, _, rfl⟩
  exact h a rfl

theorem list_coe_count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (L : List α) (a : α) :
    ((L.map f : List β) : Multiset β).count (f a) = L.count a := by
  rw [← Multiset.map_coe, multiset_count_map_of_inj f hf, Multiset.coe_count]

theorem list_coe_count_map_disj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {b : β} (h : ∀ a, f a ≠ b) (L : List α) :
    ((L.map f : List β) : Multiset β).count b = 0 := by
  rw [← Multiset.map_coe]
  exact multiset_count_map_disj f h (L : Multiset α)

theorem multiset_count_map_inv_mul {G : Type*} [Group G] [DecidableEq G]
    (S : Multiset G) (z x : G) :
    (S.map (z⁻¹ * ·)).count x = S.count (z * x) := by
  have hmul : (S.map (z⁻¹ * ·)).count (z⁻¹ * (z * x)) = S.count (z * x) :=
    multiset_count_map_of_inj (z⁻¹ * ·) (mul_right_injective z⁻¹) S (z * x)
  simpa [inv_mul_cancel_left] using hmul

theorem multiset_count_map_inv_mul_one {G : Type*} [Group G] [DecidableEq G]
    (S : Multiset G) (z : G) :
    (S.map (z⁻¹ * ·)).count (1 : G) = S.count z := by
  simpa [mul_one] using multiset_count_map_inv_mul S z 1

theorem multiset_replicate_le_iff {α : Type*} [DecidableEq α] {k : ℕ} {x : α}
    {S : Multiset α} :
    Multiset.replicate k x ≤ S ↔ k ≤ S.count x := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h
    simpa using h x
  · intro h y
    by_cases hy : y = x
    · subst hy; simpa using h
    · simp [Multiset.count_replicate, Ne.symm hy]

theorem multiset_exists_le_of_map_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {S : Multiset α} {U : Multiset β} (h : U ≤ S.map f) :
    ∃ B ≤ S, B.map f = U := by
  induction U using Multiset.induction generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
  | @cons y u ih =>
    have hy : y ∈ S.map f := Multiset.mem_of_le h (Multiset.mem_cons_self y u)
    obtain ⟨x, hxS, rfl⟩ := Multiset.mem_map.mp hy
    have hule : u ≤ (S.erase x).map f := by
      have hcons_eq : f x ::ₘ (S.erase x).map f = S.map f := by
        rw [← Multiset.map_cons, Multiset.cons_erase hxS]
      rw [Multiset.le_iff_count]
      intro z
      have hc₁ := Multiset.le_iff_count.mp h z
      have hc₂ := congrArg (Multiset.count z) hcons_eq
      simp only [Multiset.count_cons] at hc₁ hc₂
      change u.count z + (if z = f x then 1 else 0) ≤ (S.map f).count z at hc₁
      have hc₂' : (S.map f).count z =
          ((S.erase x).map f).count z + (if z = f x then 1 else 0) := hc₂.symm
      omega
    obtain ⟨B₀, hB₀le, hB₀map⟩ := ih hule
    refine ⟨x ::ₘ B₀, ?_, ?_⟩
    · rw [← Multiset.cons_erase hxS]
      exact Multiset.cons_le_cons x hB₀le
    · simp [hB₀map]

theorem multiset_exists_list_map_eq_of_coe_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) : ∀ (Lβ : List β) (B : Multiset α),
      B.map f = (Lβ : Multiset β) → ∃ Lα : List α, (Lα : Multiset α) = B ∧ Lα.map f = Lβ
  | [], B, hB => by
    have hcard : B.card = 0 := by
      have hc := congrArg Multiset.card hB
      simpa using hc
    have hB0 : B = 0 := Multiset.card_eq_zero.mp hcard
    subst hB0
    exact ⟨[], rfl, rfl⟩
  | y :: ys, B, hB => by
    have hy : y ∈ B.map f := by
      rw [hB]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨x, hxB, rfl⟩ := Multiset.mem_map.mp hy
    have herase_map : (B.erase x).map f = (ys : Multiset β) := by
      have hcons : f x ::ₘ (B.erase x).map f = f x ::ₘ (ys : Multiset β) := by
        rw [← Multiset.map_cons, Multiset.cons_erase hxB, hB, Multiset.cons_coe]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add (f x)] at hcons
      exact add_left_cancel hcons
    obtain ⟨L₀, hL₀coe, hL₀map⟩ :=
      multiset_exists_list_map_eq_of_coe_eq f ys (B.erase x) herase_map
    refine ⟨x :: L₀, ?_, ?_⟩
    · rw [← Multiset.cons_coe, hL₀coe, Multiset.cons_erase hxB]
    · simp [hL₀map]

theorem multiset_lift_subtype {α : Type*} (p : α → Prop) (T : Multiset α)
    (hT : ∀ x ∈ T, p x) : ∃ TH : Multiset {x // p x}, TH.map Subtype.val = T := by
  induction T using Multiset.induction with
  | empty => exact ⟨0, rfl⟩
  | @cons x s ih =>
    have hx : p x := hT x (Multiset.mem_cons_self x s)
    obtain ⟨sh, hsh⟩ := ih (fun y hy => hT y (Multiset.mem_cons_of_mem hy))
    exact ⟨⟨x, hx⟩ ::ₘ sh, by simp [hsh]⟩

theorem multiset_erase_le_of_le_add_singleton {α : Type*} [DecidableEq α]
    {U R' : Multiset α} {w : α} (hUle : U ≤ R' + {w}) : U.erase w ≤ R' := by
  rw [Multiset.le_iff_count]
  intro x
  have hx := Multiset.le_iff_count.mp hUle x
  rw [Multiset.count_add, Multiset.count_singleton] at hx
  by_cases hxw : x = w
  · subst hxw
    by_cases hw : x ∈ U
    · have hc := congrArg (Multiset.count x) (Multiset.cons_erase hw)
      rw [Multiset.count_cons_self] at hc
      simp at hx
      omega
    · rw [Multiset.erase_of_notMem hw]
      simp [Multiset.count_eq_zero.mpr hw]
  · have hc : (U.erase w).count x = U.count x := by
      by_cases hw : w ∈ U
      · have hce := congrArg (Multiset.count x) (Multiset.cons_erase hw)
        simp only [Multiset.count_cons, hxw, ↓reduceIte, add_zero] at hce
        exact hce
      · rw [Multiset.erase_of_notMem hw]
    rw [hc]
    simp [hxw] at hx
    exact hx

theorem multiset_le_of_le_add_singleton_notMem {α : Type*} [DecidableEq α]
    {U R' : Multiset α} {w : α} (hUle : U ≤ R' + {w}) (hwU : w ∉ U) : U ≤ R' := by
  rw [Multiset.le_iff_count]
  intro x
  have hx := Multiset.le_iff_count.mp hUle x
  rw [Multiset.count_add, Multiset.count_singleton] at hx
  by_cases hxw : x = w
  · subst hxw
    rw [Multiset.count_eq_zero.mpr hwU]
    omega
  · simp [hxw] at hx
    exact hx

theorem multiset_sum_toAdd_eq_zero_of_isProductOne {A : Type*} [AddCommGroup A]
    {U : Multiset (Multiplicative A)} (hU : IsProductOne U) :
    (U.map Multiplicative.toAdd).sum = 0 := by
  rcases hU with ⟨L, hLcoe, hLprod⟩
  have h1 : (L.map Multiplicative.toAdd : Multiset A) = U.map Multiplicative.toAdd := by
    rw [← Multiset.map_coe, hLcoe]
  rw [← h1, Multiset.sum_coe]
  have aux : ∀ xs : List (Multiplicative A),
      (xs.map Multiplicative.toAdd).sum = Multiplicative.toAdd xs.prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, toAdd_mul, ihy]
  rw [aux L, hLprod, toAdd_one]

theorem exists_sublist_of_le_coe {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (S : Multiset α), S ≤ (L : Multiset α) →
      ∃ M : List α, List.Sublist M L ∧ (M : Multiset α) = S
  | [], S, hS => by
    have h0 : S = 0 := le_antisymm hS (Multiset.zero_le _)
    subst h0
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | a :: rest, S, hS => by
    by_cases ha : a ∈ S
    · have hS' : S.erase a ≤ (rest : Multiset α) := by
        rw [Multiset.le_iff_count]
        intro x
        have h := Multiset.le_iff_count.mp hS x
        have hce := congrArg (Multiset.count x) (Multiset.cons_erase ha)
        rw [Multiset.coe_count]
        simp only [Multiset.coe_count, List.count_cons, beq_iff_eq] at h
        by_cases hx : x = a
        · subst hx
          rw [Multiset.count_cons_self] at hce
          simp only [↓reduceIte] at h
          omega
        · rw [Multiset.count_cons_of_ne hx] at hce
          simp only [Ne.symm hx, ↓reduceIte, add_zero] at h
          omega
      obtain ⟨M, hMsub, hMcoe⟩ := exists_sublist_of_le_coe rest (S.erase a) hS'
      refine ⟨a :: M, hMsub.cons_cons a, ?_⟩
      change a ::ₘ (M : Multiset α) = S
      rw [hMcoe, Multiset.cons_erase ha]
    · have hS' : S ≤ (rest : Multiset α) := by
        rw [Multiset.le_iff_count]
        intro x
        have h := Multiset.le_iff_count.mp hS x
        by_cases hx : x = a
        · subst hx
          rw [Multiset.count_eq_zero.mpr ha]
          omega
        · simp only [Multiset.coe_count, List.count_cons_of_ne (Ne.symm hx)] at h ⊢
          exact h
      obtain ⟨M, hMsub, hMcoe⟩ := exists_sublist_of_le_coe rest S hS'
      exact ⟨M, List.Sublist.cons _ hMsub, hMcoe⟩

theorem exists_mask_of_sublist {α : Type*} :
    ∀ {M L : List α}, List.Sublist M L →
      ∃ mask : List Bool, mask.length = L.length ∧
        (List.zip mask L).filterMap (fun p => if p.1 then some p.2 else none) = M
  | [], [], List.Sublist.slnil => ⟨[], rfl, rfl⟩
  | _, _ :: rest, List.Sublist.cons a h => by
    obtain ⟨mask, hlen, hfm⟩ := exists_mask_of_sublist h
    exact ⟨false :: mask, by simp [hlen], by simpa using hfm⟩
  | _ :: _, _ :: rest, List.Sublist.cons_cons a h => by
    obtain ⟨mask, hlen, hfm⟩ := exists_mask_of_sublist h
    exact ⟨true :: mask, by simp [hlen], by simpa using hfm⟩

theorem list_flatMap_length {α β : Type*} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map (fun a => (f a).length)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

theorem list_flatMap_prod {G : Type*} [Monoid G] {α : Type*} (L : List α) (f : α → List G) :
    (L.flatMap f).prod = (L.map (fun a => (f a).prod)).prod := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]

theorem list_flatMap_coe {α β : Type*} (L : List α) (f : α → List β) :
    ((L.flatMap f : List β) : Multiset β) = (L.map (fun a => (f a : Multiset β))).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add, List.map_cons, List.sum_cons, ih]

theorem finRange_map_getElem_sum {α β : Type*} [AddCommMonoid β] (Ls : List α) (h : α → β) :
    ((List.finRange Ls.length : Multiset (Fin Ls.length)).map (fun i => h (Ls[i.1]'i.isLt))).sum =
      (Ls.map h).sum := by
  have h1 : (List.finRange Ls.length).map (fun i => h (Ls[i.1]'i.isLt)) = Ls.map h := by
    induction Ls with
    | nil => simp
    | cons a rest ih => simp [List.finRange_succ, List.map_map, Function.comp_def, ih]
  rw [Multiset.map_coe, h1, Multiset.sum_coe]

theorem multiset_map_sum_le_of_le {α β : Type*} [DecidableEq α]
    (f : α → Multiset β) {I J : Multiset α} (hIJ : I ≤ J) :
    (I.map f).sum ≤ (J.map f).sum := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp hIJ
  rw [Multiset.map_add, Multiset.sum_add]
  exact Multiset.le_add_right _ _

theorem list_sum_card_eq_mul {α : Type*} (c : ℕ) :
    ∀ Ls : List (Multiset α), (∀ V ∈ Ls, V.card = c) → Ls.sum.card = c * Ls.length
  | [], _ => by simp
  | V :: rest, hLs => by
    rw [List.sum_cons, Multiset.card_add, hLs V List.mem_cons_self,
      list_sum_card_eq_mul c rest (fun V' hV' => hLs V' (List.mem_cons_of_mem V hV')),
      List.length_cons]
    ring

theorem finset_val_count_of_mem {α : Type*} [DecidableEq α] (A : Finset α) {x : α}
    (hx : x ∈ A) : A.val.count x = 1 := by
  have hle : A.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp A.nodup x
  have hpos : 0 < A.val.count x := Multiset.count_pos.mpr hx
  omega

theorem finset_val_count_of_notMem {α : Type*} [DecidableEq α] (A : Finset α) {x : α}
    (hx : x ∉ A) : A.val.count x = 0 :=
  Multiset.count_eq_zero.mpr hx

theorem nodup_list_le_finset_val {α : Type*} [DecidableEq α]
    {L : List α} {A : Finset α} (hnd : L.Nodup) (hLA : ∀ x ∈ L, x ∈ A) :
    (L : Multiset α) ≤ A.val := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ L
  · have hc1 : Multiset.count x (L : Multiset α) = 1 := by
      rw [Multiset.coe_count, List.count_eq_one_of_mem hnd hx]
    rw [hc1, finset_val_count_of_mem A (hLA x hx)]
  · have hc0 : Multiset.count x (L : Multiset α) = 0 := by
      rw [Multiset.coe_count, List.count_eq_zero.mpr hx]
    rw [hc0]
    exact Nat.zero_le _

theorem sum_split_toFinset_filter_two {α : Type*} [Fintype α] [DecidableEq α]
    (S : Multiset α) (hcnt : ∀ x : α, S.count x ≤ 2) :
    S.toFinset.val + (Finset.univ.filter (fun x : α => S.count x = 2)).val = S := by
  ext x
  rw [Multiset.count_add]
  by_cases h0 : S.count x = 0
  · have hnot1 : x ∉ S.toFinset := by simp [Multiset.mem_toFinset, ← Multiset.count_pos, h0]
    have hnot2 : x ∉ Finset.univ.filter (fun y : α => S.count y = 2) := by simp [h0]
    rw [finset_val_count_of_notMem _ hnot1, finset_val_count_of_notMem _ hnot2, h0]
  · by_cases h1 : S.count x = 1
    · have hmem1 : x ∈ S.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hnot2 : x ∉ Finset.univ.filter (fun y : α => S.count y = 2) := by simp [h1]
      rw [finset_val_count_of_mem _ hmem1, finset_val_count_of_notMem _ hnot2, h1]
    · have h2 : S.count x = 2 := by have := hcnt x; omega
      have hmem1 : x ∈ S.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      have hmem2 : x ∈ Finset.univ.filter (fun y : α => S.count y = 2) := by simp [h2]
      rw [finset_val_count_of_mem _ hmem1, finset_val_count_of_mem _ hmem2, h2]

theorem coe_cons_count {α : Type*} [DecidableEq α] (a : α) (l : List α) (x : α) :
    (((a :: l : List α) : Multiset α)).count x =
      (if x = a then 1 else 0) + (l : Multiset α).count x := by
  change (a ::ₘ (l : Multiset α)).count x = _
  rw [Multiset.count_cons]
  split_ifs with h
  · simp [h, add_comm]
  · simp

theorem coe_nil_count {α : Type*} [DecidableEq α] (x : α) :
    ((([] : List α) : Multiset α)).count x = 0 := by
  change (0 : Multiset α).count x = 0
  exact Multiset.count_zero x

theorem list_count_replicate_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} {k : ℕ} (ha : k ≤ f a) : ∀ m, (List.replicate k a).count m ≤ f m := by
  intro m
  simp only [List.count_replicate, beq_iff_eq]
  split_ifs with hm
  · subst hm; exact ha
  · exact Nat.zero_le _

theorem list_count_1_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} (ha : 1 ≤ f a) : ∀ m, [a].count m ≤ f m := by
  intro m
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs with hm
  · subst hm; simpa using ha
  · exact Nat.zero_le _

theorem list_count_2_same_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} (ha : 2 ≤ f a) : ∀ m, [a, a].count m ≤ f m := by
  simpa [List.replicate_succ] using list_count_replicate_le (k := 2) ha

theorem list_count_3_same_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} (ha : 3 ≤ f a) : ∀ m, [a, a, a].count m ≤ f m := by
  simpa [List.replicate_succ] using list_count_replicate_le (k := 3) ha

theorem list_count_4_same_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} (ha : 4 ≤ f a) : ∀ m, [a, a, a, a].count m ≤ f m := by
  simpa [List.replicate_succ] using list_count_replicate_le (k := 4) ha

theorem list_count_6_same_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a : α} (ha : 6 ≤ f a) : ∀ m, [a, a, a, a, a, a].count m ≤ f m := by
  simpa [List.replicate_succ] using list_count_replicate_le (k := 6) ha

private theorem list_count_rep2_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b : α} (hab : a ≠ b) {k₁ k₂ : ℕ} (ha : k₁ ≤ f a) (hb : k₂ ≤ f b) :
    ∀ m, (List.replicate k₁ a ++ List.replicate k₂ b).count m ≤ f m := fun m => by
  simp only [List.count_append, List.count_replicate, beq_iff_eq]
  by_cases hma : a = m <;> by_cases hmb : b = m
  · exact absurd (hma.trans hmb.symm) hab
  · subst hma; simpa [hmb] using ha
  · subst hmb; simpa [hma] using hb
  · simp [hma, hmb]

private theorem list_count_rep3_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k₁ : ℕ}
    (ha : k₁ ≤ f a) (hb : 1 ≤ f b) (hc : 1 ≤ f c) :
    ∀ m, (List.replicate k₁ a ++ [b, c]).count m ≤ f m := fun m => by
  simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hma : a = m <;> by_cases hmb : b = m <;> by_cases hmc : c = m
  · exact absurd (hma.trans hmb.symm) hab
  · exact absurd (hma.trans hmb.symm) hab
  · exact absurd (hma.trans hmc.symm) hac
  · subst hma; simpa [hmb, hmc] using ha
  · exact absurd (hmb.trans hmc.symm) hbc
  · subst hmb; simpa [hma, hmc] using hb
  · subst hmc; simpa [hma, hmb] using hc
  · simp [hma, hmb, hmc]

theorem list_count_11_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b : α} (hab : a ≠ b) (ha : 1 ≤ f a) (hb : 1 ≤ f b) :
    ∀ m, [a, b].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep2_le hab ha hb

theorem list_count_21_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b : α} (hab : a ≠ b) (ha : 2 ≤ f a) (hb : 1 ≤ f b) :
    ∀ m, [a, a, b].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep2_le hab ha hb

theorem list_count_31_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b : α} (hab : a ≠ b) (ha : 3 ≤ f a) (hb : 1 ≤ f b) :
    ∀ m, [a, a, a, b].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep2_le hab ha hb

theorem list_count_22_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b : α} (hab : a ≠ b) (ha : 2 ≤ f a) (hb : 2 ≤ f b) :
    ∀ m, [a, a, b, b].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep2_le hab ha hb

theorem list_count_111_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 ≤ f a) (hb : 1 ≤ f b) (hc : 1 ≤ f c) :
    ∀ m, [a, b, c].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep3_le hab hac hbc ha hb hc

theorem list_count_211_le {α : Type*} [DecidableEq α] {f : α → ℕ}
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 2 ≤ f a) (hb : 1 ≤ f b) (hc : 1 ≤ f c) :
    ∀ m, [a, a, b, c].count m ≤ f m := by
  simpa [List.replicate_succ, List.replicate_zero] using list_count_rep3_le hab hac hbc ha hb hc

theorem list_count_append_le {α : Type*} [DecidableEq α] {L₁ L₂ : List α} {f : α → ℕ}
    (h : ∀ m, L₁.count m + L₂.count m ≤ f m) : ∀ m, (L₁ ++ L₂).count m ≤ f m := by
  intro m
  rw [List.count_append]
  exact h m

end MultisetAndListCounting

/-! ## Section 4: `Fin 4` Combinatorial Utilities -/

section Fin4Utils

theorem fin4_cases_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

theorem fin4_exhaust_distinct (x₀ x₁ x₂ x₃ : Fin 4)
    (h : x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) (i : Fin 4) :
    i = x₀ ∨ i = x₁ ∨ i = x₂ ∨ i = x₃ := by
  revert x₀ x₁ x₂ x₃ h i; decide

theorem fin4_list0123_count (i : Fin 4) : [0, 1, 2, 3].count i = 1 := by
  revert i; decide

theorem fin4_count_le_iff (L : List (Fin 4)) (a : Fin 4 → ℕ) :
    (∀ i : Fin 4, L.count i ≤ a i) ↔
      L.count 0 ≤ a 0 ∧ L.count 1 ≤ a 1 ∧ L.count 2 ≤ a 2 ∧ L.count 3 ≤ a 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by
    fin_cases i <;> assumption⟩

theorem fin4_four_sum (x₀ x₁ x₂ x₃ : Fin 4)
    (h : x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) (f : Fin 4 → ℕ) :
    f x₀ + f x₁ + f x₂ + f x₃ = f 0 + f 1 + f 2 + f 3 := by
  rcases fin4_cases_eq x₀ with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases_eq x₁ with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases_eq x₂ with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases_eq x₃ with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl h.1 | exact absurd rfl h.2.1 |
    exact absurd rfl h.2.2.1 | exact absurd rfl h.2.2.2.1 |
    exact absurd rfl h.2.2.2.2.1 | exact absurd rfl h.2.2.2.2.2 | omega

theorem fin4_two_sum {i j : Fin 4} (hij : i ≠ j) (f : Fin 4 → ℕ)
    (hrest : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    f 0 + f 1 + f 2 + f 3 = f i + f j := by
  rcases fin4_cases_eq i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases_eq j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hij |
      (have h0 := hrest 0; have h1 := hrest 1; have h2 := hrest 2; have h3 := hrest 3;
       simp at h0 h1 h2 h3; omega)

theorem fin4_single_sum {x : Fin 4} (f : Fin 4 → ℕ)
    (hrest : ∀ k, k ≠ x → f k = 0) :
    f 0 + f 1 + f 2 + f 3 = f x := by
  have h0 := hrest 0; have h1 := hrest 1; have h2 := hrest 2; have h3 := hrest 3
  rcases fin4_cases_eq x with rfl | rfl | rfl | rfl <;> simp at h0 h1 h2 h3 <;> omega

theorem fin4_count11 (a b m : Fin 4) :
    [a, b].count m = (if m = a then 1 else 0) + (if m = b then 1 else 0) := by
  revert a b m; decide

theorem fin4_count21 (a b m : Fin 4) :
    [a, a, b].count m = (if m = a then 2 else 0) + (if m = b then 1 else 0) := by
  revert a b m; decide

theorem fin4_count111 (a b c m : Fin 4) :
    [a, b, c].count m =
      (if m = a then 1 else 0) + (if m = b then 1 else 0) + (if m = c then 1 else 0) := by
  revert a b c m; decide

theorem fin4_exists_pos_of_sum_ge (f : Fin 4 → ℕ) (h : 1 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ i : Fin 4, 1 ≤ f i := by
  by_contra h0
  have hz : ∀ i : Fin 4, f i = 0 := fun i => by by_contra hi; exact h0 ⟨i, by omega⟩
  have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
  omega

theorem fin4_exists_ge_two_of_sum_ge_five (a : Fin 4 → ℕ) (h : 5 ≤ a 0 + a 1 + a 2 + a 3) :
    ∃ i : Fin 4, 2 ≤ a i := by
  by_contra hlt
  have hle : ∀ i : Fin 4, a i ≤ 1 := fun i => by by_contra hi; exact hlt ⟨i, by omega⟩
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  omega

theorem fin4_exists_ne_pos (f : Fin 4 → ℕ) (x : Fin 4) (h : f x + 1 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ y : Fin 4, y ≠ x ∧ 1 ≤ f y := by
  by_contra hnone
  have hz : ∀ y : Fin 4, y ≠ x → f y = 0 := fun y hy => by by_contra hp; exact hnone ⟨y, hy, by omega⟩
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  rcases fin4_cases_eq x with rfl | rfl | rfl | rfl <;> simp at h0 h1 h2 h3 <;> omega

private theorem fin4_pick2_from3 {f : Fin 4 → ℕ} {x a b c : Fin 4}
    (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (1 ≤ f a ∧ 1 ≤ f b) ∨ (1 ≤ f a ∧ 1 ≤ f c) ∨ (1 ≤ f b ∧ 1 ≤ f c)) :
    ∃ j k : Fin 4, j ≠ x ∧ k ≠ x ∧ j ≠ k ∧ 1 ≤ f j ∧ 1 ≤ f k := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, b, ha, hb, hab, h1, h2⟩
  · exact ⟨a, c, ha, hc, hac, h1, h2⟩
  · exact ⟨b, c, hb, hc, hbc, h1, h2⟩

theorem fin4_exists_two_ne_pos_of_le_one (f : Fin 4 → ℕ) (x : Fin 4)
    (hle : ∀ y : Fin 4, y ≠ x → f y ≤ 1) (hsum : f x + 2 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ j k : Fin 4, j ≠ x ∧ k ≠ x ∧ j ≠ k ∧ 1 ≤ f j ∧ 1 ≤ f k := by
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  rcases fin4_cases_eq x with rfl | rfl | rfl | rfl
  · simp at h1 h2 h3; exact fin4_pick2_from3 (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · simp at h0 h2 h3; exact fin4_pick2_from3 (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · simp at h0 h1 h3; exact fin4_pick2_from3 (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · simp at h0 h1 h2; exact fin4_pick2_from3 (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

theorem fin4_exists_two_distinct_pos_of_le_one (f : Fin 4 → ℕ)
    (hle : ∀ i : Fin 4, f i ≤ 1) (hsum : 2 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ i j : Fin 4, i ≠ j ∧ 1 ≤ f i ∧ 1 ≤ f j := by
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have : (1 ≤ f 0 ∧ 1 ≤ f 1) ∨ (1 ≤ f 0 ∧ 1 ≤ f 2) ∨ (1 ≤ f 0 ∧ 1 ≤ f 3) ∨
      (1 ≤ f 1 ∧ 1 ≤ f 2) ∨ (1 ≤ f 1 ∧ 1 ≤ f 3) ∨ (1 ≤ f 2 ∧ 1 ≤ f 3) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨_, _, by decide, a, b⟩

theorem fin4_exists_three_distinct_pos_of_le_two (f : Fin 4 → ℕ)
    (hle : ∀ i : Fin 4, f i ≤ 2) (hsum : 5 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 1 ≤ f i ∧ 1 ≤ f j ∧ 1 ≤ f k := by
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  by_cases b0 : f 0 = 0
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by omega, by omega, by omega⟩
  · by_cases b1 : f 1 = 0
    · exact ⟨0, 2, 3, by decide, by decide, by decide, by omega, by omega, by omega⟩
    · by_cases b2 : f 2 = 0
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by omega, by omega, by omega⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩

theorem fin4_exists_pair_ge_two_ne_zero (f : Fin 4 → ℕ) (h0 : f 0 = 0)
    (hle : ∀ i : Fin 4, i ≠ 0 → f i ≤ 2)
    (hnot123 : ¬ (1 ≤ f 1 ∧ 1 ≤ f 2 ∧ 1 ≤ f 3))
    (hsum : 4 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ u w : Fin 4, u ≠ w ∧ 2 ≤ f u ∧ 2 ≤ f w := by
  have h1 := hle 1 (by decide); have h2 := hle 2 (by decide); have h3 := hle 3 (by decide)
  have : (2 ≤ f 1 ∧ 2 ≤ f 2) ∨ (2 ≤ f 1 ∧ 2 ≤ f 3) ∨ (2 ≤ f 2 ∧ 2 ≤ f 3) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨_, _, by decide, a, b⟩

theorem fin4_support_trichotomy (b : Fin 4 → ℕ) (hb : 1 ≤ b 0 + b 1 + b 2 + b 3) :
    (∃ i : Fin 4, ∀ j, j ≠ i → b j = 0) ∨
    (∃ i j : Fin 4, i ≠ j ∧ 1 ≤ b i ∧ 1 ≤ b j ∧ ∀ k, k ≠ i → k ≠ j → b k = 0) ∨
    (∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 1 ≤ b i ∧ 1 ≤ b j ∧ 1 ≤ b k) := by
  by_cases h1 : ∃ i : Fin 4, ∀ j, j ≠ i → b j = 0
  · exact Or.inl h1
  · by_cases h3 : ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 1 ≤ b i ∧ 1 ≤ b j ∧ 1 ≤ b k
    · exact Or.inr (Or.inr h3)
    · right; left
      obtain ⟨i, hi⟩ := fin4_exists_pos_of_sum_ge b hb
      obtain ⟨j, hji, hj⟩ : ∃ j : Fin 4, j ≠ i ∧ 1 ≤ b j := by
        by_contra hnone; exact h1 ⟨i, fun j hj => by by_contra hjpos; exact hnone ⟨j, hj, by omega⟩⟩
      refine ⟨i, j, hji.symm, hi, hj, fun k hki hkj => by
        by_contra hk; exact h3 ⟨i, j, k, hji.symm, hki.symm, hkj.symm, hi, hj, by omega⟩⟩

theorem fin4_sub_single_sum (f : Fin 4 → ℕ) (i : Fin 4) {k : ℕ} (hk : k ≤ f i) :
    let f' : Fin 4 → ℕ := fun m => f m - if m = i then k else 0
    f' 0 + f' 1 + f' 2 + f' 3 = f 0 + f 1 + f 2 + f 3 - k := by
  rcases fin4_cases_eq i with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem fin4_pick_two_of_sum_ge_two (f : Fin 4 → ℕ) (h : 2 ≤ f 0 + f 1 + f 2 + f 3) :
    ∃ i₁ i₂ : Fin 4, 1 ≤ f i₁ ∧ 1 ≤ f i₂ ∧ ∀ m, [i₁, i₂].count m ≤ f m := by
  obtain ⟨i₁, hi₁⟩ := fin4_exists_pos_of_sum_ge f (by omega)
  let f' : Fin 4 → ℕ := fun m => f m - if m = i₁ then 1 else 0
  have hf' : 1 ≤ f' 0 + f' 1 + f' 2 + f' 3 := by
    have := fin4_sub_single_sum f i₁ hi₁; dsimp [f'] at *; omega
  obtain ⟨i₂, hi₂⟩ := fin4_exists_pos_of_sum_ge f' hf'
  have hi₂f : 1 ≤ f i₂ := by dsimp [f'] at hi₂; omega
  refine ⟨i₁, i₂, hi₁, hi₂f, fun m => ?_⟩
  simp only [List.count_cons, List.count_nil, beq_iff_eq]; dsimp [f'] at hi₂
  by_cases m1 : i₁ = m <;> by_cases m2 : i₂ = m
  · subst m1 m2; simp at hi₂ ⊢; omega
  · subst m1; simpa [m2] using hi₁
  · subst m2; simpa [m1] using hi₂f
  · simp [m1, m2]

theorem fin4_arbitrary_list_of_sum_ge (a : Fin 4 → ℕ) (k : ℕ)
    (h : k ≤ a 0 + a 1 + a 2 + a 3) :
    ∃ L : List (Fin 4), L.length = k ∧ ∀ i, L.count i ≤ a i := by
  let k0 := min (a 0) k; let k1 := min (a 1) (k - k0)
  let k2 := min (a 2) (k - k0 - k1); let k3 := k - k0 - k1 - k2
  let L : List (Fin 4) :=
    List.replicate k0 0 ++ List.replicate k1 1 ++ List.replicate k2 2 ++ List.replicate k3 3
  refine ⟨L, ?_, fun i => ?_⟩
  · simp only [L, List.length_append, List.length_replicate]; dsimp [k0, k1, k2, k3]; omega
  · fin_cases i <;> (simp [L, List.count_append, List.count_replicate]; dsimp [k0, k1, k2, k3]; omega)

private theorem fin4_pick3_from_zero (a : Fin 4 → ℕ) {x₃ u v w : Fin 4}
    (hd : x₃ ≠ u ∧ x₃ ≠ v ∧ x₃ ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w)
    (hsum : a u + a v + a w = 7) (hpar : ¬ (a u / 2 + a v / 2 + a w / 2 ≥ 3)) :
    ∃ x₀ x₁ x₂ : Fin 4,
      (x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
      1 ≤ a x₀ ∧ 1 ≤ a x₁ ∧ 1 ≤ a x₂ ∧ 3 ≤ a x₀ := by
  have h1 : 1 ≤ a u ∧ 1 ≤ a v ∧ 1 ≤ a w := by omega
  have h3 : 3 ≤ a u ∨ 3 ≤ a v ∨ 3 ≤ a w := by omega
  rcases h3 with hb | hb | hb
  · exact ⟨u, v, w, ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.1.symm, hd.2.2.2.2.2, hd.2.1.symm, hd.2.2.1.symm⟩, h1.1, h1.2.1, h1.2.2, hb⟩
  · exact ⟨v, u, w, ⟨hd.2.2.2.1.symm, hd.2.2.2.2.2, hd.2.1.symm, hd.2.2.2.2.1, hd.1.symm, hd.2.2.1.symm⟩, h1.2.1, h1.1, h1.2.2, hb⟩
  · exact ⟨w, u, v, ⟨hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, hd.2.2.1.symm, hd.2.2.2.1, hd.1.symm, hd.2.1.symm⟩, h1.2.2, h1.1, h1.2.1, hb⟩

theorem fin4_sum_seven_structure (a : Fin 4 → ℕ)
    (h : a 0 + a 1 + a 2 + a 3 = 7)
    (hpar : ¬ (a 0 / 2 + a 1 / 2 + a 2 / 2 + a 3 / 2 ≥ 3)) :
    ∃ x₀ x₁ x₂ x₃ : Fin 4,
      (x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
      1 ≤ a x₀ ∧ 1 ≤ a x₁ ∧ 1 ≤ a x₂ ∧
      ((3 ≤ a x₀ ∧ a x₃ = 0) ∨ 2 ≤ a x₃) := by
  have ha_cases : (1 ≤ a 0 ∧ 1 ≤ a 1 ∧ 1 ≤ a 2 ∧ 1 ≤ a 3) ∨
      (∃ x₃ : Fin 4, a x₃ = 0) := by
    by_cases hp : 1 ≤ a 0 ∧ 1 ≤ a 1 ∧ 1 ≤ a 2 ∧ 1 ≤ a 3
    · exact Or.inl hp
    · right
      have hz : a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 ∨ a 3 = 0 := by omega
      rcases hz with h0 | h1 | h2 | h3 <;> exact ⟨_, by assumption⟩
  rcases ha_cases with ⟨h0, h1, h2, h3⟩ | ⟨x₃, hx₃⟩
  · have hex2 : 2 ≤ a 0 ∨ 2 ≤ a 1 ∨ 2 ≤ a 2 ∨ 2 ≤ a 3 := by omega
    rcases hex2 with hm | hm | hm | hm
    · exact ⟨1, 2, 3, 0, by decide, h1, h2, h3, Or.inr hm⟩
    · exact ⟨0, 2, 3, 1, by decide, h0, h2, h3, Or.inr hm⟩
    · exact ⟨0, 1, 3, 2, by decide, h0, h1, h3, Or.inr hm⟩
    · exact ⟨0, 1, 2, 3, by decide, h0, h1, h2, Or.inr hm⟩
  · rcases fin4_cases_eq x₃ with rfl | rfl | rfl | rfl
    · obtain ⟨x₀, x₁, x₂, hd, hx0, hx1, hx2, hbig⟩ := fin4_pick3_from_zero a (x₃ := 0) (u := 1) (v := 2) (w := 3) (by decide) (by omega) (by simp only [hx₃] at hpar; simpa using hpar); exact ⟨x₀, x₁, x₂, 0, hd, hx0, hx1, hx2, Or.inl ⟨hbig, hx₃⟩⟩
    · obtain ⟨x₀, x₁, x₂, hd, hx0, hx1, hx2, hbig⟩ := fin4_pick3_from_zero a (x₃ := 1) (u := 0) (v := 2) (w := 3) (by decide) (by omega) (by simp only [hx₃] at hpar; simpa using hpar); exact ⟨x₀, x₁, x₂, 1, hd, hx0, hx1, hx2, Or.inl ⟨hbig, hx₃⟩⟩
    · obtain ⟨x₀, x₁, x₂, hd, hx0, hx1, hx2, hbig⟩ := fin4_pick3_from_zero a (x₃ := 2) (u := 0) (v := 1) (w := 3) (by decide) (by omega) (by simp only [hx₃] at hpar; simpa using hpar); exact ⟨x₀, x₁, x₂, 2, hd, hx0, hx1, hx2, Or.inl ⟨hbig, hx₃⟩⟩
    · obtain ⟨x₀, x₁, x₂, hd, hx0, hx1, hx2, hbig⟩ := fin4_pick3_from_zero a (x₃ := 3) (u := 0) (v := 1) (w := 2) (by decide) (by omega) (by simp only [hx₃] at hpar; simpa using hpar); exact ⟨x₀, x₁, x₂, 3, hd, hx0, hx1, hx2, Or.inl ⟨hbig, hx₃⟩⟩

end Fin4Utils

end GaoNonabelian
