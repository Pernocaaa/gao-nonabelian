import GaoNonabelian.MultisetUtils
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Nonabelian Kemperman's Theorem and Short Product-One Subsequences

Proves nonabelian Kemperman (`|A| + |B| - 1 ≤ |A * B|` from a unique product representation),
its iterated list form, and the resulting `≤ h` short product-one extraction bound.
-/

namespace GaoNonabelian

open scoped Pointwise

section Kemperman

variable {G : Type*} [Group G] [DecidableEq G]

/-- `1` has a unique representation as `a * b` with `a ∈ A, b ∈ B` (namely `1 * 1`). -/
def HasUniqueOneRep (A B : Finset G) : Prop :=
  (1 : G) ∈ A ∧ (1 : G) ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1

private theorem mul_subset_of_left_union_right_inter {A B S : Finset G} (y : G)
    (hAB : A * B ⊆ S) :
    (A ∪ A.image (· * y)) * (B ∩ B.image (y⁻¹ * ·)) ⊆ S := by
  intro z hz
  rcases Finset.mem_mul.mp hz with ⟨x, hx, w, hw, rfl⟩
  rcases Finset.mem_inter.mp hw with ⟨hwB, hwImg⟩
  rcases Finset.mem_union.mp hx with hxA | hxImg
  · exact hAB (Finset.mem_mul.mpr ⟨x, hxA, w, hwB, rfl⟩)
  · rcases Finset.mem_image.mp hxImg with ⟨a, haA, rfl⟩
    rcases Finset.mem_image.mp hwImg with ⟨b, hbB, hwb⟩
    have hmul : (a * y) * w = a * b := by
      rw [← hwb]
      group
    rw [hmul]
    exact hAB (Finset.mem_mul.mpr ⟨a, haA, b, hbB, rfl⟩)

private theorem mul_subset_of_left_inter_right_union {A B S : Finset G} (y : G)
    (hAB : A * B ⊆ S) :
    (A ∩ A.image (· * y⁻¹)) * (B ∪ B.image (y * ·)) ⊆ S := by
  intro z hz
  rcases Finset.mem_mul.mp hz with ⟨x, hx, w, hw, rfl⟩
  rcases Finset.mem_inter.mp hx with ⟨hxA, hxImg⟩
  rcases Finset.mem_union.mp hw with hwB | hwImg
  · exact hAB (Finset.mem_mul.mpr ⟨x, hxA, w, hwB, rfl⟩)
  · rcases Finset.mem_image.mp hxImg with ⟨a, haA, hxa⟩
    rcases Finset.mem_image.mp hwImg with ⟨b, hbB, rfl⟩
    have hmul : x * (y * b) = a * b := by
      rw [← hxa]
      group
    rw [hmul]
    exact hAB (Finset.mem_mul.mpr ⟨a, haA, b, hbB, rfl⟩)

private theorem uniqueOneRep_left_union_right_inter {A B : Finset G} {y : G}
    (hyA : y ∈ A) (hyB : y ∈ B) (hy1 : y ≠ 1) (huniq : HasUniqueOneRep A B) :
    HasUniqueOneRep (A ∪ A.image (· * y)) (B ∩ B.image (y⁻¹ * ·)) := by
  rcases huniq with ⟨h1A, h1B, huniq⟩
  refine ⟨Finset.mem_union_left _ h1A, Finset.mem_inter.mpr ⟨h1B, ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨y, hyB, by simp⟩
  · intro x hx w hw hxw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwImg⟩
    rcases Finset.mem_union.mp hx with hxA | hxImg
    · exact huniq x hxA w hwB hxw
    · exfalso
      rcases Finset.mem_image.mp hxImg with ⟨a, haA, rfl⟩
      rcases Finset.mem_image.mp hwImg with ⟨b, hbB, hwb⟩
      have hab : a * b = 1 := by
        calc
          a * b = a * (y * (y⁻¹ * b)) := by group
          _ = (a * y) * w := by rw [hwb]; group
          _ = 1 := hxw
      obtain ⟨ha1, hb1⟩ := huniq a haA b hbB hab
      subst ha1 hb1
      have hw_eq : w = y⁻¹ := by simpa using hwb.symm
      rw [hw_eq] at hwB
      have hyy : y * y⁻¹ = 1 := mul_inv_cancel y
      obtain ⟨hy_eq, _⟩ := huniq y hyA y⁻¹ hwB hyy
      exact hy1 hy_eq

private theorem uniqueOneRep_left_inter_right_union {A B : Finset G} {y : G}
    (hyA : y ∈ A) (hyB : y ∈ B) (hy1 : y ≠ 1) (huniq : HasUniqueOneRep A B) :
    HasUniqueOneRep (A ∩ A.image (· * y⁻¹)) (B ∪ B.image (y * ·)) := by
  rcases huniq with ⟨h1A, h1B, huniq⟩
  refine ⟨Finset.mem_inter.mpr ⟨h1A, ?_⟩, Finset.mem_union_left _ h1B, ?_⟩
  · exact Finset.mem_image.mpr ⟨y, hyA, by simp⟩
  · intro x hx w hw hxw
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxImg⟩
    rcases Finset.mem_union.mp hw with hwB | hwImg
    · exact huniq x hxA w hwB hxw
    · exfalso
      rcases Finset.mem_image.mp hxImg with ⟨a, haA, hxa⟩
      rcases Finset.mem_image.mp hwImg with ⟨b, hbB, rfl⟩
      have hab : a * b = 1 := by
        calc
          a * b = (a * y⁻¹) * (y * b) := by group
          _ = x * (y * b) := by rw [hxa]
          _ = 1 := hxw
      obtain ⟨ha1, hb1⟩ := huniq a haA b hbB hab
      subst ha1 hb1
      have hx_eq : x = y⁻¹ := by simpa using hxa.symm
      rw [hx_eq] at hxA
      have hyy : y⁻¹ * y = 1 := inv_mul_cancel y
      obtain ⟨_, hy_eq⟩ := huniq y⁻¹ hxA y hyB hyy
      exact hy1 hy_eq

private theorem card_right_inter_lt {A B : Finset G} {y : G}
    (hyA : y ∈ A) (hy1 : y ≠ 1) (huniq : HasUniqueOneRep A B) :
    (B ∩ B.image (y⁻¹ * ·)).card < B.card := by
  have hsub : B ∩ B.image (y⁻¹ * ·) ⊆ B := Finset.inter_subset_left
  refine lt_of_le_of_ne (Finset.card_le_card hsub) ?_
  intro hcard
  have heq : B ∩ B.image (y⁻¹ * ·) = B :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hBsub : B ⊆ B.image (y⁻¹ * ·) := by
    intro b hb
    have hb' : b ∈ B ∩ B.image (y⁻¹ * ·) := by rwa [heq]
    exact (Finset.mem_inter.mp hb').2
  have himg_sub : B.image (y * ·) ⊆ B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hbB, rfl⟩
    rcases Finset.mem_image.mp (hBsub hbB) with ⟨b', hb'B, hbb'⟩
    have : y * b = b' := by
      rw [← hbb']
      group
    rwa [this]
  have himg_eq : B.image (y * ·) = B := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ (mul_right_injective y)]
  have h1mem : (1 : G) ∈ B.image (y * ·) := by
    rw [himg_eq]
    exact huniq.2.1
  rcases Finset.mem_image.mp h1mem with ⟨b, hbB, hyb⟩
  exact hy1 (huniq.2.2 y hyA b hbB hyb).1

private theorem card_transform_sum {A B : Finset G} (y : G) :
    ((A ∪ A.image (· * y)).card + (B ∩ B.image (y⁻¹ * ·)).card) +
      ((A ∩ A.image (· * y⁻¹)).card + (B ∪ B.image (y * ·)).card) =
    2 * (A.card + B.card) := by
  have hA_bij : (A ∩ A.image (· * y⁻¹)).image (· * y) = A ∩ A.image (· * y) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨w, ⟨hwA, ⟨u, huA, rfl⟩⟩, rfl⟩
      refine ⟨?_, ⟨u * y⁻¹, hwA, rfl⟩⟩
      simpa using huA
    · rintro ⟨hzA, ⟨w, hwA, rfl⟩⟩
      refine ⟨w, ⟨hwA, ⟨w * y, hzA, by simp⟩⟩, rfl⟩
  have hA_inter : (A ∩ A.image (· * y⁻¹)).card = (A ∩ A.image (· * y)).card := by
    rw [← hA_bij, Finset.card_image_of_injective _ (mul_left_injective y)]
  have hA_sum : (A ∪ A.image (· * y)).card + (A ∩ A.image (· * y⁻¹)).card = 2 * A.card := by
    rw [hA_inter, Finset.card_union_add_card_inter,
      Finset.card_image_of_injective _ (mul_left_injective y)]
    omega
  have hB_bij : (B ∩ B.image (y⁻¹ * ·)).image (y * ·) = B ∩ B.image (y * ·) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨w, ⟨hwB, ⟨u, huB, rfl⟩⟩, rfl⟩
      refine ⟨?_, ⟨y⁻¹ * u, hwB, rfl⟩⟩
      simpa using huB
    · rintro ⟨hzB, ⟨w, hwB, rfl⟩⟩
      refine ⟨w, ⟨hwB, ⟨y * w, hzB, by simp⟩⟩, rfl⟩
  have hB_inter : (B ∩ B.image (y⁻¹ * ·)).card = (B ∩ B.image (y * ·)).card := by
    rw [← hB_bij, Finset.card_image_of_injective _ (mul_right_injective y)]
  have hB_sum : (B ∪ B.image (y * ·)).card + (B ∩ B.image (y⁻¹ * ·)).card = 2 * B.card := by
    rw [hB_inter, Finset.card_union_add_card_inter,
      Finset.card_image_of_injective _ (mul_right_injective y)]
    omega
  omega

/-- Inductive form of nonabelian Kemperman's theorem when `1` has a unique representation
in `A * B ⊆ S`, proved by well-founded lexicographic induction on `(2 * S.card - (A.card + B.card), B.card)`. -/
theorem card_mul_ge_of_uniqueOneRep_ind (S : Finset G) :
    ∀ (A B : Finset G), A * B ⊆ S → HasUniqueOneRep A B → A.card + B.card - 1 ≤ S.card := by
  let r : (Finset G × Finset G) → (Finset G × Finset G) → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·))
      (fun p => (2 * S.card - (p.1.card + p.2.card), p.2.card))
  have hr_wf : WellFounded r :=
    InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  suffices hmain : ∀ p : Finset G × Finset G,
      p.1 * p.2 ⊆ S → HasUniqueOneRep p.1 p.2 → p.1.card + p.2.card - 1 ≤ S.card by
    intro A B hAB huniq
    exact hmain (A, B) hAB huniq
  intro p
  induction p using hr_wf.induction with
  | h p ih =>
    rcases p with ⟨A, B⟩
    intro hAB huniq
    dsimp only at hAB huniq ih ⊢
    have hAS : A ⊆ S := by
      intro a ha
      exact hAB (Finset.mem_mul.mpr ⟨a, ha, 1, huniq.2.1, mul_one a⟩)
    have hBS : B ⊆ S := by
      intro b hb
      exact hAB (Finset.mem_mul.mpr ⟨1, huniq.1, b, hb, one_mul b⟩)
    have hAB_le : A.card + B.card ≤ 2 * S.card := by
      have := Finset.card_le_card hAS
      have := Finset.card_le_card hBS
      omega
    by_cases hne : ((A ∩ B).erase 1).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rcases Finset.mem_erase.mp hy with ⟨hy1, hyAB⟩
      rcases Finset.mem_inter.mp hyAB with ⟨hyA, hyB⟩
      let A' := A ∪ A.image (· * y)
      let B' := B ∩ B.image (y⁻¹ * ·)
      let A'' := A ∩ A.image (· * y⁻¹)
      let B'' := B ∪ B.image (y * ·)
      have hAB' : A' * B' ⊆ S := mul_subset_of_left_union_right_inter y hAB
      have hAB'' : A'' * B'' ⊆ S := mul_subset_of_left_inter_right_union y hAB
      have huniq' : HasUniqueOneRep A' B' :=
        uniqueOneRep_left_union_right_inter hyA hyB hy1 huniq
      have huniq'' : HasUniqueOneRep A'' B'' :=
        uniqueOneRep_left_inter_right_union hyA hyB hy1 huniq
      have hB'lt : B'.card < B.card := card_right_inter_lt hyA hy1 huniq
      have hsum : (A'.card + B'.card) + (A''.card + B''.card) = 2 * (A.card + B.card) :=
        card_transform_sum y
      have hA'S : A' ⊆ S := fun a ha =>
        hAB' (Finset.mem_mul.mpr ⟨a, ha, 1, huniq'.2.1, mul_one a⟩)
      have hB'S : B' ⊆ S := fun b hb =>
        hAB' (Finset.mem_mul.mpr ⟨1, huniq'.1, b, hb, one_mul b⟩)
      have hAB'_le : A'.card + B'.card ≤ 2 * S.card := by
        have := Finset.card_le_card hA'S
        have := Finset.card_le_card hB'S
        omega
      have hA''S : A'' ⊆ S := fun a ha =>
        hAB'' (Finset.mem_mul.mpr ⟨a, ha, 1, huniq''.2.1, mul_one a⟩)
      have hB''S : B'' ⊆ S := fun b hb =>
        hAB'' (Finset.mem_mul.mpr ⟨1, huniq''.1, b, hb, one_mul b⟩)
      have hAB''_le : A''.card + B''.card ≤ 2 * S.card := by
        have := Finset.card_le_card hA''S
        have := Finset.card_le_card hB''S
        omega
      rcases lt_trichotomy (A.card + B.card) (A'.card + B'.card) with hlt | heq | hgt
      · have hlex : r (A', B') (A, B) := by
          change Prod.Lex (· < ·) (· < ·)
            (2 * S.card - (A'.card + B'.card), B'.card)
            (2 * S.card - (A.card + B.card), B.card)
          exact Prod.Lex.left _ _ (by omega)
        have hih := ih (A', B') hlex hAB' huniq'
        dsimp only at hih
        omega
      · have hlex : r (A', B') (A, B) := by
          change Prod.Lex (· < ·) (· < ·)
            (2 * S.card - (A'.card + B'.card), B'.card)
            (2 * S.card - (A.card + B.card), B.card)
          have heq' : 2 * S.card - (A'.card + B'.card) = 2 * S.card - (A.card + B.card) := by
            omega
          rw [heq']
          exact Prod.Lex.right _ hB'lt
        have hih := ih (A', B') hlex hAB' huniq'
        dsimp only at hih
        omega
      · have hlt'' : A.card + B.card < A''.card + B''.card := by omega
        have hlex : r (A'', B'') (A, B) := by
          change Prod.Lex (· < ·) (· < ·)
            (2 * S.card - (A''.card + B''.card), B''.card)
            (2 * S.card - (A.card + B.card), B.card)
          exact Prod.Lex.left _ _ (by omega)
        have hih := ih (A'', B'') hlex hAB'' huniq''
        dsimp only at hih
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hinter : A ∩ B = {1} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hx1
          have : x ∈ (A ∩ B).erase 1 := Finset.mem_erase.mpr ⟨hx1, Finset.mem_inter.mpr hx⟩
          rw [hne] at this
          simp at this
        · rintro rfl
          exact ⟨huniq.1, huniq.2.1⟩
      have hunion_le : (A ∪ B).card ≤ S.card :=
        Finset.card_le_card (Finset.union_subset hAS hBS)
      have hcard_eq := Finset.card_union_add_card_inter A B
      rw [hinter, Finset.card_singleton] at hcard_eq
      omega

/-- **Nonabelian Kemperman's Theorem (1956)**:
For ANY group `G` and finite subsets `A, B ⊆ G`, if `a₀ * b₀` has a unique representation
in `A * B` (with `a₀ ∈ A, b₀ ∈ B`), then `|A| + |B| - 1 ≤ |A * B|`. -/
theorem kemperman_nonabelian (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀) :
    A.card + B.card - 1 ≤ (A * B).card := by
  let A₀ : Finset G := A.image (a₀⁻¹ * ·)
  let B₀ : Finset G := B.image (· * b₀⁻¹)
  let S : Finset G := (A * B).image (fun x => a₀⁻¹ * x * b₀⁻¹)
  have hsub : A₀ * B₀ ⊆ S := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, w, hw, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨a * b, Finset.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    group
  have huniq₀ : HasUniqueOneRep A₀ B₀ := by
    refine ⟨Finset.mem_image.mpr ⟨a₀, ha₀, by simp⟩,
      Finset.mem_image.mpr ⟨b₀, hb₀, by simp⟩, ?_⟩
    intro x hx w hw hxw
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    have hab : a * b = a₀ * b₀ := by
      calc
        a * b = a₀ * ((a₀⁻¹ * a) * (b * b₀⁻¹)) * b₀ := by group
        _ = a₀ * 1 * b₀ := by rw [hxw]
        _ = a₀ * b₀ := by group
    obtain ⟨rfl, rfl⟩ := huniq a ha b hb hab
    simp
  have haux := card_mul_ge_of_uniqueOneRep_ind S A₀ B₀ hsub huniq₀
  have hA₀ : A₀.card = A.card := Finset.card_image_of_injective A (mul_right_injective a₀⁻¹)
  have hB₀ : B₀.card = B.card := Finset.card_image_of_injective B (mul_left_injective b₀⁻¹)
  have hS : S.card ≤ (A * B).card := Finset.card_image_le
  omega

/-- **Iterated Nonabelian Kemperman's Theorem**:
Given a list `Bs` of finite subsets of `G`, each containing `1`, if the only list `xs`
with `xs[i] ∈ Bs[i]` and `xs.prod = 1` is `xs = [1, ..., 1]`, then
`1 + ∑ B ∈ Bs, (|B| - 1) ≤ |∏ B ∈ Bs, B|`. -/
theorem kemperman_list_prod :
    ∀ (Bs : List (Finset G)),
      (∀ B ∈ Bs, (1 : G) ∈ B) →
      (∀ xs : List G, List.Forall₂ (· ∈ ·) xs Bs → xs.prod = 1 → ∀ x ∈ xs, x = 1) →
      1 + (Bs.map (fun B => B.card - 1)).sum ≤ Bs.prod.card
  | [], _, _ => by simp
  | B :: rest, h1, huniq => by
    have h1B : (1 : G) ∈ B := h1 B List.mem_cons_self
    have h1rest : ∀ C ∈ rest, (1 : G) ∈ C := fun C hC => h1 C (List.mem_cons_of_mem B hC)
    have huniq_rest : ∀ xs : List G, List.Forall₂ (· ∈ ·) xs rest → xs.prod = 1 →
        ∀ x ∈ xs, x = 1 := by
      intro xs hxs hprod x hx
      have hxs' : List.Forall₂ (· ∈ ·) (1 :: xs) (B :: rest) :=
        List.Forall₂.cons h1B hxs
      have hprod' : (1 :: xs).prod = 1 := by simp [hprod]
      exact huniq (1 :: xs) hxs' hprod' x (List.mem_cons_of_mem 1 hx)
    have ih := kemperman_list_prod rest h1rest huniq_rest
    have h1prod : (1 : G) ∈ rest.prod := by
      clear huniq ih huniq_rest h1B h1
      induction rest with
      | nil => simp
      | cons C rest' ih' =>
        simp only [List.prod_cons]
        exact Finset.mem_mul.mpr ⟨1, h1rest C List.mem_cons_self, 1,
          ih' (fun D hD => h1rest D (List.mem_cons_of_mem C hD)), mul_one 1⟩
    have hmem_prod : ∀ {Cs : List (Finset G)} {p : G}, p ∈ Cs.prod →
        ∃ xs : List G, List.Forall₂ (· ∈ ·) xs Cs ∧ xs.prod = p := by
      intro Cs
      induction Cs with
      | nil =>
        intro p hp
        rw [List.prod_nil, Finset.mem_one] at hp
        exact ⟨[], List.Forall₂.nil, hp.symm⟩
      | cons C Cs' ihC =>
        intro p hp
        simp only [List.prod_cons] at hp
        rcases Finset.mem_mul.mp hp with ⟨c, hc, q, hq, rfl⟩
        obtain ⟨xs, hxs, rfl⟩ := ihC hq
        exact ⟨c :: xs, List.Forall₂.cons hc hxs, rfl⟩
    have huniq_step : ∀ a ∈ B, ∀ p ∈ rest.prod, a * p = 1 * 1 → a = 1 ∧ p = 1 := by
      intro a ha p hp hap
      obtain ⟨xs, hxs, rfl⟩ := hmem_prod hp
      have hxs' : List.Forall₂ (· ∈ ·) (a :: xs) (B :: rest) :=
        List.Forall₂.cons ha hxs
      have hprod' : (a :: xs).prod = 1 := by simpa using hap
      have hall := huniq (a :: xs) hxs' hprod'
      have ha1 : a = 1 := hall a List.mem_cons_self
      have hxs1 : ∀ x ∈ xs, x = 1 := fun x hx => hall x (List.mem_cons_of_mem a hx)
      have hxs_prod1 : xs.prod = 1 := List.prod_eq_one hxs1
      exact ⟨ha1, hxs_prod1⟩
    have hkemp := kemperman_nonabelian B rest.prod h1B h1prod huniq_step
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨1, h1B⟩
    have hprod_pos : 1 ≤ rest.prod.card := Finset.card_pos.mpr ⟨1, h1prod⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    omega

end Kemperman

section MultisetPartition

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Partition a multiset `R` with maximum multiplicity at most `h` into `h` finite subsets
(layers `i = 0, ..., h - 1`). -/
def multisetLayers (R : Multiset G) (h : ℕ) : List (Finset G) :=
  List.ofFn fun i : Fin h => R.toFinset.filter fun g => i.val < R.count g

omit [Group G] [Fintype G] in
theorem multisetLayers_length (R : Multiset G) (h : ℕ) :
    (multisetLayers R h).length = h := by
  simp [multisetLayers]

omit [Group G] [Fintype G] in
theorem multisetLayers_sum (R : Multiset G) (h : ℕ) (hmax : ∀ g : G, R.count g ≤ h) :
    ((multisetLayers R h).map Finset.val).sum = R := by
  ext g
  have hcount : ∀ (n : ℕ) (f : Fin n → Finset G),
      (((List.ofFn f).map Finset.val).sum).count g =
        (Finset.univ.filter fun i : Fin n => g ∈ f i).card := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.map_cons, List.sum_cons, Multiset.count_add, ih]
      have hhead : (f 0).val.count g = if g ∈ f 0 then 1 else 0 := by
        by_cases hg : g ∈ f 0
        · simp [hg, Multiset.count_eq_one_of_mem (f 0).nodup]
        · simp [hg]
      rw [hhead, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  dsimp [multisetLayers]
  rw [hcount]
  have hset : (Finset.univ.filter fun i : Fin h =>
      g ∈ R.toFinset.filter fun x => i.val < R.count x) =
      Finset.univ.filter fun i : Fin h => i.val < R.count g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    constructor
    · rintro ⟨_, hi⟩; exact hi
    · intro hi
      refine ⟨?_, hi⟩
      rw [← Multiset.count_pos]
      omega
  rw [hset]
  have hfin : (Finset.univ.filter fun i : Fin h => i.val < R.count g).card = R.count g := by
    have hlt : R.count g ≤ h := hmax g
    have heq : (Finset.univ.filter fun i : Fin h => i.val < R.count g) =
        (Finset.range (R.count g)).attach.map
          ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hlt⟩, by
            rintro ⟨a, ha⟩ ⟨b, hb⟩ h
            simp only [Fin.mk.injEq] at h
            exact Subtype.ext h⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi
        exact ⟨i.val, hi, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  exact hfin

omit [Group G] [Fintype G] in
theorem mem_multisetLayers_subset {R : Multiset G} {h : ℕ} {A : Finset G}
    (hA : A ∈ multisetLayers R h) : A.val ≤ R := by
  dsimp [multisetLayers] at hA
  rw [List.mem_ofFn] at hA
  rcases hA with ⟨i, rfl⟩
  rw [Multiset.le_iff_count]
  intro g
  by_cases hg : g ∈ R.toFinset.filter fun x => i.val < R.count x
  · have hcnt : (R.toFinset.filter fun x => i.val < R.count x).val.count g = 1 := by
      simpa using Multiset.count_eq_one_of_mem (R.toFinset.filter fun x => i.val < R.count x).nodup hg
    rw [hcnt]
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hg
    omega
  · have hcnt : (R.toFinset.filter fun x => i.val < R.count x).val.count g = 0 := by
      simpa [Multiset.count_eq_zero] using hg
    rw [hcnt]
    exact Nat.zero_le _

/-- **Short Product-One Corollary of Nonabelian Kemperman**:
If `R : Multiset G` has `1 ∉ R`, maximum multiplicity at most `h`, and `|G| ≤ R.card`,
then `R` contains a nonempty product-one submultiset `V` of cardinality at most `h`. -/
theorem exists_short_productOne_of_max_count (R : Multiset G) (h : ℕ)
    (h1 : (1 : G) ∉ R) (hmax : ∀ g : G, R.count g ≤ h) (hcard : Fintype.card G ≤ R.card) :
    ∃ V ≤ R, V ≠ 0 ∧ V.card ≤ h ∧ IsProductOne V := by
  let As := multisetLayers R h
  let Bs := As.map (insert 1)
  have h1Bs : ∀ B ∈ Bs, (1 : G) ∈ B := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨A, _, rfl⟩
    exact Finset.mem_insert_self 1 A
  have hsum_card : (Bs.map (fun B => B.card - 1)).sum = R.card := by
    have hmap : Bs.map (fun B => B.card - 1) = As.map Finset.card := by
      dsimp [Bs]
      rw [List.map_map]
      apply List.map_congr_left
      intro A hA
      have h1A : (1 : G) ∉ A := by
        intro hmem
        apply h1
        exact Multiset.mem_of_le (mem_multisetLayers_subset hA) hmem
      simp [Finset.card_insert_of_notMem h1A]
    rw [hmap]
    have hsumR := congrArg Multiset.card (multisetLayers_sum R h hmax)
    have hcard_sum : ∀ Ls : List (Finset G), (Ls.map Finset.val).sum.card = (Ls.map Finset.card).sum := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons L rest ihL => simp [ihL]
    rw [← hcard_sum As]
    exact hsumR
  have hprod_le : Bs.prod.card ≤ Fintype.card G :=
    Finset.card_le_univ Bs.prod
  have hnot_uniq : ¬ ∀ xs : List G, List.Forall₂ (· ∈ ·) xs Bs → xs.prod = 1 →
      ∀ x ∈ xs, x = 1 := by
    intro huniq
    have hk := kemperman_list_prod Bs h1Bs huniq
    rw [hsum_card] at hk
    omega
  push Not at hnot_uniq
  rcases hnot_uniq with ⟨xs, hxs, hprod, x₀, hx₀mem, hx₀ne⟩
  let V : Multiset G := ((xs.filter (· ≠ 1) : List G) : Multiset G)
  have hxs_le : ((xs.filter (· ≠ 1) : List G) : Multiset G) ≤ R := by
    have hsub : ∀ {L : List G} {Cs : List (Finset G)},
        List.Forall₂ (· ∈ ·) L (Cs.map (insert 1)) →
        (∀ C ∈ Cs, C.val ≤ R) →
        ((L.filter (· ≠ 1) : List G) : Multiset G) ≤ (Cs.map Finset.val).sum := by
      intro L
      induction L with
      | nil =>
        intro Cs _ _
        simp
      | cons a rest ihL =>
        intro Cs hForall hCs
        cases Cs with
        | nil => simp at hForall
        | cons C Cs' =>
          simp only [List.map_cons, List.forall₂_cons] at hForall
          rcases hForall with ⟨haC, hrest⟩
          have ih := ihL hrest (fun D hD => hCs D (List.mem_cons_of_mem C hD))
          simp only [List.map_cons, List.sum_cons]
          by_cases ha1 : a = 1
          · subst ha1
            simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons_of_neg,
              Bool.false_eq_true, not_false_eq_true]
            exact ih.trans (Multiset.le_add_left _ _)
          · simp only [ne_eq, ha1, not_false_eq_true, decide_true, List.filter_cons_of_pos]
            have haC' : a ∈ C := by simpa [Finset.mem_insert, ha1] using haC
            have hsingleton : ({a} : Multiset G) ≤ C.val := Multiset.singleton_le.mpr haC'
            rw [← Multiset.cons_coe, ← Multiset.singleton_add]
            exact add_le_add hsingleton ih
    have h1' := hsub hxs (fun A hA => mem_multisetLayers_subset hA)
    rwa [multisetLayers_sum R h hmax] at h1'
  have hVne : V ≠ 0 := by
    intro h0
    have hx₀in : x₀ ∈ xs.filter (· ≠ 1) := List.mem_filter.mpr ⟨hx₀mem, by simpa using hx₀ne⟩
    have : x₀ ∈ V := Multiset.mem_coe.mpr hx₀in
    rw [h0] at this
    simp at this
  have hVcard : V.card ≤ h := by
    have h1' : V.card ≤ xs.length := by
      dsimp [V]
      exact List.length_filter_le _ _
    have h2' : xs.length = Bs.length := hxs.length_eq
    have h3' : Bs.length = h := by
      dsimp [Bs, As]
      rw [List.length_map, multisetLayers_length]
    omega
  have hVprod : IsProductOne V := by
    exact isProductOne_filter_ne_one.mpr ⟨xs, rfl, hprod⟩
  exact ⟨V, hxs_le, hVne, hVcard, hVprod⟩

end MultisetPartition

end GaoNonabelian
