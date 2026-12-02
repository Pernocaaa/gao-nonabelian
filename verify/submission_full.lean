import GaoNonabelian

namespace FullSpec

open scoped Pointwise
open GaoNonabelian

theorem exists_len_productOne_iff_forall_pow_eq_one {G : Type*} [Group G] [Fintype G] {k : ℕ} :
    (∃ m : ℕ, ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S) ↔
      ∀ g : G, g ^ k = 1 :=
  GaoNonabelian.exists_len_productOne_iff_forall_pow_eq_one

theorem harborthConst_card_eq_sPrimeConst (G : Type*) [Group G] [Fintype G] :
    harborthConst (Fintype.card G) G = sPrimeConst G :=
  GaoNonabelian.harborthConst_card_eq_sPrimeConst G

theorem harborthConst_ge (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : ∀ g : G, g ^ k = 1) :
    k + smallDavenport G ≤ harborthConst k G :=
  GaoNonabelian.harborthConst_ge G hk_pos hk

theorem kemperman_nonabelian {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀) :
    A.card + B.card - 1 ≤ (A * B).card :=
  GaoNonabelian.kemperman_nonabelian A B ha₀ hb₀ huniq

theorem kemperman_list_prod {G : Type*} [Group G] [DecidableEq G] :
    ∀ (Bs : List (Finset G)),
      (∀ B ∈ Bs, (1 : G) ∈ B) →
      (∀ xs : List G, List.Forall₂ (· ∈ ·) xs Bs → xs.prod = 1 → ∀ x ∈ xs, x = 1) →
      1 + (Bs.map (fun B => B.card - 1)).sum ≤ Bs.prod.card :=
  GaoNonabelian.kemperman_list_prod

theorem devos_lemma {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Multiset G}
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, S.count g ≤ S.count 1) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.devos_lemma hcard hmax

theorem central_majority_gao {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {z : G} (hz : z ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ g : G, S.count g ≤ S.count z) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.central_majority_gao hz hcard hmax

theorem gao_theorem_abelian (G : Type*) [CommGroup G] [Fintype G] :
    sPrimeConst G = sConst G + Fintype.card G - 1 :=
  GaoNonabelian.gao_theorem_abelian G

theorem center_quotient_multiplicity_gao {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Multiset G} {g : G} {k₀ : ℕ}
    (hk₀_pos : 0 < k₀) (hk₀_dvd : k₀ ∣ Fintype.card G)
    (hk₀_center : g ^ k₀ ∈ Subgroup.center G)
    (hcard : S.card = sConst G + Fintype.card G - 1)
    (hcount : Fintype.card G + smallDavenport G - Fintype.card G / k₀ ≤ S.count g) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.center_quotient_multiplicity_gao hk₀_pos hk₀_dvd hk₀_center hcard hcount

theorem gao_iff_coset_productOne_in_prod_zmod {G : Type*} [Group G] [Fintype G]
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1) :
    HasLenProductOneSubseq (Fintype.card G) S ↔
      HasNonemptyProductOneSubseq
        (S.map (fun g => (g, Multiplicative.ofAdd (1 : ZMod (Fintype.card G))))) :=
  GaoNonabelian.gao_iff_coset_productOne_in_prod_zmod hcard

theorem card_distinctProdSet_pred_ge {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (hpos : 1 ≤ A.card) (hnot : ¬ IsD3Triple A) :
    A.card ≤ (distinctProdSet (A.card - 1) A).card :=
  GaoNonabelian.card_distinctProdSet_pred_ge A hpos hnot

theorem card_distinctProdSet_pred_ge_sub_one {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (hpos : 1 ≤ A.card) :
    A.card - 1 ≤ (distinctProdSet (A.card - 1) A).card :=
  GaoNonabelian.card_distinctProdSet_pred_ge_sub_one A hpos

theorem card_distinctProdSet_ge_of_four_le {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) {m : ℕ} (hm4 : 4 ≤ m) (hmA : m ≤ A.card) :
    m ≤ (distinctProdSet (m - 1) A).card :=
  GaoNonabelian.card_distinctProdSet_ge_of_four_le A hm4 hmA

theorem gao_of_max_count_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 2) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_two S hlen hcnt

theorem freiman_three_halves_nonabelian {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hpos : 0 < A.card) (hcard : B.card = A.card)
    (hlt : 2 * ((A ×ˢ B).image (fun q => q.1 * q.2)).card < 3 * A.card) :
    ∃ (H : Subgroup G) (a₀ b₀ : G),
      letI := Classical.decPred (· ∈ H)
      (∀ a ∈ A, a ∈ (Finset.univ.filter (· ∈ H)).image (a₀ * ·)) ∧
      (∀ b ∈ B, b ∈ (Finset.univ.filter (· ∈ H)).image (· * b₀)) ∧
      (Finset.univ.filter (· ∈ H)).card = ((A ×ˢ B).image (fun q => q.1 * q.2)).card :=
  GaoNonabelian.freiman_three_halves_nonabelian A B hpos hcard hlt

theorem gao_of_max_count_le_three_of_card_three_le_d {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt hA3

theorem gao_of_max_count_le_three_of_card_le_two_mul_d_add_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hle : Fintype.card G ≤ 2 * smallDavenport G + 2) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_three_of_card_le_two_mul_d_add_two S hlen hcnt hle

theorem gao_of_max_count_le_three_of_card_three_le_add_slack {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3) {t : ℕ}
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G + t)
    (hd : 2 * t + 3 ≤ smallDavenport G) (hn : 17 * t + 9 ≤ Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_three_of_card_three_le_add_slack S hlen hcnt hA3 hd hn

theorem gao_of_max_count_le_three_of_subset_index_two_coset {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : 2 * (Finset.univ.filter (· ∈ H)).card = Fintype.card G)
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hcoset : (∀ x ∈ S, x ∈ H) ∨ (∀ x ∈ S, x ∉ H)) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_three_of_subset_index_two_coset H hH S hlen hcnt hcoset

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
      ¬ (∀ p ∈ P₁, ∀ q ∈ Q₁, p * q = p₀ * q₀ → p = p₀ ∧ q = q₀) :=
  GaoNonabelian.prod_layers_collapse_of_not_hasLenProductOne_max_count_le_three S hlen hcnt hnone

theorem ordered_productOne_of_aug_prod_zero {p : ℕ} {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fact p.Prime] {L : List G}
    (h0 : (L.map (GroupAlg.aug (p := p))).prod = 0) :
    ∃ M, M.Sublist L ∧ M ≠ [] ∧ M.prod = 1 :=
  GaoNonabelian.ordered_productOne_of_aug_prod_zero h0

theorem augNilpotent_index_p_step {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [hp : Fact p.Prime] (N : Subgroup G) [N.Normal] [Fintype N]
    (x : G) (hx_not : x ∉ N)
    (hcard_mul : Fintype.card G = p * Fintype.card N)
    (hN : AugNilpotent p N (sConst N))
    (hcomm : ∀ n : N, InSubgroupAugPow p N 2 (GroupAlg.aug (p := p) (x * (n : G) * x⁻¹ * (n : G)⁻¹)))
    (hpow : InSubgroupAugPow p N p (GroupAlg.aug (p := p) (x ^ p))) :
    smallDavenport G = smallDavenport N + p - 1 ∧
      AugNilpotent p G (sConst N + p - 1) ∧
      AugNilpotent p G (sConst G) :=
  GaoNonabelian.augNilpotent_index_p_step N x hx_not hcard_mul hN hcomm hpow

theorem gao_theorem_fin_pi_zmod_pow {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (e : Fin r → ℕ) :
    sPrimeConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) =
      sConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) +
        Fintype.card (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) - 1 :=
  GaoNonabelian.gao_theorem_fin_pi_zmod_pow r e

theorem gao_theorem_genDihedral_twoGroup {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {e : ℕ} (hcard : Fintype.card A = 2 ^ e)
    (hA : AugNilpotent 2 (Multiplicative A) (sConst (Multiplicative A))) :
    sPrimeConst (GenDihedral A) = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1 :=
  GaoNonabelian.gao_theorem_genDihedral_twoGroup hcard hA

theorem gao_theorem_extraspecial2Plus (k : ℕ) :
    sPrimeConst (Extraspecial2Plus k) =
      sConst (Extraspecial2Plus k) + Fintype.card (Extraspecial2Plus k) - 1 :=
  GaoNonabelian.gao_theorem_extraspecial2Plus k

theorem gao_theorem_extraspecial2Minus (k : ℕ) :
    sPrimeConst (Extraspecial2Minus k) =
      sConst (Extraspecial2Minus k) + Fintype.card (Extraspecial2Minus k) - 1 :=
  GaoNonabelian.gao_theorem_extraspecial2Minus k

theorem gao_theorem_modularPGroup (p m : ℕ) [Fact p.Prime] :
    sPrimeConst (ModularPGroup p m) =
      sConst (ModularPGroup p m) + Fintype.card (ModularPGroup p m) - 1 :=
  GaoNonabelian.gao_theorem_modularPGroup p m

theorem augNilpotent_of_isJenningsSeries {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [hp : Fact p.Prime] (F : ℕ → Subgroup G) (hF : IsJenningsSeries p G F)
    (r : ℕ) (hbot : F (r + 1) = ⊥) (e : ℕ → ℕ)
    (hcard : ∀ d ∈ Finset.Icc 1 r, Nat.card ↥(F d) = Nat.card ↥(F (d + 1)) * p ^ (e d)) :
    AugNilpotent p G (1 + (p - 1) * ∑ d ∈ Finset.Icc 1 r, d * e d) :=
  GaoNonabelian.augNilpotent_of_isJenningsSeries F hF r hbot e hcard

theorem sPrimeConst_le_of_isJenningsSeries {p : ℕ} {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [hp : Fact p.Prime] (F : ℕ → Subgroup G) (hF : IsJenningsSeries p G F)
    (r : ℕ) (hbot : F (r + 1) = ⊥) (e : ℕ → ℕ) {n : ℕ}
    (hGcard : Fintype.card G = p ^ n)
    (hle : 1 + (p - 1) * ∑ d ∈ Finset.Icc 1 r, d * e d ≤ Fintype.card G)
    (hcard : ∀ d ∈ Finset.Icc 1 r, Nat.card ↥(F d) = Nat.card ↥(F (d + 1)) * p ^ (e d)) :
    sPrimeConst G ≤ Fintype.card G + (p - 1) * ∑ d ∈ Finset.Icc 1 r, d * e d :=
  GaoNonabelian.sPrimeConst_le_of_isJenningsSeries F hF r hbot e hGcard hle hcard

theorem augNilpotent_heisenbergPGroup (p : ℕ) [hp : Fact p.Prime] :
    AugNilpotent p (HeisenbergPGroup p) (4 * p - 3) :=
  GaoNonabelian.augNilpotent_heisenbergPGroup p

theorem not_augNilpotent_heisenbergPGroup_pred (p : ℕ) [hp : Fact p.Prime] :
    ¬ AugNilpotent p (HeisenbergPGroup p) (4 * p - 4) :=
  GaoNonabelian.not_augNilpotent_heisenbergPGroup_pred p

theorem smallDavenport_genDihedral (A : Type*) [AddCommGroup A] [Fintype A] :
    smallDavenport (GenDihedral A) = smallDavenport (Multiplicative A) + 1 :=
  GaoNonabelian.smallDavenport_genDihedral A

theorem gao_genDihedral_two_torsion_majority {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {S : Multiset (GenDihedral A)} {a : A} (ha : a + a = 0)
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hmax : ∀ g : GenDihedral A, S.count g ≤ S.count (GenDihedral.r a)) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S :=
  GaoNonabelian.gao_genDihedral_two_torsion_majority ha hcard hmax

theorem gao_genDihedral_le_two_reflections {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (S : Multiset (GenDihedral A))
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hrefl : (S.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)).card ≤ 2) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S :=
  GaoNonabelian.gao_genDihedral_le_two_reflections S hcard hrefl

theorem gao_genDihedral_le_two_rotations {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (hm2 : 2 ≤ Fintype.card A) (S : Multiset (GenDihedral A))
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hrot : (S.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)).card ≤ 2) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S :=
  GaoNonabelian.gao_genDihedral_le_two_rotations hm2 S hcard hrot

theorem smallDavenport_dihedral (n : ℕ) [NeZero n] :
    smallDavenport (DihedralGroup n) = n :=
  GaoNonabelian.smallDavenport_dihedral n

theorem gao_theorem_dihedral_three :
    sPrimeConst (DihedralGroup 3) =
      sConst (DihedralGroup 3) + Fintype.card (DihedralGroup 3) - 1 :=
  GaoNonabelian.gao_theorem_dihedral_three

theorem gao_of_max_count_le_three_dihedral (n : ℕ) [NeZero n] [DecidableEq (DihedralGroup n)]
    (S : Multiset (DihedralGroup n))
    (hlen : S.card = sConst (DihedralGroup n) + Fintype.card (DihedralGroup n) - 1)
    (hmax3 : ∀ g : DihedralGroup n, S.count g ≤ 3) :
    HasLenProductOneSubseq (Fintype.card (DihedralGroup n)) S :=
  GaoNonabelian.gao_of_max_count_le_three_dihedral n S hlen hmax3

theorem smallDavenport_A4 : smallDavenport A4 = 4 :=
  GaoNonabelian.smallDavenport_A4

theorem s6_A4 : ∀ S : Multiset A4, S.card = 10 → HasLenProductOneSubseq 6 S :=
  GaoNonabelian.s6_A4

theorem harborthConst_six_A4 : harborthConst 6 A4 = 10 :=
  GaoNonabelian.harborthConst_six_A4

theorem sPrimeConst_A4 : sPrimeConst A4 = 16 :=
  GaoNonabelian.sPrimeConst_A4

theorem gao_theorem_A4 : sPrimeConst A4 = sConst A4 + Fintype.card A4 - 1 :=
  GaoNonabelian.gao_theorem_A4

theorem gao_of_max_count_le_three_of_mem_center_of_involution_bound {G : Type*} [Group G]
    [Fintype G] [DecidableEq G]
    (hinv_bound : Fintype.card G ≤ 2 * smallDavenport G + (involutionFinset G).card)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_max_count_le_three_of_mem_center_of_involution_bound hinv_bound hcard hmax hcenter

theorem gao_of_pair_free_exponent_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hexp : ∀ x : G, x ^ 3 = 1)
    (hd_large : Fintype.card G ≤ 3 * smallDavenport G + 1)
    (hmod : Fintype.card G % 3 ≠ 2)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_of_pair_free_exponent_three hexp hd_large hmod hcard hmax hcenter

theorem gao_of_harborthConst_le {G : Type*} [Group G] [Fintype G]
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Fintype.card G)
    (hk_pow : ∀ g : G, g ^ k = 1)
    (hsk : harborthConst k G ≤ k + smallDavenport G) :
    SatisfiesGao G :=
  GaoNonabelian.gao_of_harborthConst_le hk_pos hk_dvd hk_pow hsk

theorem gao_of_normal_quotient_lift {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] :
    letI := Classical.decPred (· ∈ N)
    letI : Fintype N := Subtype.fintype (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    SatisfiesGao N →
    SatisfiesGao (G ⧸ N) →
    Fintype.card (G ⧸ N) * smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G →
    SatisfiesGao G :=
  GaoNonabelian.gao_of_normal_quotient_lift N

theorem gao_conjecture_iff_minimalUncoveredPair :
    GaoNonabelianConjecture ↔
      ∀ (G : Type) [Group G] [Fintype G] (S : Multiset G),
        MinimalUncoveredPair G S → HasLenProductOneSubseq (Fintype.card G) S :=
  GaoNonabelian.gao_conjecture_iff_minimalUncoveredPair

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
          V₀.card = 2 → ¬ IsProductOne V₀))) :=
  GaoNonabelian.minimalUncoveredPair_structural_bounds hmin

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
  GaoNonabelian.minimalUncoveredPair_prod_layers_collapse hmin hmax3 hnone

end FullSpec
