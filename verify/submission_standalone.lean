import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import GaoNonabelian

namespace GaoSpec

open scoped Pointwise

def IsProductOne {G : Type*} [Monoid G] (S : Multiset G) : Prop :=
  ∃ L : List G, (L : Multiset G) = S ∧ L.prod = 1

def HasNonemptyProductOneSubseq {G : Type*} [Monoid G] (S : Multiset G) : Prop :=
  ∃ T ≤ S, T ≠ 0 ∧ IsProductOne T

def HasLenProductOneSubseq {G : Type*} [Monoid G] (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card = k ∧ IsProductOne T

noncomputable def sConst (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {m : ℕ | ∀ S : Multiset G, S.card = m → HasNonemptyProductOneSubseq S}

noncomputable def smallDavenport (G : Type*) [Group G] [Fintype G] : ℕ :=
  sConst G - 1

noncomputable def sPrimeConst (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {m : ℕ | ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq (Fintype.card G) S}

noncomputable def harborthConst (k : ℕ) (G : Type*) [Group G] [Fintype G] : ℕ :=
  sInf {m : ℕ | ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq k S}

def SatisfiesGao (G : Type*) [Group G] [Fintype G] : Prop :=
  sPrimeConst G = sConst G + Fintype.card G - 1

private theorem sConst_eq (G : Type*) [Group G] [Fintype G] :
    sConst G = GaoNonabelian.sConst G := by
  apply le_antisymm
  · exact Nat.sInf_le fun _ h => GaoNonabelian.sConst_spec_eq h
  · have hne : {m : ℕ | ∀ S : Multiset G, S.card = m → HasNonemptyProductOneSubseq S}.Nonempty :=
      ⟨GaoNonabelian.sConst G, fun _ h => GaoNonabelian.sConst_spec_eq h⟩
    by_contra hlt
    obtain ⟨S, hSc, hS⟩ := GaoNonabelian.sConst_min (not_le.mp hlt)
    exact hS (Nat.sInf_mem hne S hSc)

private theorem smallDavenport_eq (G : Type*) [Group G] [Fintype G] :
    smallDavenport G = GaoNonabelian.smallDavenport G :=
  congrArg (· - 1) (sConst_eq G)

private theorem sPrimeConst_eq (G : Type*) [Group G] [Fintype G] :
    sPrimeConst G = GaoNonabelian.sPrimeConst G := by
  apply le_antisymm
  · exact Nat.sInf_le fun _ h => GaoNonabelian.sPrimeConst_spec_eq h
  · have hne : {m : ℕ | ∀ S : Multiset G, S.card = m → HasLenProductOneSubseq (Fintype.card G) S}.Nonempty :=
      ⟨GaoNonabelian.sPrimeConst G, fun _ h => GaoNonabelian.sPrimeConst_spec_eq h⟩
    exact GaoNonabelian.sPrimeConst_le_of_forall fun _ h => Nat.sInf_mem hne _ h

private theorem satisfiesGao_iff (G : Type*) [Group G] [Fintype G] :
    SatisfiesGao G ↔ GaoNonabelian.SatisfiesGao G := by
  rw [SatisfiesGao, GaoNonabelian.SatisfiesGao, sPrimeConst_eq, sConst_eq]

theorem kemperman_nonabelian {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀) :
    A.card + B.card - 1 ≤ (A * B).card :=
  GaoNonabelian.kemperman_nonabelian A B ha₀ hb₀ huniq

theorem gao_theorem_abelian (G : Type*) [CommGroup G] [Fintype G] :
    sPrimeConst G = sConst G + Fintype.card G - 1 := by
  rw [sPrimeConst_eq, sConst_eq]
  exact GaoNonabelian.gao_theorem_abelian G

theorem gao_of_max_count_le_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rw [sConst_eq] at hlen
  exact GaoNonabelian.gao_of_max_count_le_two S hlen hcnt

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
    HasLenProductOneSubseq (Fintype.card G) S := by
  rw [sConst_eq] at hlen
  rw [smallDavenport_eq] at hA3
  exact GaoNonabelian.gao_of_max_count_le_three_of_card_three_le_d S hlen hcnt hA3

theorem gao_of_max_count_le_three_of_card_le_two_mul_d_add_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3)
    (hle : Fintype.card G ≤ 2 * smallDavenport G + 2) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rw [sConst_eq] at hlen
  rw [smallDavenport_eq] at hle
  exact GaoNonabelian.gao_of_max_count_le_three_of_card_le_two_mul_d_add_two S hlen hcnt hle

theorem gao_of_max_count_le_three_of_card_three_le_add_slack {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Multiset G) (hlen : S.card = sConst G + Fintype.card G - 1)
    (hcnt : ∀ g : G, S.count g ≤ 3) {t : ℕ}
    (hA3 : (Finset.univ.filter (fun g : G => S.count g = 3)).card ≤ smallDavenport G + t)
    (hd : 2 * t + 3 ≤ smallDavenport G) (hn : 17 * t + 9 ≤ Fintype.card G) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rw [sConst_eq] at hlen
  rw [smallDavenport_eq] at hA3 hd
  exact GaoNonabelian.gao_of_max_count_le_three_of_card_three_le_add_slack S hlen hcnt hA3 hd hn

theorem gao_theorem_fin_pi_zmod_pow {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (e : Fin r → ℕ) :
    sPrimeConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) =
      sConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) +
        Fintype.card (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) - 1 := by
  rw [sPrimeConst_eq, sConst_eq]
  exact GaoNonabelian.gao_theorem_fin_pi_zmod_pow r e

theorem smallDavenport_dihedral (n : ℕ) [NeZero n] :
    smallDavenport (DihedralGroup n) = n := by
  rw [smallDavenport_eq]
  exact GaoNonabelian.smallDavenport_dihedral n

theorem gao_theorem_dihedral_three :
    sPrimeConst (DihedralGroup 3) =
      sConst (DihedralGroup 3) + Fintype.card (DihedralGroup 3) - 1 := by
  rw [sPrimeConst_eq, sConst_eq]
  exact GaoNonabelian.gao_theorem_dihedral_three

theorem gao_of_max_count_le_three_dihedral (n : ℕ) [NeZero n] [DecidableEq (DihedralGroup n)]
    (S : Multiset (DihedralGroup n))
    (hlen : S.card = sConst (DihedralGroup n) + Fintype.card (DihedralGroup n) - 1)
    (hmax3 : ∀ g : DihedralGroup n, S.count g ≤ 3) :
    HasLenProductOneSubseq (Fintype.card (DihedralGroup n)) S := by
  rw [sConst_eq] at hlen
  exact GaoNonabelian.gao_of_max_count_le_three_dihedral n S hlen hmax3

theorem smallDavenport_A4 : smallDavenport (alternatingGroup (Fin 4)) = 4 := by
  rw [smallDavenport_eq]
  exact GaoNonabelian.smallDavenport_A4

theorem s6_A4 : ∀ S : Multiset (alternatingGroup (Fin 4)), S.card = 10 →
    HasLenProductOneSubseq 6 S :=
  GaoNonabelian.s6_A4

theorem harborthConst_six_A4 : harborthConst 6 (alternatingGroup (Fin 4)) = 10 :=
  GaoNonabelian.harborthConst_six_A4

theorem sPrimeConst_A4 : sPrimeConst (alternatingGroup (Fin 4)) = 16 := by
  rw [sPrimeConst_eq]
  exact GaoNonabelian.sPrimeConst_A4

theorem gao_theorem_A4 :
    sPrimeConst (alternatingGroup (Fin 4)) =
      sConst (alternatingGroup (Fin 4)) + Fintype.card (alternatingGroup (Fin 4)) - 1 := by
  rw [sPrimeConst_eq, sConst_eq]
  exact GaoNonabelian.gao_theorem_A4

theorem harborthConst_card_eq_sPrimeConst (G : Type*) [Group G] [Fintype G] :
    harborthConst (Fintype.card G) G = sPrimeConst G := by
  rw [sPrimeConst_eq]
  exact GaoNonabelian.harborthConst_card_eq_sPrimeConst G

theorem harborthConst_ge (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : ∀ g : G, g ^ k = 1) :
    k + smallDavenport G ≤ harborthConst k G := by
  rw [smallDavenport_eq]
  exact GaoNonabelian.harborthConst_ge G hk_pos hk

theorem gao_of_harborthConst_le {G : Type*} [Group G] [Fintype G]
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Fintype.card G)
    (hk_pow : ∀ g : G, g ^ k = 1)
    (hsk : harborthConst k G ≤ k + smallDavenport G) :
    SatisfiesGao G := by
  rw [satisfiesGao_iff]
  rw [smallDavenport_eq] at hsk
  exact GaoNonabelian.gao_of_harborthConst_le hk_pos hk_dvd hk_pow hsk

theorem gao_of_normal_quotient_lift {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] :
    letI := Classical.decPred (· ∈ N)
    letI : Fintype N := Subtype.fintype (· ∈ N)
    letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
    SatisfiesGao N →
    SatisfiesGao (G ⧸ N) →
    Fintype.card (G ⧸ N) * smallDavenport N + smallDavenport (G ⧸ N) ≤ smallDavenport G →
    SatisfiesGao G := by
  intro hN hQ hbound
  letI := Classical.decPred (· ∈ N)
  letI : Fintype N := Subtype.fintype (· ∈ N)
  letI : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
  rw [satisfiesGao_iff] at hN hQ ⊢
  rw [smallDavenport_eq, smallDavenport_eq, smallDavenport_eq] at hbound
  exact GaoNonabelian.gao_of_normal_quotient_lift N hN hQ hbound

theorem gao_of_pair_free_exponent_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hexp : ∀ x : G, x ^ 3 = 1)
    (hd_large : Fintype.card G ≤ 3 * smallDavenport G + 1)
    (hmod : Fintype.card G % 3 ≠ 2)
    {S : Multiset G} (hcard : S.card = sConst G + Fintype.card G - 1)
    (hmax : ∀ x : G, S.count x ≤ 3) (hcenter : ∃ z ∈ Subgroup.center G, z ∈ S) :
    HasLenProductOneSubseq (Fintype.card G) S := by
  rw [smallDavenport_eq] at hd_large
  rw [sConst_eq] at hcard
  exact GaoNonabelian.gao_of_pair_free_exponent_three hexp hd_large hmod hcard hmax hcenter

end GaoSpec
