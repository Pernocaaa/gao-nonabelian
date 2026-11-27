import GaoNonabelian.DeVosLemma
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Twisted-Shift Reduction and Dihedral Groups

Formalizes the twisted-shift product-one equivalence (`twistedProd`), computes `d(D_n) = n`
for all `n ≥ 1` via Kemperman's theorem, proves `s'(D₃) = 9`, and establishes partial
Zhuang–Gao bounds for `D_n` at small (`≤ 2`) or large (`≥ 2n - 1`) reflection counts.
-/

namespace GaoNonabelian

open scoped Pointwise

section TwistedShift

/-- For `g : G` and `bs = [b₀, ..., b_{k-1}]`, `twistedProd g bs` is
`∏ i, (g ^ (k - 1 - i))⁻¹ * bᵢ * g ^ (k - 1 - i)`. -/
def twistedProd {G : Type*} [Group G] (g : G) : List G → G
  | [] => 1
  | b :: bs => ((g ^ bs.length)⁻¹ * b * g ^ bs.length) * twistedProd g bs

theorem list_prod_eq_pow_mul_twistedProd {G : Type*} [Group G] (g : G) (L : List G) :
    L.prod = g ^ L.length * twistedProd g (L.map (g⁻¹ * ·)) := by
  induction L with
  | nil => simp [twistedProd]
  | cons a rest ih =>
    simp only [List.prod_cons, List.length_cons, List.map_cons, twistedProd, List.length_map]
    rw [ih, pow_succ']
    group

/-- For a finite group `G`, `g : G`, and a list `L : List G` of length `|G|`,
`L.prod = 1 ↔ twistedProd g (L.map (g⁻¹ * ·)) = 1`. -/
theorem twisted_shift_prod_eq_one_iff {G : Type*} [Group G] [Fintype G]
    (g : G) (L : List G) (hlen : L.length = Fintype.card G) :
    L.prod = 1 ↔ twistedProd g (L.map (g⁻¹ * ·)) = 1 := by
  rw [list_prod_eq_pow_mul_twistedProd g L, hlen, pow_card_eq_one, one_mul]

end TwistedShift

section DihedralSmallDavenport

/-- Parity homomorphism `DihedralGroup n →* Multiplicative (ZMod 2)` sending rotations to `0`
and reflections to `1`. -/
def dihedralParity (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd 0
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    (cases x <;> cases y <;> simp [← ofAdd_add]); decide

/-- Rotation embedding `Multiplicative (ZMod n) →* DihedralGroup n`. -/
def dihedralRotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := DihedralGroup.r (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' x y := by simp [DihedralGroup.r_mul_r]

/-- Lower bound `n ≤ smallDavenport (DihedralGroup n)` via `{r 1}^(n-1) + {sr 0}`. -/
theorem smallDavenport_dihedral_ge (n : ℕ) [NeZero n] :
    n ≤ smallDavenport (DihedralGroup n) := by
  let T : Multiset (DihedralGroup n) :=
    Multiset.replicate (n - 1) (DihedralGroup.r 1) + {DihedralGroup.sr 0}
  have hTcard : T.card = n := by
    have hn : 0 < n := NeZero.pos n
    simp [T]
    omega
  suffices h : T.card ≤ smallDavenport (DihedralGroup n) by omega
  apply le_smallDavenport_of_exists
  rintro ⟨U, hUle, hUne, hUprod⟩
  have hU_sub_sr : U.count (DihedralGroup.sr 0) ≤ 1 := by
    have h := (Multiset.le_iff_count.mp hUle) (DihedralGroup.sr 0)
    have hrne : DihedralGroup.r (1 : ZMod n) ≠ DihedralGroup.sr 0 := by
      intro h0
      cases h0
    simp only [T, Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton] at h
    rw [ite_eq_right fun hc => absurd hc hrne] at h
    simpa using h
  have hU_parity : (U.map (dihedralParity n)).prod = 1 := by
    rcases hUprod with ⟨L, rfl, hL⟩
    simp only [Multiset.map_coe, Multiset.prod_coe]
    rw [← MonoidHom.map_list_prod (dihedralParity n) L, hL, map_one]
  have hU_elems : ∀ x ∈ U, x = DihedralGroup.r 1 ∨ x = DihedralGroup.sr 0 := by
    intro x hx
    have hxT := Multiset.mem_of_le hUle hx
    simp only [T, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hxT
    rcases hxT with ⟨_, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsr0_zero : U.count (DihedralGroup.sr 0) = 0 := by
    by_contra hne0
    have hcnt1 : U.count (DihedralGroup.sr 0) = 1 := by omega
    have hsplit : U = Multiset.replicate (U.count (DihedralGroup.r 1)) (DihedralGroup.r 1) +
        {DihedralGroup.sr 0} := by
      ext x
      by_cases hx1 : x = DihedralGroup.r 1
      · subst hx1
        have hne : DihedralGroup.r (1 : ZMod n) ≠ DihedralGroup.sr 0 := by intro h; cases h
        simp [Multiset.count_add, hne]
      · by_cases hx2 : x = DihedralGroup.sr 0
        · subst hx2
          simp [Multiset.count_add, Multiset.count_replicate,
            Ne.symm hx1, hcnt1]
        · have hx0 : U.count x = 0 := Multiset.count_eq_zero.mpr fun hm => by
            rcases hU_elems x hm with rfl | rfl <;> contradiction
          simp [Multiset.count_add, Multiset.count_replicate, Ne.symm hx1, hx2, hx0]
    have hmap : U.map (dihedralParity n) =
        Multiset.replicate (U.count (DihedralGroup.r 1)) (Multiplicative.ofAdd (0 : ZMod 2)) +
          {Multiplicative.ofAdd (1 : ZMod 2)} := by
      conv_lhs => rw [hsplit]
      simp [dihedralParity]
    rw [hmap, Multiset.prod_add, Multiset.prod_replicate, ofAdd_zero, one_pow, one_mul,
      Multiset.prod_singleton] at hU_parity
    have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hU_parity
    revert this
    decide
  have hU_only : ∀ y ∈ U, y = DihedralGroup.r 1 := by
    intro y hy
    rcases hU_elems y hy with rfl | rfl
    · rfl
    · exact absurd (Multiset.count_pos.mpr hy) (by omega)
  have hU_rep : U = Multiset.replicate U.card (DihedralGroup.r 1) := by
    ext x
    by_cases hx : x = DihedralGroup.r 1
    · subst hx
      have hcnt : U.count (DihedralGroup.r 1) = U.card := by
        clear hUle hUne hUprod hU_sub_sr hU_parity hU_elems hsr0_zero
        induction U using Multiset.induction with
        | empty => simp
        | @cons a s ih =>
          have ha : a = DihedralGroup.r 1 := hU_only a (Multiset.mem_cons_self a s)
          subst ha
          simp [ih fun y hy => hU_only y (Multiset.mem_cons_of_mem hy)]
      simp [hcnt]
    · have hx0 : U.count x = 0 := Multiset.count_eq_zero.mpr fun hm => hx (hU_only x hm)
      simp [Multiset.count_replicate, Ne.symm hx, hx0]
  have hU_le_n1 : U.card ≤ n - 1 := by
    have h1 := (Multiset.le_iff_count.mp hUle) (DihedralGroup.r 1)
    have hne : DihedralGroup.sr (0 : ZMod n) ≠ DihedralGroup.r 1 := by intro h; cases h
    have hUcnt : U.count (DihedralGroup.r 1) = U.card := by
      rw [hU_rep]; simp
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton] at h1
    simp only [↓reduceIte] at h1
    rw [ite_eq_right fun hc => absurd hc.symm hne, add_zero] at h1
    omega
  have hU_pos : 0 < U.card := Multiset.card_pos.mpr hUne
  rcases hUprod with ⟨L, hLcoe, hLprod⟩
  have hL_all : ∀ x ∈ L, x = DihedralGroup.r 1 := by
    intro x hx
    have hxU : x ∈ U := hLcoe ▸ Multiset.mem_coe.mpr hx
    rw [hU_rep] at hxU
    exact (Multiset.mem_replicate.mp hxU).2
  have hL_eq : L = List.replicate L.length (DihedralGroup.r 1) :=
    List.eq_replicate_iff.mpr ⟨rfl, hL_all⟩
  have hL_len : L.length = U.card := by simpa using congrArg Multiset.card hLcoe
  rw [hL_eq, List.prod_replicate, DihedralGroup.r_pow, one_mul, ← DihedralGroup.r_zero,
    DihedralGroup.r.injEq] at hLprod
  have hdvd : n ∣ L.length := (ZMod.natCast_eq_zero_iff L.length n).mp hLprod
  have hle : n ≤ L.length := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Extract rotation indices from a multiset over `DihedralGroup n`. -/
def rotPart {n : ℕ} (S : Multiset (DihedralGroup n)) : Multiset (ZMod n) :=
  S.filterMap fun g => match g with | DihedralGroup.r x => some x | DihedralGroup.sr _ => none

/-- Extract reflection indices from a multiset over `DihedralGroup n`. -/
def refPart {n : ℕ} (S : Multiset (DihedralGroup n)) : Multiset (ZMod n) :=
  S.filterMap fun g => match g with | DihedralGroup.r _ => none | DihedralGroup.sr a => some a

theorem rotPart_add_refPart {n : ℕ} (S : Multiset (DihedralGroup n)) :
    (rotPart S).map DihedralGroup.r + (refPart S).map DihedralGroup.sr = S := by
  refine Quot.inductionOn S fun L => ?_
  show (rotPart (L : Multiset (DihedralGroup n))).map DihedralGroup.r +
      (refPart (L : Multiset (DihedralGroup n))).map DihedralGroup.sr =
      (L : Multiset (DihedralGroup n))
  induction L with
  | nil => simp [rotPart, refPart]
  | cons g rest ih =>
    cases g with
    | r x =>
      have hrot : rotPart (DihedralGroup.r x ::ₘ (rest : Multiset (DihedralGroup n))) =
          x ::ₘ rotPart (rest : Multiset (DihedralGroup n)) := rfl
      have href : refPart (DihedralGroup.r x ::ₘ (rest : Multiset (DihedralGroup n))) =
          refPart (rest : Multiset (DihedralGroup n)) := rfl
      rw [← Multiset.cons_coe, hrot, href, Multiset.map_cons, Multiset.cons_add]
      exact congrArg (DihedralGroup.r x ::ₘ ·) ih
    | sr a =>
      have hrot : rotPart (DihedralGroup.sr a ::ₘ (rest : Multiset (DihedralGroup n))) =
          rotPart (rest : Multiset (DihedralGroup n)) := rfl
      have href : refPart (DihedralGroup.sr a ::ₘ (rest : Multiset (DihedralGroup n))) =
          a ::ₘ refPart (rest : Multiset (DihedralGroup n)) := rfl
      rw [← Multiset.cons_coe, hrot, href, Multiset.map_cons, Multiset.add_cons]
      exact congrArg (DihedralGroup.sr a ::ₘ ·) ih

theorem rotPart_card_add_refPart_card {n : ℕ} (S : Multiset (DihedralGroup n)) :
    (rotPart S).card + (refPart S).card = S.card := by
  have h := congrArg Multiset.card (rotPart_add_refPart S)
  simpa using h

theorem rotPart_map_r_le {n : ℕ} (S : Multiset (DihedralGroup n)) :
    (rotPart S).map DihedralGroup.r ≤ S := by
  conv_rhs => rw [← rotPart_add_refPart S]
  exact Multiset.le_add_right _ _

theorem refPart_map_sr_le {n : ℕ} (S : Multiset (DihedralGroup n)) :
    (refPart S).map DihedralGroup.sr ≤ S := by
  conv_rhs => rw [← rotPart_add_refPart S]
  exact Multiset.le_add_left _ _

/-- Pair adjacent elements of a list, returning pairs and an optional leftover element. -/
def pairList {α : Type*} : List α → List (α × α) × Option α
  | [] => ([], none)
  | [c] => ([], some c)
  | a :: b :: rest =>
    let res := pairList rest
    ((a, b) :: res.1, res.2)

private theorem pairList_multiset {α : Type*} (L : List α) :
    ((pairList L).1.flatMap (fun p => [p.1, p.2]) : Multiset α) +
      ((pairList L).2.toList : Multiset α) = (L : Multiset α) := by
  match L with
  | [] => simp [pairList]
  | [c] => simp [pairList]
  | a :: b :: rest =>
    have ih := pairList_multiset rest
    simp only [pairList, List.flatMap_cons, List.cons_append]
    simpa [add_assoc] using congrArg (fun m => a ::ₘ b ::ₘ m) ih

private theorem length_flatMap_pair {α : Type*} (l : List (α × α)) :
    (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp [List.flatMap_cons, ih]
    omega

private theorem coe_pair_eq {α : Type*} (a b : α) :
    (([a, b] : List α) : Multiset α) = ({a, b} : Multiset α) := by
  rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.insert_eq_cons]
  rfl

private theorem zmod_order_two_unique {n : ℕ} [NeZero n] {x y : ZMod n}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : x + x = 0) (hy : y + y = 0) : x = y := by
  have hval : ∀ {z : ZMod n}, z ≠ 0 → z + z = 0 → 2 * z.val = n := by
    intro z hz0 hzz
    have hv : (z + z).val = 0 := by rw [hzz, ZMod.val_zero]
    rw [ZMod.val_add] at hv
    have hzp : 0 < z.val := Nat.pos_of_ne_zero fun h => hz0 (by
      have hv0 := ZMod.natCast_zmod_val z
      rw [h, Nat.cast_zero] at hv0
      exact hv0.symm)
    have hzlt : z.val < n := ZMod.val_lt z
    have hdvd : n ∣ z.val + z.val := Nat.dvd_of_mod_eq_zero hv
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp only [Nat.mul_zero] at hk
        omega
      · exact hp
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hk1
    omega
  apply ZMod.val_injective
  have hx' := hval hx0 hx
  have hy' := hval hy0 hy
  omega

private theorem pairs_nodup_ne {α : Type*} {pairs : List (α × α)} {rem : Option α}
    (hnodup : ((pairs.flatMap (fun p => [p.1, p.2]) : Multiset α) + (rem.toList : Multiset α)).Nodup)
    {p : α × α} (hp : p ∈ pairs) : p.1 ≠ p.2 := by
  intro heq
  have hsub : (([p.1, p.2] : List α) : Multiset α) ≤
      (pairs.flatMap (fun q => [q.1, q.2]) : Multiset α) + (rem.toList : Multiset α) := by
    have h1 : (([p.1, p.2] : List α) : Multiset α) ≤
        (pairs.flatMap (fun q => [q.1, q.2]) : Multiset α) := by
      clear hnodup
      induction pairs with
      | nil => simp at hp
      | cons q rest ih =>
        rw [List.flatMap_cons, ← Multiset.coe_add]
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact Multiset.le_add_right _ _
        · exact (ih hmem).trans (Multiset.le_add_left _ _)
    exact h1.trans (Multiset.le_add_right _ _)
  have hnd2 : (([p.1, p.2] : List α) : Multiset α).Nodup := Multiset.nodup_of_le hsub hnodup
  rw [heq] at hnd2
  simp at hnd2

private theorem exists_distinct_of_filter_two {α : Type*} {L : List α} {p : α → Bool}
    (hlen : 2 ≤ (L.filter p).length) :
    ∃ a b, p a = true ∧ p b = true ∧ ({a, b} : Multiset α) ≤ (L : Multiset α) := by
  obtain ⟨a, b, rest, hfilt⟩ : ∃ a b rest, L.filter p = a :: b :: rest := by
    match h : L.filter p with
    | [] => simp [h] at hlen
    | [_] => simp [h] at hlen
    | a :: b :: rest => exact ⟨a, b, rest, rfl⟩
  have hpa : p a = true := (List.mem_filter.mp (by rw [hfilt]; simp)).2
  have hpb : p b = true := (List.mem_filter.mp (by rw [hfilt]; simp)).2
  have hle : ({a, b} : Multiset α) ≤ (L : Multiset α) := by
    have h1 : ({a, b} : Multiset α) ≤ ((L.filter p : List α) : Multiset α) := by
      rw [hfilt, Multiset.insert_eq_cons, ← Multiset.cons_coe, ← Multiset.cons_coe]
      exact Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le _))
    have h2 : ((L.filter p : List α) : Multiset α) ≤ (L : Multiset α) :=
      Multiset.coe_le.mpr List.filter_sublist.subperm
    exact h1.trans h2
  exact ⟨a, b, hpa, hpb, hle⟩

private theorem flatMap_pair_sub_of_le_two {α : Type*} {p₁ p₂ : α × α} {ps : List (α × α)}
    (hp_le : ({p₁, p₂} : Multiset (α × α)) ≤ (ps : Multiset (α × α))) :
    ({p₁.1, p₁.2, p₂.1, p₂.2} : Multiset α) ≤
      (ps.flatMap (fun p => [p.1, p.2]) : Multiset α) := by
  have hp₁mem : p₁ ∈ ps := Multiset.mem_coe.mp (Multiset.mem_of_le hp_le (by simp))
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp₁mem
  have hperm1 : ((l₁ ++ p₁ :: l₂ : List (α × α)) : Multiset (α × α)) =
      p₁ ::ₘ ((l₁ ++ l₂ : List (α × α)) : Multiset (α × α)) :=
    Multiset.coe_eq_coe.mpr List.perm_middle
  rw [hperm1, Multiset.insert_eq_cons] at hp_le
  have hp₂le : ({p₂} : Multiset (α × α)) ≤ ((l₁ ++ l₂ : List (α × α)) : Multiset (α × α)) :=
    (Multiset.cons_le_cons_iff p₁).mp hp_le
  have hp₂mem : p₂ ∈ l₁ ++ l₂ := Multiset.mem_coe.mp (Multiset.singleton_le.mp hp₂le)
  obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hp₂mem
  have hperm_all : (l₁ ++ p₁ :: l₂).Perm (p₁ :: p₂ :: (m₁ ++ m₂)) := by
    refine List.perm_middle.trans ?_
    rw [hm]
    exact List.Perm.cons p₁ List.perm_middle
  have hperm_flat : ((l₁ ++ p₁ :: l₂).flatMap (fun p => [p.1, p.2])).Perm
      ((p₁ :: p₂ :: (m₁ ++ m₂)).flatMap (fun p => [p.1, p.2])) :=
    List.Perm.flatMap hperm_all fun _ _ => List.Perm.refl _
  rw [Multiset.coe_eq_coe.mpr hperm_flat]
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, ← Multiset.cons_coe,
    Multiset.insert_eq_cons]
  exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _
    (Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))))

/-- Upper bound `smallDavenport (DihedralGroup n) ≤ n` for all `n ≥ 1` via Nonabelian Kemperman
on `Multiplicative (ZMod n)`. -/
theorem smallDavenport_dihedral_le (n : ℕ) [NeZero n] :
    smallDavenport (DihedralGroup n) ≤ n := by
  apply smallDavenport_le_of_forall
  intro S hScard
  by_cases hRge : n ≤ (rotPart S).card
  · let R' : Multiset (Multiplicative (ZMod n)) := (rotPart S).map Multiplicative.ofAdd
    have hR'card : Fintype.card (Multiplicative (ZMod n)) ≤ R'.card := by
      simpa [R', ZMod.card] using hRge
    obtain ⟨T', hT'le, hT'ne, hT'prod⟩ := exists_nonempty_productOne_of_card_ge hR'card
    let T : Multiset (DihedralGroup n) := T'.map (dihedralRotHom n)
    have hTle : T ≤ S := by
      have h1 : T ≤ R'.map (dihedralRotHom n) := Multiset.map_le_map hT'le
      have h2 : R'.map (dihedralRotHom n) = (rotPart S).map DihedralGroup.r := by
        dsimp [R']
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun x _ => rfl
      rw [h2] at h1
      exact h1.trans (rotPart_map_r_le S)
    have hTne : T ≠ 0 := by
      intro h0
      apply hT'ne
      have := congrArg Multiset.card h0
      simpa [T] using this
    exact ⟨T, hTle, hTne, isProductOne_map_monoidHom (dihedralRotHom n) hT'prod⟩
  · have hRlt : (rotPart S).card < n := not_le.mp hRge
    have hFge : 2 ≤ (refPart S).card := by
      have := rotPart_card_add_refPart_card S
      omega
    by_cases h0mem : (0 : ZMod n) ∈ rotPart S
    · refine ⟨{DihedralGroup.r 0}, ?_, Multiset.singleton_ne_zero _,
        ⟨[DihedralGroup.r 0], rfl, by simp⟩⟩
      exact (Multiset.singleton_le.mpr (Multiset.mem_map.mpr ⟨0, h0mem, rfl⟩)).trans
        (rotPart_map_r_le S)
    · by_cases hFdup : ∃ a : ZMod n, 2 ≤ (refPart S).count a
      · obtain ⟨a, ha⟩ := hFdup
        have hrep : ({DihedralGroup.sr a, DihedralGroup.sr a} : Multiset (DihedralGroup n)) ≤ S := by
          have h1 : Multiset.replicate 2 a ≤ refPart S := by
            rw [Multiset.le_iff_count]
            intro x
            rw [Multiset.count_replicate]
            by_cases hx : x = a
            · subst hx; simpa using ha
            · rw [ite_eq_right fun h => absurd h fun h' => hx h'.symm]
              exact Nat.zero_le _
          have h2 : (Multiset.replicate 2 a).map DihedralGroup.sr ≤ (refPart S).map DihedralGroup.sr :=
            Multiset.map_le_map h1
          have h3 : (Multiset.replicate 2 a).map DihedralGroup.sr =
              ({DihedralGroup.sr a, DihedralGroup.sr a} : Multiset (DihedralGroup n)) := by
            rw [Multiset.map_replicate, Multiset.replicate_succ, Multiset.replicate_one,
              Multiset.insert_eq_cons]
          rw [h3] at h2
          exact h2.trans (refPart_map_sr_le S)
        exact ⟨{DihedralGroup.sr a, DihedralGroup.sr a}, hrep, by simp,
          ⟨[DihedralGroup.sr a, DihedralGroup.sr a], coe_pair_eq _ _, by simp⟩⟩
      · push Not at hFdup
        have hFnodup : (refPart S).Nodup :=
          Multiset.nodup_iff_count_le_one.mpr fun a => Nat.lt_succ_iff.mp (hFdup a)
        obtain ⟨R_list, hR_list⟩ := Quotient.exists_rep (rotPart S)
        obtain ⟨F_list, hF_list⟩ := Quotient.exists_rep (refPart S)
        let pairs₀ := (pairList F_list).1
        let rem₀ := (pairList F_list).2
        have hsplit₀ : (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
            (rem₀.toList : Multiset (ZMod n)) = refPart S := by
          rw [← hF_list]
          exact pairList_multiset F_list
        let isOrd2 : ZMod n × ZMod n → Bool := fun p => decide ((p.2 - p.1) + (p.2 - p.1) = 0)
        by_cases h2ord : 2 ≤ (pairs₀.filter isOrd2).length
        · obtain ⟨p₁, p₂, hp₁, hp₂, hp_le⟩ := exists_distinct_of_filter_two h2ord
          have hnd_pairs : ((pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
              (rem₀.toList : Multiset (ZMod n))).Nodup := by
            simpa [hsplit₀] using hFnodup
          have hp₁_ne : p₁.1 ≠ p₁.2 :=
            pairs_nodup_ne hnd_pairs (Multiset.mem_coe.mp (Multiset.mem_of_le hp_le (by simp)))
          have hp₂_ne : p₂.1 ≠ p₂.2 :=
            pairs_nodup_ne hnd_pairs (Multiset.mem_coe.mp (Multiset.mem_of_le hp_le (by simp)))
          have hd₁0 : p₁.2 - p₁.1 ≠ 0 := sub_ne_zero.mpr hp₁_ne.symm
          have hd₂0 : p₂.2 - p₂.1 ≠ 0 := sub_ne_zero.mpr hp₂_ne.symm
          have hd₁2 : (p₁.2 - p₁.1) + (p₁.2 - p₁.1) = 0 := by
            simpa [isOrd2] using hp₁
          have hd₂2 : (p₂.2 - p₂.1) + (p₂.2 - p₂.1) = 0 := by
            simpa [isOrd2] using hp₂
          have hdeq : p₁.2 - p₁.1 = p₂.2 - p₂.1 :=
            zmod_order_two_unique hd₁0 hd₂0 hd₁2 hd₂2
          let U_z : Multiset (ZMod n) := {p₁.1, p₁.2, p₂.1, p₂.2}
          have hU_z_le : U_z ≤ refPart S :=
            (flatMap_pair_sub_of_le_two hp_le).trans (by rw [← hsplit₀]; exact Multiset.le_add_right _ _)
          let U : Multiset (DihedralGroup n) := U_z.map DihedralGroup.sr
          have hUle : U ≤ S := (Multiset.map_le_map hU_z_le).trans (refPart_map_sr_le S)
          have hUprod : IsProductOne U := by
            refine ⟨[DihedralGroup.sr p₁.1, DihedralGroup.sr p₁.2,
              DihedralGroup.sr p₂.2, DihedralGroup.sr p₂.1], ?_, ?_⟩
            · simp only [U, U_z, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                ← Multiset.cons_coe, Multiset.coe_nil]
              congr 1; congr 1
              rw [Multiset.cons_swap (DihedralGroup.sr p₂.2) (DihedralGroup.sr p₂.1)]
              rfl
            · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc,
                DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, hdeq]
              rw [sub_add_sub_cancel, sub_self, DihedralGroup.r_zero]
          exact ⟨U, hUle, by simp [U, U_z], hUprod⟩
        · have hord_le1 : (pairs₀.filter isOrd2).length ≤ 1 := by omega
          have hex_adj : ∃ (pairs : List (ZMod n × ZMod n)) (rem : Option (ZMod n)),
              ((pairs.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                (rem.toList : Multiset (ZMod n)) = refPart S) ∧
              2 * pairs.length + rem.toList.length = (refPart S).card ∧
              (pairs.filter isOrd2).length ≤ (if rem.isNone then 1 else 0) := by
            cases hrem₀ : rem₀ with
            | none =>
              refine ⟨pairs₀, none, by simpa [hrem₀] using hsplit₀, ?_, ?_⟩
              · have hcard := congrArg Multiset.card hsplit₀
                simp only [hrem₀, Multiset.card_add, Multiset.coe_card, length_flatMap_pair,
                  Option.toList_none, List.length_nil] at hcard
                simpa using hcard
              · simpa using hord_le1
            | some c =>
              by_cases hord0 : (pairs₀.filter isOrd2).length = 0
              · refine ⟨pairs₀, some c, by simpa [hrem₀] using hsplit₀, ?_, ?_⟩
                · have hcard := congrArg Multiset.card hsplit₀
                  simp only [hrem₀, Multiset.card_add, Multiset.coe_card, length_flatMap_pair,
                    Option.toList_some, List.length_singleton] at hcard
                  simpa using hcard
                · simpa using hord0
              · have hord1 : (pairs₀.filter isOrd2).length = 1 := by omega
                obtain ⟨p₁, hp₁_filt⟩ : ∃ p₁, pairs₀.filter isOrd2 = [p₁] :=
                  List.length_eq_one_iff.mp hord1
                have hp₁_mem : p₁ ∈ pairs₀ :=
                  (List.mem_filter.mp (by rw [hp₁_filt]; simp)).1
                have hp₁_ord : isOrd2 p₁ = true :=
                  (List.mem_filter.mp (by rw [hp₁_filt]; simp)).2
                obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp₁_mem
                let pairs' := (p₁.1, c) :: (l₁ ++ l₂)
                let rem' := some p₁.2
                have hnd_all : ((pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                    ({c} : Multiset (ZMod n))).Nodup := by
                  have hsplitc : (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                      ({c} : Multiset (ZMod n)) = refPart S := by
                    simpa [hrem₀] using hsplit₀
                  rw [hsplitc]
                  exact hFnodup
                have hsplit' : (pairs'.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                    (rem'.toList : Multiset (ZMod n)) = refPart S := by
                  rw [← hsplit₀]
                  dsimp [pairs', rem']
                  rw [hl, hrem₀]
                  simp only [List.flatMap_cons, List.flatMap_append, List.cons_append,
                    List.nil_append, Option.toList_some, ← Multiset.coe_add, ← Multiset.cons_coe]
                  simp only [← Multiset.singleton_add]
                  ac_rfl
                have hcb_ne : c ≠ p₁.2 := by
                  intro heq
                  have hp₁_sub : ({p₁.2} : Multiset (ZMod n)) ≤
                      (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) := by
                    apply Multiset.singleton_le.mpr
                    rw [Multiset.mem_coe, hl]
                    simp
                  have hsub : ({p₁.2, c} : Multiset (ZMod n)) ≤
                      (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                        ({c} : Multiset (ZMod n)) := by
                    rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
                    exact add_le_add hp₁_sub (le_refl ({c} : Multiset (ZMod n)))
                  have hnd2 := Multiset.nodup_of_le hsub hnd_all
                  rw [heq] at hnd2
                  simp at hnd2
                have hac_ne : p₁.1 ≠ c := by
                  intro heq
                  have hp₁_sub : ({p₁.1} : Multiset (ZMod n)) ≤
                      (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) := by
                    apply Multiset.singleton_le.mpr
                    rw [Multiset.mem_coe, hl]
                    simp
                  have hsub : ({p₁.1, c} : Multiset (ZMod n)) ≤
                      (pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                        ({c} : Multiset (ZMod n)) := by
                    rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
                    exact add_le_add hp₁_sub (le_refl ({c} : Multiset (ZMod n)))
                  have hnd2 := Multiset.nodup_of_le hsub hnd_all
                  rw [heq] at hnd2
                  simp at hnd2
                have hac_not_ord2 : isOrd2 (p₁.1, c) = false := by
                  by_contra htrue
                  have hord_c : (c - p₁.1) + (c - p₁.1) = 0 := by simpa [isOrd2] using htrue
                  have hord_b : (p₁.2 - p₁.1) + (p₁.2 - p₁.1) = 0 := by simpa [isOrd2] using hp₁_ord
                  have hnd₀ : ((pairs₀.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
                      (rem₀.toList : Multiset (ZMod n))).Nodup := by
                    simpa [hsplit₀] using hFnodup
                  have hp₁_ne : p₁.1 ≠ p₁.2 := pairs_nodup_ne hnd₀ hp₁_mem
                  have hceq : c - p₁.1 = p₁.2 - p₁.1 :=
                    zmod_order_two_unique (sub_ne_zero.mpr hac_ne.symm)
                      (sub_ne_zero.mpr hp₁_ne.symm) hord_c hord_b
                  exact hcb_ne (sub_left_inj.mp hceq)
                have hrest_not_ord2 : ∀ q ∈ l₁ ++ l₂, isOrd2 q = false := by
                  intro q hq
                  by_contra hqtrue
                  have hq' : isOrd2 q = true := by revert hqtrue; cases isOrd2 q <;> simp
                  have hl_filt : pairs₀.filter isOrd2 =
                      l₁.filter isOrd2 ++ p₁ :: l₂.filter isOrd2 := by
                    rw [hl, List.filter_append, List.filter_cons, hp₁_ord]
                    simp
                  have hlen_ge2 : 2 ≤ (pairs₀.filter isOrd2).length := by
                    rw [hl_filt, List.length_append, List.length_cons]
                    rcases List.mem_append.mp hq with hq1 | hq2
                    · have : 0 < (l₁.filter isOrd2).length :=
                        List.length_pos_of_mem (List.mem_filter.mpr ⟨hq1, hq'⟩)
                      omega
                    · have : 0 < (l₂.filter isOrd2).length :=
                        List.length_pos_of_mem (List.mem_filter.mpr ⟨hq2, hq'⟩)
                      omega
                  omega
                refine ⟨pairs', rem', hsplit', ?_, ?_⟩
                · have hcard := congrArg Multiset.card hsplit'
                  simp only [Multiset.card_add, Multiset.coe_card, length_flatMap_pair] at hcard
                  exact hcard
                · have hfilt' : pairs'.filter isOrd2 = [] := by
                    dsimp [pairs']
                    rw [List.filter_cons, hac_not_ord2]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff]
                    intro q hq
                    simp [hrest_not_ord2 q hq]
                  simp [rem', hfilt']
          obtain ⟨pairs, rem, hsplit, hlen_eq, hord_bound⟩ := hex_adj
          have hnd_pairs : ((pairs.flatMap (fun p => [p.1, p.2]) : Multiset (ZMod n)) +
              (rem.toList : Multiset (ZMod n))).Nodup := by
            simpa [hsplit] using hFnodup
          let M := Multiplicative (ZMod n)
          let Bs_R : List (Finset M) := R_list.map fun x => {1, Multiplicative.ofAdd x}
          let Bs_F : List (Finset M) := pairs.map fun p =>
            {1, Multiplicative.ofAdd (p.2 - p.1), Multiplicative.ofAdd (p.1 - p.2)}
          let Bs : List (Finset M) := Bs_R ++ Bs_F
          have h1Bs : ∀ B ∈ Bs, (1 : M) ∈ B := by
            intro B hB
            rcases List.mem_append.mp hB with hBR | hBF
            · rcases List.mem_map.mp hBR with ⟨x, _, rfl⟩; simp
            · rcases List.mem_map.mp hBF with ⟨p, _, rfl⟩; simp
          have hsum_R : (Bs_R.map fun B => B.card - 1).sum = R_list.length := by
            have hRx : ∀ x ∈ R_list, (({1, Multiplicative.ofAdd x} : Finset M).card - 1) = 1 := by
              intro x hx
              have hxmem : x ∈ rotPart S := by rw [← hR_list]; exact Multiset.mem_coe.mpr hx
              have hx0 : x ≠ 0 := fun h => h0mem (h ▸ hxmem)
              have hne : (1 : M) ≠ Multiplicative.ofAdd x :=
                fun h => hx0 (Multiplicative.ofAdd.injective h.symm)
              rw [Finset.card_pair hne]
            have hgen : ∀ (L : List (ZMod n)),
                (∀ x ∈ L, (({1, Multiplicative.ofAdd x} : Finset M).card - 1) = 1) →
                ((L.map fun x => ({1, Multiplicative.ofAdd x} : Finset M)).map fun B => B.card - 1).sum =
                  L.length := by
              intro L hL
              induction L with
              | nil => simp
              | cons r rs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                rw [hL r List.mem_cons_self, ih (fun y hy => hL y (List.mem_cons_of_mem r hy))]
                omega
            exact hgen R_list hRx
          have hsum_F : (refPart S).card - 1 ≤ (Bs_F.map fun B => B.card - 1).sum := by
            have hp_card : ∀ p ∈ pairs,
                (if isOrd2 p then 1 else 2) ≤
                  ({1, Multiplicative.ofAdd (p.2 - p.1), Multiplicative.ofAdd (p.1 - p.2)} : Finset M).card - 1 := by
              intro p hp
              have hp_ne : p.1 ≠ p.2 := pairs_nodup_ne hnd_pairs hp
              have h1ne : Multiplicative.ofAdd (p.2 - p.1) ≠ (1 : M) :=
                fun h => hp_ne.symm (sub_eq_zero.mp (Multiplicative.ofAdd.injective h))
              have h2ne : Multiplicative.ofAdd (p.1 - p.2) ≠ (1 : M) :=
                fun h => hp_ne (sub_eq_zero.mp (Multiplicative.ofAdd.injective h))
              by_cases hord : isOrd2 p = true
              · simp only [hord, ↓reduceIte]
                have hsub : ({1, Multiplicative.ofAdd (p.2 - p.1)} : Finset M) ⊆
                    {1, Multiplicative.ofAdd (p.2 - p.1), Multiplicative.ofAdd (p.1 - p.2)} := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp
                have hcard2 : 2 ≤ ({1, Multiplicative.ofAdd (p.2 - p.1),
                    Multiplicative.ofAdd (p.1 - p.2)} : Finset M).card :=
                  (Finset.card_pair h1ne.symm).symm.le.trans (Finset.card_le_card hsub)
                omega
              · simp only [hord, Bool.false_eq_true, ↓reduceIte]
                have hneq : Multiplicative.ofAdd (p.2 - p.1) ≠ Multiplicative.ofAdd (p.1 - p.2) := by
                  intro h
                  have hsub_eq : p.2 - p.1 = p.1 - p.2 := Multiplicative.ofAdd.injective h
                  have hadd0 : (p.2 - p.1) + (p.2 - p.1) = 0 := by
                    calc
                      (p.2 - p.1) + (p.2 - p.1) = (p.2 - p.1) + (p.1 - p.2) := by rw [← hsub_eq]
                      _ = 0 := by ring
                  exact hord (by simp [isOrd2, hadd0])
                have hnotmem : (1 : M) ∉ ({Multiplicative.ofAdd (p.2 - p.1),
                    Multiplicative.ofAdd (p.1 - p.2)} : Finset M) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨h1ne.symm, h2ne.symm⟩
                have hcard3 : ({1, Multiplicative.ofAdd (p.2 - p.1),
                    Multiplicative.ofAdd (p.1 - p.2)} : Finset M).card = 3 := by
                  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hneq]
                omega
            have hsum_ord : (pairs.map fun p => if isOrd2 p then 1 else 2).sum +
                (pairs.filter isOrd2).length = 2 * pairs.length := by
              clear hsplit hlen_eq hord_bound hnd_pairs hp_card h1Bs Bs Bs_F
              induction pairs with
              | nil => simp
              | cons p rest ih =>
                rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
                cases h : isOrd2 p
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
                · simp only [↓reduceIte, List.length_cons]
                  omega
            have hle_sum_gen : ∀ (ps : List (ZMod n × ZMod n)),
                (∀ p ∈ ps, (if isOrd2 p then 1 else 2) ≤
                  ({1, Multiplicative.ofAdd (p.2 - p.1), Multiplicative.ofAdd (p.1 - p.2)} : Finset M).card - 1) →
                (ps.map fun p => if isOrd2 p then 1 else 2).sum ≤
                  ((ps.map fun p => ({1, Multiplicative.ofAdd (p.2 - p.1),
                    Multiplicative.ofAdd (p.1 - p.2)} : Finset M)).map fun B => B.card - 1).sum := by
              intro ps hps
              induction ps with
              | nil => simp
              | cons p rest ih =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add (hps p List.mem_cons_self)
                  (ih fun q hq => hps q (List.mem_cons_of_mem p hq))
            have hle_sum : (pairs.map fun p => if isOrd2 p then 1 else 2).sum ≤
                (Bs_F.map fun B => B.card - 1).sum := hle_sum_gen pairs hp_card
            cases rem with
            | none =>
              simp only [Option.isNone_none, ↓reduceIte] at hord_bound
              simp only [Option.toList_none, List.length_nil, add_zero] at hlen_eq
              omega
            | some c =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hord_bound
              simp only [Option.toList_some, List.length_singleton] at hlen_eq
              omega
          have hsum_total : n + 1 ≤ 1 + (Bs.map fun B => B.card - 1).sum := by
            have hRlen : R_list.length = (rotPart S).card := by
              simpa using congrArg Multiset.card hR_list
            have htotal := rotPart_card_add_refPart_card S
            dsimp [Bs]
            rw [List.map_append, List.sum_append, hsum_R]
            omega
          have hprod_le : Bs.prod.card ≤ n := by
            simpa [M, ZMod.card] using Finset.card_le_univ Bs.prod
          have hnot_uniq : ¬ ∀ xs : List M, List.Forall₂ (· ∈ ·) xs Bs → xs.prod = 1 →
              ∀ x ∈ xs, x = 1 := by
            intro huniq
            have hk := kemperman_list_prod Bs h1Bs huniq
            omega
          push Not at hnot_uniq
          rcases hnot_uniq with ⟨xs, hxs, hprod, x₀, hx₀mem, hx₀ne⟩
          let xs_R := xs.take Bs_R.length
          let xs_F := xs.drop Bs_R.length
          have hxs_split : xs = xs_R ++ xs_F := (List.take_append_drop _ _).symm
          have hxs_R : List.Forall₂ (· ∈ ·) xs_R Bs_R := by
            have hlen_xs : xs.length = Bs_R.length + Bs_F.length := by
              simpa [Bs] using hxs.length_eq
            have := List.forall₂_take Bs_R.length hxs
            simpa [xs_R, Bs] using this
          have hxs_F : List.Forall₂ (· ∈ ·) xs_F Bs_F := by
            have := List.forall₂_drop Bs_R.length hxs
            simpa [xs_F, Bs] using this
          have lift_R : ∀ (xs' : List M) (rs : List (ZMod n)),
              List.Forall₂ (· ∈ ·) xs'
                (rs.map fun x => ({1, Multiplicative.ofAdd x} : Finset M)) →
              ∃ L : List (DihedralGroup n),
                (L : Multiset (DihedralGroup n)) ≤ (rs.map DihedralGroup.r : Multiset _) ∧
                L.prod = DihedralGroup.r (Multiplicative.toAdd xs'.prod) ∧
                (xs'.any (· ≠ 1) = true → L ≠ []) := by
            intro xs'
            induction xs' with
            | nil =>
              intro rs hfor
              cases rs with
              | nil => exact ⟨[], by simp, by simp, by simp⟩
              | cons _ _ => simp at hfor
            | @cons x rest ih =>
              intro rs hfor
              cases rs with
              | nil => simp at hfor
              | cons r₀ rs' =>
                simp only [List.map_cons, List.forall₂_cons] at hfor
                obtain ⟨L', hL'le, hL'prod, hL'ne⟩ := ih rs' hfor.2
                by_cases hx1 : x = 1
                · subst hx1
                  refine ⟨L', hL'le.trans (by
                    simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
                    exact Multiset.le_add_left _ _), ?_, ?_⟩
                  · simpa using hL'prod
                  · intro hany
                    apply hL'ne
                    simpa using hany
                · have hx_eq : x = Multiplicative.ofAdd r₀ := by
                    simpa [hx1] using hfor.1
                  refine ⟨DihedralGroup.r r₀ :: L', ?_, ?_, ?_⟩
                  · simp only [List.map_cons, ← Multiset.cons_coe]
                    exact Multiset.cons_le_cons (DihedralGroup.r r₀) hL'le
                  · rw [List.prod_cons, List.prod_cons, hL'prod, hx_eq, toAdd_mul, toAdd_ofAdd,
                      DihedralGroup.r_mul_r]
                  · intro _; simp
          have lift_F : ∀ (xs' : List M) (ps : List (ZMod n × ZMod n)),
              List.Forall₂ (· ∈ ·) xs' (ps.map fun p =>
                ({1, Multiplicative.ofAdd (p.2 - p.1),
                  Multiplicative.ofAdd (p.1 - p.2)} : Finset M)) →
              ∃ L : List (DihedralGroup n),
                (L : Multiset (DihedralGroup n)) ≤
                  ((ps.flatMap fun p => [p.1, p.2]).map DihedralGroup.sr : Multiset _) ∧
                L.prod = DihedralGroup.r (Multiplicative.toAdd xs'.prod) ∧
                (xs'.any (· ≠ 1) = true → L ≠ []) := by
            intro xs'
            induction xs' with
            | nil =>
              intro ps hfor
              cases ps with
              | nil => exact ⟨[], by simp, by simp, by simp⟩
              | cons _ _ => simp at hfor
            | @cons x rest ih =>
              intro ps hfor
              cases ps with
              | nil => simp at hfor
              | cons p₀ ps' =>
                simp only [List.map_cons, List.forall₂_cons] at hfor
                obtain ⟨L', hL'le, hL'prod, hL'ne⟩ := ih ps' hfor.2
                by_cases hx1 : x = 1
                · subst hx1
                  refine ⟨L', hL'le.trans ?_, ?_, ?_⟩
                  · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
                      ← Multiset.cons_coe, ← Multiset.singleton_add, ← add_assoc]
                    exact Multiset.le_add_left _ _
                  · simpa using hL'prod
                  · intro hany
                    apply hL'ne
                    simpa using hany
                · have hx_cases : x = Multiplicative.ofAdd (p₀.2 - p₀.1) ∨
                      x = Multiplicative.ofAdd (p₀.1 - p₀.2) := by
                    simpa [hx1] using hfor.1
                  rcases hx_cases with rfl | rfl
                  · refine ⟨DihedralGroup.sr p₀.1 :: DihedralGroup.sr p₀.2 :: L', ?_, ?_, ?_⟩
                    · simp only [List.flatMap_cons, List.map_cons, List.map_append,
                        List.cons_append, ← Multiset.cons_coe]
                      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ hL'le)
                    · rw [List.prod_cons, List.prod_cons, List.prod_cons, hL'prod, ← mul_assoc,
                        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, toAdd_mul, toAdd_ofAdd]
                    · intro _; simp
                  · refine ⟨DihedralGroup.sr p₀.2 :: DihedralGroup.sr p₀.1 :: L', ?_, ?_, ?_⟩
                    · simp only [List.flatMap_cons, List.map_cons, List.map_append,
                        List.cons_append, ← Multiset.cons_coe]
                      rw [Multiset.cons_swap (DihedralGroup.sr p₀.2) (DihedralGroup.sr p₀.1)]
                      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ hL'le)
                    · rw [List.prod_cons, List.prod_cons, List.prod_cons, hL'prod, ← mul_assoc,
                        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, toAdd_mul, toAdd_ofAdd]
                    · intro _; simp
          obtain ⟨L_R, hL_R_le, hL_R_prod, hL_R_ne⟩ := lift_R xs_R R_list hxs_R
          obtain ⟨L_F, hL_F_le, hL_F_prod, hL_F_ne⟩ := lift_F xs_F pairs hxs_F
          let L := L_R ++ L_F
          have hL_le : (L : Multiset (DihedralGroup n)) ≤ S := by
            rw [← rotPart_add_refPart S]
            have hR_sub : (L_R : Multiset (DihedralGroup n)) ≤ (rotPart S).map DihedralGroup.r := by
              rwa [← hR_list]
            have hF_sub : (L_F : Multiset (DihedralGroup n)) ≤ (refPart S).map DihedralGroup.sr := by
              refine hL_F_le.trans ?_
              rw [← hsplit, ← Multiset.map_coe]
              exact Multiset.map_le_map (Multiset.le_add_right _ _)
            simpa [L] using add_le_add hR_sub hF_sub
          have hL_prod : L.prod = 1 := by
            dsimp [L]
            rw [List.prod_append, hL_R_prod, hL_F_prod, DihedralGroup.r_mul_r]
            have hxs_prod : xs_R.prod * xs_F.prod = 1 := by
              rw [← List.prod_append, ← hxs_split, hprod]
            have hadd0 : Multiplicative.toAdd xs_R.prod + Multiplicative.toAdd xs_F.prod = 0 := by
              rw [← toAdd_mul, hxs_prod, toAdd_one]
            rw [hadd0, DihedralGroup.r_zero]
          have hL_ne : (L : Multiset (DihedralGroup n)) ≠ 0 := by
            have hx₀split : x₀ ∈ xs_R ∨ x₀ ∈ xs_F := by
              rw [← List.mem_append, ← hxs_split]
              exact hx₀mem
            intro h0
            have hLnil : L = [] := by
              simpa [L] using congrArg Multiset.card h0
            rcases List.append_eq_nil_iff.mp hLnil with ⟨hLR0, hLF0⟩
            rcases hx₀split with h | h
            · exact hL_R_ne (List.any_eq_true.mpr ⟨x₀, h, by simpa using hx₀ne⟩) hLR0
            · exact hL_F_ne (List.any_eq_true.mpr ⟨x₀, h, by simpa using hx₀ne⟩) hLF0
          exact ⟨(L : Multiset (DihedralGroup n)), hL_le, hL_ne, ⟨L, rfl, hL_prod⟩⟩

/-- **Small Davenport Constant of All Dihedral Groups**: `d(D_n) = n` for all `n ≥ 1`. -/
theorem smallDavenport_dihedral (n : ℕ) [NeZero n] :
    smallDavenport (DihedralGroup n) = n :=
  le_antisymm (smallDavenport_dihedral_le n) (smallDavenport_dihedral_ge n)

/-- `s(D_n) = n + 1` for all `n ≥ 1`. -/
theorem sConst_dihedral (n : ℕ) [NeZero n] :
    sConst (DihedralGroup n) = n + 1 := by
  rw [sConst_eq_smallDavenport_add_one, smallDavenport_dihedral]

end DihedralSmallDavenport

section DihedralGaoPartial

/-- **General Dihedral Partial Result (Small Reflection Count)**:
For every `n ≥ 1`, any multiset `S` of size `3 * n` over `DihedralGroup n` with at most `1`
reflection has a product-one submultiset of size `2 * n`. -/
theorem gao_dihedral_small_reflections (n : ℕ) [NeZero n] {S : Multiset (DihedralGroup n)}
    (hScard : S.card = 3 * n) (hF : (refPart S).card ≤ 1) :
    HasLenProductOneSubseq (2 * n) S := by
  have hRcard : 3 * n - 1 ≤ (rotPart S).card := by
    have := rotPart_card_add_refPart_card S
    omega
  let R' : Multiset (Multiplicative (ZMod n)) := (rotPart S).map Multiplicative.ofAdd
  have hsPrime_ZMod : sPrimeConst (Multiplicative (ZMod n)) ≤ 2 * n - 1 := by
    rw [gao_theorem_abelian]
    have hle := sConst_le_card (G := Multiplicative (ZMod n))
    have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by simp [ZMod.card]
    omega
  have hR1 : sPrimeConst (Multiplicative (ZMod n)) ≤ R'.card := by
    have hn : 0 < n := NeZero.pos n
    dsimp [R']
    rw [Multiset.card_map]
    omega
  obtain ⟨U₁, hU₁le, hU₁card, hU₁prod⟩ := sPrimeConst_spec hR1
  have hcard_ZMod : Fintype.card (Multiplicative (ZMod n)) = n := by simp [ZMod.card]
  rw [hcard_ZMod] at hU₁card
  have hR2 : sPrimeConst (Multiplicative (ZMod n)) ≤ (R' - U₁).card := by
    rw [Multiset.card_sub hU₁le, hU₁card]
    dsimp [R']
    rw [Multiset.card_map]
    omega
  obtain ⟨U₂, hU₂le, hU₂card, hU₂prod⟩ := sPrimeConst_spec hR2
  rw [hcard_ZMod] at hU₂card
  have hU_le_R' : U₁ + U₂ ≤ R' := by
    have h1 := add_le_add (le_refl U₁) hU₂le
    have h2 : U₁ + (R' - U₁) = R' := by rw [add_comm, Multiset.sub_add_cancel hU₁le]
    exact h1.trans_eq h2
  let T : Multiset (DihedralGroup n) := (U₁ + U₂).map (dihedralRotHom n)
  have hTle : T ≤ S := by
    have h1 : T ≤ R'.map (dihedralRotHom n) := Multiset.map_le_map hU_le_R'
    have h2 : R'.map (dihedralRotHom n) = (rotPart S).map DihedralGroup.r := by
      dsimp [R']
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => rfl
    rw [h2] at h1
    exact h1.trans (rotPart_map_r_le S)
  have hTcard : T.card = 2 * n := by
    simp [T, hU₁card, hU₂card]
    omega
  exact ⟨T, hTle, hTcard, isProductOne_map_monoidHom (dihedralRotHom n)
    (isProductOne_add hU₁prod hU₂prod)⟩

private theorem multiset_count_sum_zmod (n : ℕ) [NeZero n] (F : Multiset (ZMod n)) :
    ∑ a : ZMod n, F.count a = F.card := by
  induction F using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have hcnt : ∑ x : ZMod n, (a ::ₘ s).count x =
        ∑ x : ZMod n, (s.count x + if x = a then 1 else 0) :=
      Finset.sum_congr rfl fun x _ => by rw [Multiset.count_cons]
    rw [hcnt, Finset.sum_add_distrib, ih, Multiset.card_cons]
    have h1 : (∑ x : ZMod n, if x = a then 1 else 0) = 1 := by simp
    omega

/-- **General Dihedral Partial Result (Many Reflections)**:
For every `n ≥ 1`, any multiset `S` of size `3 * n` over `DihedralGroup n` with at least `3 * n - 1`
reflections has a product-one submultiset of size `2 * n`. -/
theorem gao_dihedral_many_reflections (n : ℕ) [NeZero n] {S : Multiset (DihedralGroup n)}
    (hF : 3 * n - 1 ≤ (refPart S).card) :
    HasLenProductOneSubseq (2 * n) S := by
  have hF_sum : ∑ a : ZMod n, (refPart S).count a = (refPart S).card :=
    multiset_count_sum_zmod n (refPart S)
  have h2q : (refPart S).card ≤ n + 2 * ∑ a : ZMod n, ((refPart S).count a / 2) := by
    rw [← hF_sum]
    have hpt : ∀ a : ZMod n, (refPart S).count a ≤ 1 + 2 * ((refPart S).count a / 2) := fun a => by omega
    calc
      ∑ a : ZMod n, (refPart S).count a ≤ ∑ a : ZMod n, (1 + 2 * ((refPart S).count a / 2)) :=
        Finset.sum_le_sum fun a _ => hpt a
      _ = ∑ _a : ZMod n, 1 + ∑ a : ZMod n, 2 * ((refPart S).count a / 2) := Finset.sum_add_distrib
      _ = n + 2 * ∑ a : ZMod n, ((refPart S).count a / 2) := by
        simp [Finset.mul_sum, ZMod.card]
  have hq_ge : n ≤ ∑ a : ZMod n, ((refPart S).count a / 2) := by omega
  have hex_pairs : ∀ (s : Finset (ZMod n)) (k : ℕ),
      k ≤ ∑ a ∈ s, ((refPart S).count a / 2) →
      ∃ T : Multiset (DihedralGroup n),
        (∀ g ∈ T, ∃ a ∈ s, g = DihedralGroup.sr a) ∧
        (∀ a : ZMod n, T.count (DihedralGroup.sr a) ≤ (refPart S).count a) ∧
        T.card = 2 * k ∧ IsProductOne T := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro k hk
      simp only [Finset.sum_empty, Nat.le_zero] at hk
      subst hk
      exact ⟨0, by simp, by simp, by simp, isProductOne_zero⟩
    | @insert a s ha ih =>
      intro k hk
      rw [Finset.sum_insert ha] at hk
      let q := min k ((refPart S).count a / 2)
      have hrem : k - q ≤ ∑ b ∈ s, ((refPart S).count b / 2) := by omega
      obtain ⟨T', hT'supp, hT'cnt, hT'card, hT'prod⟩ := ih (k - q) hrem
      let Pa : Multiset (DihedralGroup n) := Multiset.replicate (2 * q) (DihedralGroup.sr a)
      have hPa_prod : IsProductOne Pa := by
        refine ⟨List.replicate (2 * q) (DihedralGroup.sr a),
          Multiset.coe_replicate (2 * q) (DihedralGroup.sr a), ?_⟩
        clear hT'supp hT'cnt hT'card hT'prod hrem hk hq_ge h2q hF_sum hF
        induction q with
        | zero => simp
        | succ m ihm =>
          rw [Nat.mul_succ, add_comm (2 * m) 2, List.replicate_add, List.prod_append, ihm, mul_one]
          simp [DihedralGroup.sr_mul_sr]
      refine ⟨Pa + T', ?_, ?_, ?_, isProductOne_add hPa_prod hT'prod⟩
      · intro g hg
        rcases Multiset.mem_add.mp hg with hPa | hT'
        · have hga : g = DihedralGroup.sr a := (Multiset.mem_replicate.mp hPa).2
          exact ⟨a, Finset.mem_insert_self a s, hga⟩
        · obtain ⟨b, hb, hgb⟩ := hT'supp g hT'
          exact ⟨b, Finset.mem_insert_of_mem hb, hgb⟩
      · intro b
        rw [Multiset.count_add]
        by_cases hba : b = a
        · subst hba
          have hT'0 : T'.count (DihedralGroup.sr b) = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem
            obtain ⟨c, hc, hbc⟩ := hT'supp _ hmem
            have hcb : b = c := DihedralGroup.sr.inj hbc
            subst hcb
            exact ha hc
          have hPa_cnt : Pa.count (DihedralGroup.sr b) = 2 * q := by
            simp [Pa]
          rw [hPa_cnt, hT'0]
          omega
        · have hPa0 : Pa.count (DihedralGroup.sr b) = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem
            have hba' : DihedralGroup.sr b = DihedralGroup.sr a := (Multiset.mem_replicate.mp hmem).2
            exact hba (DihedralGroup.sr.inj hba')
          rw [hPa0, zero_add]
          exact hT'cnt b
      · simp [Pa, hT'card]
        omega
  obtain ⟨T, hTsupp, hTcnt, hTcard, hTprod⟩ := hex_pairs Finset.univ n hq_ge
  have hTle_ref : T ≤ (refPart S).map DihedralGroup.sr := by
    rw [Multiset.le_iff_count]
    intro g
    cases g with
    | r x =>
      have hg0 : T.count (DihedralGroup.r x) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨a, _, ha⟩ := hTsupp _ hmem
        cases ha
      simp [hg0]
    | sr a =>
      have hmap : ((refPart S).map DihedralGroup.sr).count (DihedralGroup.sr a) =
          (refPart S).count a :=
        multiset_count_map_of_inj DihedralGroup.sr (fun _ _ h => DihedralGroup.sr.inj h) (refPart S) a
      rw [hmap]
      exact hTcnt a
  exact ⟨T, hTle_ref.trans (refPart_map_sr_le S), hTcard, hTprod⟩

end DihedralGaoPartial

section DihedralThree

/-- Automorphism of `DihedralGroup 3` negating indices (`r x ↦ r (-x)`, `sr a ↦ sr (-a)`),
swapping `r 1` and `r 2` while fixing `r 0`. -/
def dihedral3InvRot : DihedralGroup 3 →* DihedralGroup 3 where
  toFun
    | DihedralGroup.r x => DihedralGroup.r (-x)
    | DihedralGroup.sr a => DihedralGroup.sr (-a)
  map_one' := by
    change DihedralGroup.r (-(0 : ZMod 3)) = 1
    simp [DihedralGroup.r_zero]
  map_mul' x y := by
    cases x <;> cases y <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring_nf

/-- Inner automorphism of `DihedralGroup 3` conjugating by `r 1` (`g ↦ r 1 * g * (r 1)⁻¹`),
fixing every rotation and cyclically shifting reflections `sr a ↦ sr (a + 1)`. -/
def dihedral3ConjR1 : DihedralGroup 3 →* DihedralGroup 3 where
  toFun g := DihedralGroup.r 1 * g * (DihedralGroup.r 1)⁻¹
  map_one' := by simp
  map_mul' x y := by group

private theorem d3_block_r0 : IsProductOne ({DihedralGroup.r (0 : ZMod 3)} : Multiset _) :=
  ⟨[DihedralGroup.r 0], rfl, by simp⟩

private theorem d3_block_r12 : IsProductOne ({DihedralGroup.r (1 : ZMod 3), DihedralGroup.r 2} : Multiset _) :=
  ⟨[DihedralGroup.r 1, DihedralGroup.r 2], coe_pair_eq _ _, by
    simp [DihedralGroup.r_mul_r]; decide⟩

private theorem d3_block_saa (a : ZMod 3) :
    IsProductOne ({DihedralGroup.sr a, DihedralGroup.sr a} : Multiset _) :=
  ⟨[DihedralGroup.sr a, DihedralGroup.sr a], coe_pair_eq _ _, by simp⟩

private theorem d3_block_r111 :
    IsProductOne (Multiset.replicate 3 (DihedralGroup.r (1 : ZMod 3))) :=
  ⟨List.replicate 3 (DihedralGroup.r 1), Multiset.coe_replicate 3 (DihedralGroup.r 1), by
    simp; decide⟩

private theorem d3_block_sabr (a b c : ZMod 3) (hab : a ≠ b) (hc : c ≠ 0) :
    IsProductOne ({DihedralGroup.sr a, DihedralGroup.sr b, DihedralGroup.r c} : Multiset _) := by
  have hz3 : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → (x + y = 0 ∨ (-x) + y = 0) := by decide
  rcases hz3 (b - a) c (sub_ne_zero.mpr hab.symm) hc with h1 | h2
  · refine ⟨[DihedralGroup.sr a, DihedralGroup.sr b, DihedralGroup.r c], ?_, ?_⟩
    · simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.insert_eq_cons]
      rfl
    · rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc,
        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, h1, DihedralGroup.r_zero]
  · refine ⟨[DihedralGroup.sr b, DihedralGroup.sr a, DihedralGroup.r c], ?_, ?_⟩
    · simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]
      ac_rfl
    · have h2' : (a - b) + c = 0 := by simpa [neg_sub] using h2
      rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc,
        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, h2', DihedralGroup.r_zero]

private theorem d3_block_saasbc (a b c : ZMod 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsProductOne ({DihedralGroup.sr a, DihedralGroup.sr a, DihedralGroup.sr b, DihedralGroup.sr c} : Multiset _) := by
  refine ⟨[DihedralGroup.sr a, DihedralGroup.sr b, DihedralGroup.sr a, DihedralGroup.sr c], ?_, ?_⟩
  · simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    ac_rfl
  · have hz3 : ∀ x y z : ZMod 3, x ≠ y → x ≠ z → y ≠ z → (y - x) + (z - x) = 0 := by decide
    have hsum : (b - a) + (c - a) = 0 := hz3 a b c hab hac hbc
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc,
      DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
    rw [hsum, DihedralGroup.r_zero]

private theorem d3_block_rrcss (c a : ZMod 3) :
    IsProductOne ({DihedralGroup.r c, DihedralGroup.r c, DihedralGroup.sr a, DihedralGroup.sr a} : Multiset _) := by
  refine ⟨[DihedralGroup.r c, DihedralGroup.sr a, DihedralGroup.r c, DihedralGroup.sr a], ?_, ?_⟩
  · simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    ac_rfl
  · calc
      ([DihedralGroup.r c, DihedralGroup.sr a, DihedralGroup.r c, DihedralGroup.sr a] :
          List (DihedralGroup 3)).prod
        = (DihedralGroup.r c * DihedralGroup.sr a) * (DihedralGroup.r c * DihedralGroup.sr a) := by
          simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      _ = DihedralGroup.sr (a - c) * DihedralGroup.sr (a - c) := by
          simp [DihedralGroup.r_mul_sr]
      _ = 1 := by simp [DihedralGroup.sr_mul_sr]

private theorem d3_block_rrrrss (a : ZMod 3) :
    IsProductOne (Multiset.replicate 4 (DihedralGroup.r (1 : ZMod 3)) +
      {DihedralGroup.sr a, DihedralGroup.sr a}) := by
  refine ⟨[DihedralGroup.r 1, DihedralGroup.r 1, DihedralGroup.sr a,
      DihedralGroup.r 1, DihedralGroup.r 1, DihedralGroup.sr a], ?_, ?_⟩
  · simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
      ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
    ac_rfl
  · calc
      ([DihedralGroup.r 1, DihedralGroup.r 1, DihedralGroup.sr a,
          DihedralGroup.r 1, DihedralGroup.r 1, DihedralGroup.sr a] :
          List (DihedralGroup 3)).prod
        = (DihedralGroup.r 1 * DihedralGroup.r 1 * DihedralGroup.sr a) *
            (DihedralGroup.r 1 * DihedralGroup.r 1 * DihedralGroup.sr a) := by
          simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      _ = DihedralGroup.sr (a - (1 + 1)) * DihedralGroup.sr (a - (1 + 1)) := by
          simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr]
      _ = 1 := by simp [DihedralGroup.sr_mul_sr]

private theorem zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private theorem d3_elem_cases (g : DihedralGroup 3) :
    g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 2 ∨
    g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 1 ∨ g = DihedralGroup.sr 2 := by
  cases g with
  | r x =>
    rcases zmod3_cases x with rfl | rfl | rfl <;> simp
  | sr a =>
    rcases zmod3_cases a with rfl | rfl | rfl <;> simp

private theorem d3_count_sum (S : Multiset (DihedralGroup 3)) :
    S.count (DihedralGroup.r 0) + S.count (DihedralGroup.r 1) + S.count (DihedralGroup.r 2) +
    S.count (DihedralGroup.sr 0) + S.count (DihedralGroup.sr 1) + S.count (DihedralGroup.sr 2) =
    S.card := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons g s ih =>
    have hr12 : (DihedralGroup.r (1 : ZMod 3)) ≠ DihedralGroup.r 2 := by decide
    have hr10 : (DihedralGroup.r (1 : ZMod 3)) ≠ DihedralGroup.r 0 := by decide
    have hr20 : (DihedralGroup.r (2 : ZMod 3)) ≠ DihedralGroup.r 0 := by decide
    have hs01 : (DihedralGroup.sr (0 : ZMod 3)) ≠ DihedralGroup.sr 1 := by decide
    have hs02 : (DihedralGroup.sr (0 : ZMod 3)) ≠ DihedralGroup.sr 2 := by decide
    have hs12 : (DihedralGroup.sr (1 : ZMod 3)) ≠ DihedralGroup.sr 2 := by decide
    have hrs : ∀ x a : ZMod 3, DihedralGroup.r x ≠ DihedralGroup.sr a := fun _ _ h => by cases h
    rcases d3_elem_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Multiset.count_cons, Multiset.card_cons, ↓reduceIte,
        ite_eq_right (fun h => absurd h hr12), ite_eq_right (fun h => absurd h hr12.symm),
        ite_eq_right (fun h => absurd h hr10), ite_eq_right (fun h => absurd h hr10.symm),
        ite_eq_right (fun h => absurd h hr20), ite_eq_right (fun h => absurd h hr20.symm),
        ite_eq_right (fun h => absurd h hs01), ite_eq_right (fun h => absurd h hs01.symm),
        ite_eq_right (fun h => absurd h hs02), ite_eq_right (fun h => absurd h hs02.symm),
        ite_eq_right (fun h => absurd h hs12), ite_eq_right (fun h => absurd h hs12.symm),
        ite_eq_right (fun h => absurd h (hrs _ _)), ite_eq_right (fun h => absurd h (hrs _ _).symm)] <;>
      omega

private theorem d3_isProductOne_replicate_r0 (k : ℕ) :
    IsProductOne (Multiset.replicate k (DihedralGroup.r (0 : ZMod 3))) := by
  rw [DihedralGroup.r_zero]
  exact isProductOne_replicate_one k

private theorem d3_isProductOne_replicate_r12 (k : ℕ) :
    IsProductOne (Multiset.replicate k (DihedralGroup.r (1 : ZMod 3)) +
      Multiset.replicate k (DihedralGroup.r 2)) := by
  induction k with
  | zero => simp [isProductOne_zero]
  | succ m ih =>
    have heq : Multiset.replicate (m + 1) (DihedralGroup.r (1 : ZMod 3)) +
        Multiset.replicate (m + 1) (DihedralGroup.r 2) =
        {DihedralGroup.r 1, DihedralGroup.r 2} +
          (Multiset.replicate m (DihedralGroup.r 1) + Multiset.replicate m (DihedralGroup.r 2)) := by
      simp only [Multiset.replicate_succ, Multiset.insert_eq_cons]
      simp only [← Multiset.singleton_add]
      ac_rfl
    rw [heq]
    exact isProductOne_add d3_block_r12 ih

private theorem d3_isProductOne_replicate_even_sr (a : ZMod 3) (k : ℕ) :
    IsProductOne (Multiset.replicate (2 * k) (DihedralGroup.sr a)) := by
  induction k with
  | zero => simp [isProductOne_zero]
  | succ m ih =>
    have heq : Multiset.replicate (2 * (m + 1)) (DihedralGroup.sr a) =
        {DihedralGroup.sr a, DihedralGroup.sr a} +
          Multiset.replicate (2 * m) (DihedralGroup.sr a) := by
      rw [Nat.mul_succ, add_comm (2 * m) 2, Multiset.replicate_add]
      congr 1
    rw [heq]
    exact isProductOne_add (d3_block_saa a) ih

private noncomputable def d3OfCounts (a0 a1 a2 b0 b1 b2 : ℕ) : Multiset (DihedralGroup 3) :=
  Multiset.replicate a0 (DihedralGroup.r 0) +
  Multiset.replicate a1 (DihedralGroup.r 1) +
  Multiset.replicate a2 (DihedralGroup.r 2) +
  Multiset.replicate b0 (DihedralGroup.sr 0) +
  Multiset.replicate b1 (DihedralGroup.sr 1) +
  Multiset.replicate b2 (DihedralGroup.sr 2)

private theorem d3OfCounts_card (a0 a1 a2 b0 b1 b2 : ℕ) :
    (d3OfCounts a0 a1 a2 b0 b1 b2).card = a0 + a1 + a2 + b0 + b1 + b2 := by
  simp [d3OfCounts]

private theorem d3OfCounts_count (a0 a1 a2 b0 b1 b2 : ℕ) :
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.r 0) = a0 ∧
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.r 1) = a1 ∧
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.r 2) = a2 ∧
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.sr 0) = b0 ∧
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.sr 1) = b1 ∧
    (d3OfCounts a0 a1 a2 b0 b1 b2).count (DihedralGroup.sr 2) = b2 := by
  have hr12 : (DihedralGroup.r (1 : ZMod 3)) ≠ DihedralGroup.r 2 := by decide
  have hr10 : (DihedralGroup.r (1 : ZMod 3)) ≠ DihedralGroup.r 0 := by decide
  have hr20 : (DihedralGroup.r (2 : ZMod 3)) ≠ DihedralGroup.r 0 := by decide
  have hs01 : (DihedralGroup.sr (0 : ZMod 3)) ≠ DihedralGroup.sr 1 := by decide
  have hs02 : (DihedralGroup.sr (0 : ZMod 3)) ≠ DihedralGroup.sr 2 := by decide
  have hs12 : (DihedralGroup.sr (1 : ZMod 3)) ≠ DihedralGroup.sr 2 := by decide
  have hrs : ∀ x a : ZMod 3, DihedralGroup.r x ≠ DihedralGroup.sr a := fun _ _ h => by cases h
  simp only [d3OfCounts, Multiset.count_add, Multiset.count_replicate, ↓reduceIte,
    ite_eq_right (fun h => absurd h hr12), ite_eq_right (fun h => absurd h hr12.symm),
    ite_eq_right (fun h => absurd h hr10), ite_eq_right (fun h => absurd h hr10.symm),
    ite_eq_right (fun h => absurd h hr20), ite_eq_right (fun h => absurd h hr20.symm),
    ite_eq_right (fun h => absurd h hs01), ite_eq_right (fun h => absurd h hs01.symm),
    ite_eq_right (fun h => absurd h hs02), ite_eq_right (fun h => absurd h hs02.symm),
    ite_eq_right (fun h => absurd h hs12), ite_eq_right (fun h => absurd h hs12.symm),
    ite_eq_right (fun h => absurd h (hrs _ _)), ite_eq_right (fun h => absurd h (hrs _ _).symm)]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem d3OfCounts_le (S : Multiset (DihedralGroup 3)) {a0 a1 a2 b0 b1 b2 : ℕ}
    (h0 : a0 ≤ S.count (DihedralGroup.r 0))
    (h1 : a1 ≤ S.count (DihedralGroup.r 1))
    (h2 : a2 ≤ S.count (DihedralGroup.r 2))
    (hs0 : b0 ≤ S.count (DihedralGroup.sr 0))
    (hs1 : b1 ≤ S.count (DihedralGroup.sr 1))
    (hs2 : b2 ≤ S.count (DihedralGroup.sr 2)) :
    d3OfCounts a0 a1 a2 b0 b1 b2 ≤ S := by
  obtain ⟨c0, c1, c2, cs0, cs1, cs2⟩ := d3OfCounts_count a0 a1 a2 b0 b1 b2
  rw [Multiset.le_iff_count]
  intro g
  rcases d3_elem_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem d3_exists_pair_multiset (S : Multiset (DihedralGroup 3)) (k : ℕ)
    (hk : k ≤ min (S.count (DihedralGroup.r 1)) (S.count (DihedralGroup.r 2)) +
      S.count (DihedralGroup.sr 0) / 2 +
      S.count (DihedralGroup.sr 1) / 2 +
      S.count (DihedralGroup.sr 2) / 2) :
    ∃ T : Multiset (DihedralGroup 3),
      T ≤ S ∧ T.card = 2 * k ∧ IsProductOne T := by
  let a := min k (min (S.count (DihedralGroup.r 1)) (S.count (DihedralGroup.r 2)))
  let b0 := min (k - a) (S.count (DihedralGroup.sr 0) / 2)
  let b1 := min (k - a - b0) (S.count (DihedralGroup.sr 1) / 2)
  let b2 := k - a - b0 - b1
  let T : Multiset (DihedralGroup 3) := d3OfCounts 0 a a (2 * b0) (2 * b1) (2 * b2)
  refine ⟨T, ?_, ?_, ?_⟩
  · apply d3OfCounts_le <;> omega
  · rw [d3OfCounts_card]; omega
  · simp only [T, d3OfCounts, Multiset.replicate_zero, zero_add]
    exact isProductOne_add (isProductOne_add (isProductOne_add
      (d3_isProductOne_replicate_r12 a) (d3_isProductOne_replicate_even_sr 0 b0))
      (d3_isProductOne_replicate_even_sr 1 b1))
      (d3_isProductOne_replicate_even_sr 2 b2)

private theorem d3_extend_with_counts (S : Multiset (DihedralGroup 3))
    (a0 a1 a2 b0 b1 b2 k : ℕ)
    (h0 : a0 ≤ S.count (DihedralGroup.r 0))
    (h1 : a1 ≤ S.count (DihedralGroup.r 1))
    (h2 : a2 ≤ S.count (DihedralGroup.r 2))
    (hs0 : b0 ≤ S.count (DihedralGroup.sr 0))
    (hs1 : b1 ≤ S.count (DihedralGroup.sr 1))
    (hs2 : b2 ≤ S.count (DihedralGroup.sr 2))
    (hcard : a0 + a1 + a2 + b0 + b1 + b2 + 2 * k = 6)
    (hB_prod : IsProductOne (d3OfCounts a0 a1 a2 b0 b1 b2))
    (hk : k ≤ min (S.count (DihedralGroup.r 1) - a1) (S.count (DihedralGroup.r 2) - a2) +
      (S.count (DihedralGroup.sr 0) - b0) / 2 +
      (S.count (DihedralGroup.sr 1) - b1) / 2 +
      (S.count (DihedralGroup.sr 2) - b2) / 2) :
    HasLenProductOneSubseq 6 S := by
  let B := d3OfCounts a0 a1 a2 b0 b1 b2
  have hB_le : B ≤ S := d3OfCounts_le S h0 h1 h2 hs0 hs1 hs2
  obtain ⟨c0, c1, c2, cs0, cs1, cs2⟩ := d3OfCounts_count a0 a1 a2 b0 b1 b2
  have hk' : k ≤ min ((S - B).count (DihedralGroup.r 1)) ((S - B).count (DihedralGroup.r 2)) +
      (S - B).count (DihedralGroup.sr 0) / 2 +
      (S - B).count (DihedralGroup.sr 1) / 2 +
      (S - B).count (DihedralGroup.sr 2) / 2 := by
    simp only [Multiset.count_sub, B, c1, c2, cs0, cs1, cs2]
    exact hk
  obtain ⟨T, hTle, hTcard, hTprod⟩ := d3_exists_pair_multiset (S - B) k hk'
  refine ⟨B + T, ?_, ?_, isProductOne_add hB_prod hTprod⟩
  · have h1 := add_le_add (le_refl B) hTle
    rwa [add_comm B (S - B), Multiset.sub_add_cancel hB_le] at h1
  · simp [B, d3OfCounts_card, hTcard, hcard]

private theorem d3OfCounts_r1_s00_prod :
    IsProductOne (d3OfCounts 0 2 0 2 0 0) := by
  have heq : d3OfCounts 0 2 0 2 0 0 =
      {DihedralGroup.r 1, DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 0} := by
    simp only [d3OfCounts, Multiset.replicate_zero, Multiset.replicate_succ,
      zero_add, add_zero, Multiset.insert_eq_cons]
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [heq]; exact d3_block_rrcss 1 0

private theorem d3OfCounts_s0012_prod :
    IsProductOne (d3OfCounts 0 0 0 2 1 1) := by
  have heq : d3OfCounts 0 0 0 2 1 1 =
      {DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} := by
    simp only [d3OfCounts, Multiset.replicate_zero, Multiset.replicate_succ,
      zero_add, add_zero, Multiset.insert_eq_cons]
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [heq]; exact d3_block_saasbc 0 1 2 (by decide) (by decide) (by decide)

private theorem d3OfCounts_s01r1_prod :
    IsProductOne (d3OfCounts 0 1 0 1 1 0) := by
  have heq : d3OfCounts 0 1 0 1 1 0 =
      {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.r 1} := by
    simp only [d3OfCounts, Multiset.replicate_zero, Multiset.replicate_one,
      zero_add, add_zero, Multiset.insert_eq_cons]
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [heq]; exact d3_block_sabr 0 1 1 (by decide) (by decide)

private theorem d3OfCounts_s02r1_prod :
    IsProductOne (d3OfCounts 0 1 0 1 0 1) := by
  have heq : d3OfCounts 0 1 0 1 0 1 =
      {DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.r 1} := by
    simp only [d3OfCounts, Multiset.replicate_zero, Multiset.replicate_one,
      zero_add, add_zero, Multiset.insert_eq_cons]
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [heq]; exact d3_block_sabr 0 2 1 (by decide) (by decide)

private def allLe : ℕ → (ℕ → Bool) → Bool
  | 0, P => P 0
  | n + 1, P => P (n + 1) && allLe n P

private theorem allLe_spec (n : ℕ) (P : ℕ → Bool) (h : allLe n P = true) :
    ∀ k ≤ n, P k = true := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact h
  | succ m ih =>
    intro k hk
    simp only [allLe, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact ih h.2 k (Nat.lt_succ_iff.mp hlt)
    · exact h.1

private def d3WlogOk (r0 r1 r2 s0 s1 s2 : ℕ) : Bool :=
  let p := s0 / 2 + s1 / 2 + s2 / 2
  Nat.ble 3 (r2 + p) ||
  (Nat.ble 2 r0 && Nat.ble 2 (r2 + p)) ||
  (Nat.ble 4 r0 && Nat.ble 1 (r2 + p)) ||
  Nat.ble 6 r0 ||
  Nat.ble 6 r1 ||
  (Nat.ble 3 r1 && Nat.ble 3 r0) ||
  (Nat.ble 4 r1 && Nat.ble 2 s0) ||
  (Nat.ble 2 r1 && Nat.ble 2 s0 &&
    Nat.ble 1 (min (r1 - 2) r2 + (s0 - 2) / 2 + s1 / 2 + s2 / 2)) ||
  (Nat.ble 2 r1 && Nat.ble 2 s0 && Nat.ble 2 r0) ||
  (Nat.ble 2 s0 && Nat.ble 1 s1 && Nat.ble 1 s2 &&
    Nat.ble 1 (r2 + (s0 - 2) / 2 + (s1 - 1) / 2 + (s2 - 1) / 2)) ||
  (Nat.ble 2 s0 && Nat.ble 1 s1 && Nat.ble 1 s2 && Nat.ble 2 r0) ||
  (Nat.ble 3 r1 && Nat.ble 1 r0 && Nat.ble 1 (min (r1 - 3) r2 + p)) ||
  (Nat.ble 4 r1 && Nat.ble 1 r2 && Nat.ble 1 r0) ||
  (Nat.ble 1 s0 && Nat.ble 1 s1 && Nat.ble 1 r1 && Nat.ble 3 r0) ||
  (Nat.ble 1 s0 && Nat.ble 1 s1 && Nat.ble 4 r1) ||
  (Nat.ble 1 s0 && Nat.ble 1 s1 && Nat.ble 1 r1 && Nat.ble 1 r0 &&
    Nat.ble 1 (min (r1 - 1) r2 + (s0 - 1) / 2 + (s1 - 1) / 2 + s2 / 2)) ||
  (Nat.ble 1 s0 && Nat.ble 1 s2 && Nat.ble 1 r1 && Nat.ble 3 r0) ||
  (Nat.ble 1 s0 && Nat.ble 1 s2 && Nat.ble 4 r1) ||
  (Nat.ble 1 s0 && Nat.ble 1 s2 && Nat.ble 1 r1 && Nat.ble 1 r0 &&
    Nat.ble 1 (min (r1 - 1) r2 + (s0 - 1) / 2 + s1 / 2 + (s2 - 1) / 2))

private theorem d3WlogOk_all :
    allLe 9 (fun r0 =>
      allLe (9 - r0) (fun r1 =>
        allLe (min r1 (9 - r0 - r1)) (fun r2 =>
          allLe (9 - r0 - r1 - r2) (fun s0 =>
            allLe (min s0 (9 - r0 - r1 - r2 - s0)) (fun s1 =>
              let s2 := 9 - r0 - r1 - r2 - s0 - s1
              !Nat.ble s2 s0 || d3WlogOk r0 r1 r2 s0 s1 s2))))) = true := by
  decide

private theorem d3WlogOk_true (r0 r1 r2 s0 s1 s2 : ℕ)
    (hsum : r0 + r1 + r2 + s0 + s1 + s2 = 9)
    (hr12 : r2 ≤ r1) (hs01 : s1 ≤ s0) (hs02 : s2 ≤ s0) :
    d3WlogOk r0 r1 r2 s0 s1 s2 = true := by
  have h1 := allLe_spec 9 _ d3WlogOk_all r0 (by omega)
  have h2 := allLe_spec (9 - r0) _ h1 r1 (by omega)
  have h3 := allLe_spec (min r1 (9 - r0 - r1)) _ h2 r2 (by omega)
  have h4 := allLe_spec (9 - r0 - r1 - r2) _ h3 s0 (by omega)
  have h5 := allLe_spec (min s0 (9 - r0 - r1 - r2 - s0)) _ h4 s1 (by omega)
  have hs2eq : 9 - r0 - r1 - r2 - s0 - s1 = s2 := by omega
  dsimp only at h5
  rw [hs2eq] at h5
  have hble : Nat.ble s2 s0 = true := Nat.ble_eq.mpr hs02
  simpa [hble] using h5

/-- Exhaustive verification of the automorphism-normalized `D₃` critical multisets (`r₂ ≤ r₁`,
`s₁, s₂ ≤ s₀`): `d3WlogOk` decomposes every `6`-tuple summing to `9` into a base product-one
block plus `k ∈ {0, 1, 2, 3}` disjoint length-`2` product-one pairs to reach length `6`. -/
private theorem d3_hasLen6_of_wlog (S : Multiset (DihedralGroup 3)) (hcard : S.card = 9)
    (hr12 : S.count (DihedralGroup.r 2) ≤ S.count (DihedralGroup.r 1))
    (hs01 : S.count (DihedralGroup.sr 1) ≤ S.count (DihedralGroup.sr 0))
    (hs02 : S.count (DihedralGroup.sr 2) ≤ S.count (DihedralGroup.sr 0)) :
    HasLenProductOneSubseq 6 S := by
  have hsum := d3_count_sum S
  rw [hcard] at hsum
  set r0 := S.count (DihedralGroup.r 0)
  set r1 := S.count (DihedralGroup.r 1)
  set r2 := S.count (DihedralGroup.r 2)
  set s0 := S.count (DihedralGroup.sr 0)
  set s1 := S.count (DihedralGroup.sr 1)
  set s2 := S.count (DihedralGroup.sr 2)
  have hok := d3WlogOk_true r0 r1 r2 s0 s1 s2 hsum hr12 hs01 hs02
  simp only [d3WlogOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  have hr12' : min (S.count (DihedralGroup.r 1)) (S.count (DihedralGroup.r 2)) =
      S.count (DihedralGroup.r 2) := Nat.min_eq_right hr12
  rcases hok with (((((((((((((((((hc1 | ⟨hr0_2, hp2⟩) | ⟨hr0_4, hp1⟩) | hr0_6) | hr1_6) |
    ⟨hr1_3, hr0_3⟩) | ⟨hr1_4, hs0_2⟩) | ⟨⟨hr1_2, hs0_2⟩, hp⟩) | ⟨⟨hr1_2, hs0_2⟩, hr0_2⟩) |
    ⟨⟨⟨hs0_2, hs1_1⟩, hs2_1⟩, hp⟩) | ⟨⟨⟨hs0_2, hs1_1⟩, hs2_1⟩, hr0_2⟩) |
    ⟨⟨hr1_3, hr0_1⟩, hp⟩) | ⟨⟨hr1_4, hr2_1⟩, hr0_1⟩) |
    ⟨⟨⟨hs0_1, hs1_1⟩, hr1_1⟩, hr0_3⟩) | ⟨⟨hs0_1, hs1_1⟩, hr1_4⟩) |
    ⟨⟨⟨⟨hs0_1, hs1_1⟩, hr1_1⟩, hr0_1⟩, hp⟩) |
    ⟨⟨⟨hs0_1, hs2_1⟩, hr1_1⟩, hr0_3⟩) | ⟨⟨hs0_1, hs2_1⟩, hr1_4⟩) |
    ⟨⟨⟨⟨hs0_1, hs2_1⟩, hr1_1⟩, hr0_1⟩, hp⟩
  · exact d3_extend_with_counts S 0 0 0 0 0 0 3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl (by simp [d3OfCounts, isProductOne_zero])
      (by
        dsimp only [r1, r2, s0, s1, s2] at hc1
        simpa only [Nat.sub_zero, hr12', add_assoc] using hc1)
  · exact d3_extend_with_counts S 2 0 0 0 0 0 2 hr0_2 (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by simpa [d3OfCounts] using d3_isProductOne_replicate_r0 2)
      (by
        dsimp only [r1, r2, s0, s1, s2] at hp2
        simpa only [Nat.sub_zero, hr12', add_assoc] using hp2)
  · exact d3_extend_with_counts S 4 0 0 0 0 0 1 hr0_4 (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by simpa [d3OfCounts] using d3_isProductOne_replicate_r0 4)
      (by
        dsimp only [r1, r2, s0, s1, s2] at hp1
        simpa only [Nat.sub_zero, hr12', add_assoc] using hp1)
  · exact d3_extend_with_counts S 6 0 0 0 0 0 0 hr0_6 (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by simpa [d3OfCounts] using d3_isProductOne_replicate_r0 6) (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 6 0 0 0 0 0 (Nat.zero_le _) hr1_6 (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 0 6 0 0 0 0 =
            Multiset.replicate 3 (DihedralGroup.r 1) + Multiset.replicate 3 (DihedralGroup.r 1) := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero, ← Multiset.replicate_add]
        rw [heq]; exact isProductOne_add d3_block_r111 d3_block_r111) (Nat.zero_le _)
  · exact d3_extend_with_counts S 3 3 0 0 0 0 0 hr0_3 hr1_3 (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 3 3 0 0 0 0 =
            Multiset.replicate 3 (DihedralGroup.r 0) + Multiset.replicate 3 (DihedralGroup.r 1) := by
          simp [d3OfCounts]
        rw [heq]; exact isProductOne_add (d3_isProductOne_replicate_r0 3) d3_block_r111) (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 4 0 2 0 0 0 (Nat.zero_le _) hr1_4 (Nat.zero_le _)
      hs0_2 (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 0 4 0 2 0 0 =
            Multiset.replicate 4 (DihedralGroup.r 1) + {DihedralGroup.sr 0, DihedralGroup.sr 0} := by
          simp [d3OfCounts, Multiset.replicate_succ, Multiset.insert_eq_cons]
        rw [heq]; exact d3_block_rrrrss 0) (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 2 0 2 0 0 1 (Nat.zero_le _) hr1_2 (Nat.zero_le _)
      hs0_2 (Nat.zero_le _) (Nat.zero_le _) rfl d3OfCounts_r1_s00_prod
      (by simpa only [Nat.sub_zero] using hp)
  · exact d3_extend_with_counts S 2 2 0 2 0 0 0 hr0_2 hr1_2 (Nat.zero_le _)
      hs0_2 (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 2 2 0 2 0 0 =
            Multiset.replicate 2 (DihedralGroup.r 0) + d3OfCounts 0 2 0 2 0 0 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 2) d3OfCounts_r1_s00_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 0 0 2 1 1 1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      hs0_2 hs1_1 hs2_1 rfl d3OfCounts_s0012_prod
      (by
        dsimp only [r1, r2, s0, s1, s2] at hp
        simpa only [Nat.sub_zero, hr12'] using hp)
  · exact d3_extend_with_counts S 2 0 0 2 1 1 0 hr0_2 (Nat.zero_le _) (Nat.zero_le _)
      hs0_2 hs1_1 hs2_1 rfl
      (by
        have heq : d3OfCounts 2 0 0 2 1 1 =
            Multiset.replicate 2 (DihedralGroup.r 0) + d3OfCounts 0 0 0 2 1 1 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 2) d3OfCounts_s0012_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 1 3 0 0 0 0 1 hr0_1 hr1_3 (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 1 3 0 0 0 0 =
            Multiset.replicate 1 (DihedralGroup.r 0) + Multiset.replicate 3 (DihedralGroup.r 1) := by
          simp [d3OfCounts]
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 1) d3_block_r111)
      (by simpa only [Nat.sub_zero, add_assoc] using hp)
  · exact d3_extend_with_counts S 1 4 1 0 0 0 0 hr0_1 hr1_4 hr2_1
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 1 4 1 0 0 0 =
            Multiset.replicate 1 (DihedralGroup.r 0) +
              Multiset.replicate 3 (DihedralGroup.r 1) +
              (Multiset.replicate 1 (DihedralGroup.r 1) + Multiset.replicate 1 (DihedralGroup.r 2)) := by
          have h31 : Multiset.replicate 4 (DihedralGroup.r (1 : ZMod 3)) =
              Multiset.replicate 3 (DihedralGroup.r 1) + Multiset.replicate 1 (DihedralGroup.r 1) := by
            rw [← Multiset.replicate_add]
          simp only [d3OfCounts, Multiset.replicate_zero, add_zero, h31, add_assoc]
        rw [heq]
        exact isProductOne_add (isProductOne_add (d3_isProductOne_replicate_r0 1) d3_block_r111)
          (d3_isProductOne_replicate_r12 1))
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 3 1 0 1 1 0 0 hr0_3 hr1_1 (Nat.zero_le _)
      hs0_1 hs1_1 (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 3 1 0 1 1 0 =
            Multiset.replicate 3 (DihedralGroup.r 0) + d3OfCounts 0 1 0 1 1 0 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 3) d3OfCounts_s01r1_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 4 0 1 1 0 0 (Nat.zero_le _) hr1_4 (Nat.zero_le _)
      hs0_1 hs1_1 (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 0 4 0 1 1 0 =
            Multiset.replicate 3 (DihedralGroup.r 1) + d3OfCounts 0 1 0 1 1 0 := by
          have h31 : Multiset.replicate 4 (DihedralGroup.r (1 : ZMod 3)) =
              Multiset.replicate 3 (DihedralGroup.r 1) + Multiset.replicate 1 (DihedralGroup.r 1) := by
            rw [← Multiset.replicate_add]
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero, h31, add_assoc]
        rw [heq]
        exact isProductOne_add d3_block_r111 d3OfCounts_s01r1_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 1 1 0 1 1 0 1 hr0_1 hr1_1 (Nat.zero_le _)
      hs0_1 hs1_1 (Nat.zero_le _) rfl
      (by
        have heq : d3OfCounts 1 1 0 1 1 0 =
            Multiset.replicate 1 (DihedralGroup.r 0) + d3OfCounts 0 1 0 1 1 0 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 1) d3OfCounts_s01r1_prod)
      (by simpa only [Nat.sub_zero] using hp)
  · exact d3_extend_with_counts S 3 1 0 1 0 1 0 hr0_3 hr1_1 (Nat.zero_le _)
      hs0_1 (Nat.zero_le _) hs2_1 rfl
      (by
        have heq : d3OfCounts 3 1 0 1 0 1 =
            Multiset.replicate 3 (DihedralGroup.r 0) + d3OfCounts 0 1 0 1 0 1 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 3) d3OfCounts_s02r1_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 0 4 0 1 0 1 0 (Nat.zero_le _) hr1_4 (Nat.zero_le _)
      hs0_1 (Nat.zero_le _) hs2_1 rfl
      (by
        have heq : d3OfCounts 0 4 0 1 0 1 =
            Multiset.replicate 3 (DihedralGroup.r 1) + d3OfCounts 0 1 0 1 0 1 := by
          have h31 : Multiset.replicate 4 (DihedralGroup.r (1 : ZMod 3)) =
              Multiset.replicate 3 (DihedralGroup.r 1) + Multiset.replicate 1 (DihedralGroup.r 1) := by
            rw [← Multiset.replicate_add]
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero, h31, add_assoc]
        rw [heq]
        exact isProductOne_add d3_block_r111 d3OfCounts_s02r1_prod)
      (Nat.zero_le _)
  · exact d3_extend_with_counts S 1 1 0 1 0 1 1 hr0_1 hr1_1 (Nat.zero_le _)
      hs0_1 (Nat.zero_le _) hs2_1 rfl
      (by
        have heq : d3OfCounts 1 1 0 1 0 1 =
            Multiset.replicate 1 (DihedralGroup.r 0) + d3OfCounts 0 1 0 1 0 1 := by
          simp only [d3OfCounts, Multiset.replicate_zero, zero_add, add_zero]
          ac_rfl
        rw [heq]
        exact isProductOne_add (d3_isProductOne_replicate_r0 1) d3OfCounts_s02r1_prod)
      (by simpa only [Nat.sub_zero] using hp)

private theorem d3_pullback_hom (S : Multiset (DihedralGroup 3))
    (φ ψ : DihedralGroup 3 →* DihedralGroup 3) (hinv : ∀ g, ψ (φ g) = g)
    (h : HasLenProductOneSubseq 6 (S.map φ)) : HasLenProductOneSubseq 6 S := by
  obtain ⟨T, hTle, hTcard, hTprod⟩ := h
  refine ⟨T.map ψ, ?_, by simpa using hTcard, isProductOne_map_monoidHom ψ hTprod⟩
  calc
    T.map ψ ≤ (S.map φ).map ψ := Multiset.map_le_map hTle
    _ = S.map (ψ ∘ φ) := Multiset.map_map _ _ _
    _ = S.map id := Multiset.map_congr rfl fun g _ => hinv g
    _ = S := Multiset.map_id S

private theorem dihedral3InvRot_inv (g : DihedralGroup 3) :
    dihedral3InvRot (dihedral3InvRot g) = g := by
  cases g with
  | r x =>
    rcases zmod3_cases x with rfl | rfl | rfl <;> decide
  | sr a =>
    rcases zmod3_cases a with rfl | rfl | rfl <;> decide

private theorem dihedral3ConjR1_pow3 (g : DihedralGroup 3) :
    dihedral3ConjR1 (dihedral3ConjR1 (dihedral3ConjR1 g)) = g := by
  cases g with
  | r x =>
    rcases zmod3_cases x with rfl | rfl | rfl <;> decide
  | sr a =>
    rcases zmod3_cases a with rfl | rfl | rfl <;> decide

/-- **Gao's Theorem for `DihedralGroup 3` (`≅ S₃`)**:
`s'(D₃) = s(D₃) + |D₃| - 1` (and `s'(D₃) = 9`). -/
theorem gao_theorem_dihedral_three :
    sPrimeConst (DihedralGroup 3) =
      sConst (DihedralGroup 3) + Fintype.card (DihedralGroup 3) - 1 := by
  apply le_antisymm
  · rw [sConst_dihedral, DihedralGroup.card]
    apply sPrimeConst_le_of_forall
    intro S hScard
    have hcard9 : S.card = 9 := by omega
    have hinv_count : ∀ (M : Multiset (DihedralGroup 3)) (g : DihedralGroup 3),
        (M.map dihedral3InvRot).count (dihedral3InvRot g) = M.count g := by
      intro M g
      refine multiset_count_map_of_inj dihedral3InvRot (fun x y hxy => ?_) M g
      calc
        x = dihedral3InvRot (dihedral3InvRot x) := (dihedral3InvRot_inv x).symm
        _ = dihedral3InvRot (dihedral3InvRot y) := by rw [hxy]
        _ = y := dihedral3InvRot_inv y
    have hconj_inj : Function.Injective dihedral3ConjR1 := by
      intro x y hxy
      calc
        x = dihedral3ConjR1 (dihedral3ConjR1 (dihedral3ConjR1 x)) :=
          (dihedral3ConjR1_pow3 x).symm
        _ = dihedral3ConjR1 (dihedral3ConjR1 (dihedral3ConjR1 y)) := by rw [hxy]
        _ = y := dihedral3ConjR1_pow3 y
    have hconj_count : ∀ (M : Multiset (DihedralGroup 3)) (g : DihedralGroup 3),
        (M.map dihedral3ConjR1).count (dihedral3ConjR1 g) = M.count g :=
      fun M g => multiset_count_map_of_inj dihedral3ConjR1 hconj_inj M g
    have hstep2 : ∀ M : Multiset (DihedralGroup 3), M.card = 9 →
        M.count (DihedralGroup.r 2) ≤ M.count (DihedralGroup.r 1) →
        HasLenProductOneSubseq 6 M := by
      intro M hMcard hr12
      have hc1 : dihedral3ConjR1 (DihedralGroup.r 1) = DihedralGroup.r 1 := by decide
      have hc2 : dihedral3ConjR1 (DihedralGroup.r 2) = DihedralGroup.r 2 := by decide
      have hs0 : dihedral3ConjR1 (DihedralGroup.sr 0) = DihedralGroup.sr 1 := by decide
      have hs1 : dihedral3ConjR1 (DihedralGroup.sr 1) = DihedralGroup.sr 2 := by decide
      have hs2 : dihedral3ConjR1 (DihedralGroup.sr 2) = DihedralGroup.sr 0 := by decide
      by_cases hsmax : M.count (DihedralGroup.sr 1) ≤ M.count (DihedralGroup.sr 0) ∧
          M.count (DihedralGroup.sr 2) ≤ M.count (DihedralGroup.sr 0)
      · exact d3_hasLen6_of_wlog M hMcard hr12 hsmax.1 hsmax.2
      · by_cases hs2max : M.count (DihedralGroup.sr 0) ≤ M.count (DihedralGroup.sr 2) ∧
            M.count (DihedralGroup.sr 1) ≤ M.count (DihedralGroup.sr 2)
        · refine d3_pullback_hom M dihedral3ConjR1 (dihedral3ConjR1.comp dihedral3ConjR1)
            (fun g => by simpa [MonoidHom.comp_apply] using dihedral3ConjR1_pow3 g) ?_
          apply d3_hasLen6_of_wlog (M.map dihedral3ConjR1) (by simpa using hMcard)
          · rw [← hc2, ← hc1, hconj_count, hconj_count]; exact hr12
          · rw [← hs0, ← hs2, hconj_count, hconj_count]; exact hs2max.1
          · rw [← hs1, ← hs2, hconj_count, hconj_count]; exact hs2max.2
        · have hs1max : M.count (DihedralGroup.sr 0) ≤ M.count (DihedralGroup.sr 1) ∧
              M.count (DihedralGroup.sr 2) ≤ M.count (DihedralGroup.sr 1) := by omega
          refine d3_pullback_hom M (dihedral3ConjR1.comp dihedral3ConjR1) dihedral3ConjR1
            (fun g => by simpa [MonoidHom.comp_apply] using dihedral3ConjR1_pow3 g) ?_
          have hM' : M.map (dihedral3ConjR1.comp dihedral3ConjR1) =
              (M.map dihedral3ConjR1).map dihedral3ConjR1 :=
            (Multiset.map_map dihedral3ConjR1 dihedral3ConjR1 M).symm
          have hconj2 : ∀ g : DihedralGroup 3,
              (M.map (dihedral3ConjR1.comp dihedral3ConjR1)).count
                (dihedral3ConjR1 (dihedral3ConjR1 g)) = M.count g := by
            intro g
            rw [hM', hconj_count, hconj_count]
          have hc1' : dihedral3ConjR1 (dihedral3ConjR1 (DihedralGroup.r 1)) = DihedralGroup.r 1 := by
            decide
          have hc2' : dihedral3ConjR1 (dihedral3ConjR1 (DihedralGroup.r 2)) = DihedralGroup.r 2 := by
            decide
          have hs0' : dihedral3ConjR1 (dihedral3ConjR1 (DihedralGroup.sr 0)) = DihedralGroup.sr 2 := by
            decide
          have hs1' : dihedral3ConjR1 (dihedral3ConjR1 (DihedralGroup.sr 1)) = DihedralGroup.sr 0 := by
            decide
          have hs2' : dihedral3ConjR1 (dihedral3ConjR1 (DihedralGroup.sr 2)) = DihedralGroup.sr 1 := by
            decide
          apply d3_hasLen6_of_wlog (M.map (dihedral3ConjR1.comp dihedral3ConjR1))
            (by simpa using hMcard)
          · rw [← hc2', hconj2]
            conv_rhs => rw [← hc1', hconj2]
            exact hr12
          · rw [← hs2', hconj2]
            conv_rhs => rw [← hs1', hconj2]
            exact hs1max.2
          · rw [← hs0', hconj2]
            conv_rhs => rw [← hs1', hconj2]
            exact hs1max.1
    by_cases hr12 : S.count (DihedralGroup.r 2) ≤ S.count (DihedralGroup.r 1)
    · exact hstep2 S hcard9 hr12
    · refine d3_pullback_hom S dihedral3InvRot dihedral3InvRot dihedral3InvRot_inv ?_
      apply hstep2 (S.map dihedral3InvRot) (by simpa using hcard9)
      have hi1 : dihedral3InvRot (DihedralGroup.r 1) = DihedralGroup.r 2 := by decide
      have hi2 : dihedral3InvRot (DihedralGroup.r 2) = DihedralGroup.r 1 := by decide
      have hcnt1 : (S.map dihedral3InvRot).count (DihedralGroup.r 2) = S.count (DihedralGroup.r 1) := by
        rw [← hi1, hinv_count]
      have hcnt2 : (S.map dihedral3InvRot).count (DihedralGroup.r 1) = S.count (DihedralGroup.r 2) := by
        rw [← hi2, hinv_count]
      omega
  · exact sPrimeConst_ge (DihedralGroup 3)

theorem sPrimeConst_dihedral_three : sPrimeConst (DihedralGroup 3) = 9 := by
  rw [gao_theorem_dihedral_three, sConst_dihedral, DihedralGroup.card]

end DihedralThree

end GaoNonabelian
