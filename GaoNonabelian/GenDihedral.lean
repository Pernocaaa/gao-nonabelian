import GaoNonabelian.DeVosLemma
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Generalized Dihedral Groups `Dih(A) = A ⋊ C₂`

Defines `GenDihedral A` (`order = 2 * |A|`) for a finite additive abelian group `A`, computes
`d(Dih(A)) = d(A) + 1` via telescoping reflection differences, and resolves the Zhuang–Gao
conjecture in the `2`-torsion rotation majority, `≤ 2` reflection, and `≤ 2` rotation regimes.
-/

namespace GaoNonabelian

local infix:50 " <+ " => List.Sublist

/-- The generalized dihedral group `Dih(A) = A ⋊ C₂`, where reflections invert elements of `A`. -/
inductive GenDihedral (A : Type*)
  | r (a : A)
  | sr (a : A)
  deriving DecidableEq

namespace GenDihedral

section GroupInstance

variable {A : Type*} [AddCommGroup A]

/-- Multiplication on `GenDihedral A`: `sr 0 * r a = sr a` and `r a * sr b = sr (b - a)`. -/
def mul : GenDihedral A → GenDihedral A → GenDihedral A
  | r a, r b => r (a + b)
  | r a, sr b => sr (b - a)
  | sr a, r b => sr (a + b)
  | sr a, sr b => r (b - a)

def inv : GenDihedral A → GenDihedral A
  | r a => r (-a)
  | sr a => sr a

instance : One (GenDihedral A) := ⟨r 0⟩
instance : Mul (GenDihedral A) := ⟨mul⟩
instance : Inv (GenDihedral A) := ⟨inv⟩

@[simp] theorem one_def : (1 : GenDihedral A) = r 0 := rfl
@[simp] theorem r_mul_r (a b : A) : r a * r b = r (a + b) := rfl
@[simp] theorem r_mul_sr (a b : A) : r a * sr b = sr (b - a) := rfl
@[simp] theorem sr_mul_r (a b : A) : sr a * r b = sr (a + b) := rfl
@[simp] theorem sr_mul_sr (a b : A) : sr a * sr b = r (b - a) := rfl
@[simp] theorem inv_r (a : A) : (r a)⁻¹ = r (-a) := rfl
@[simp] theorem inv_sr (a : A) : (sr a)⁻¹ = sr a := rfl

instance : Group (GenDihedral A) where
  mul := (· * ·)
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp <;> abel
  one := 1
  one_mul x := by cases x <;> simp
  mul_one x := by cases x <;> simp
  inv := Inv.inv
  inv_mul_cancel x := by cases x <;> simp

/-- Equivalence with `A ⊕ A` for finiteness and cardinality. -/
def equivSum (A : Type*) : GenDihedral A ≃ A ⊕ A where
  toFun
    | r a => Sum.inl a
    | sr a => Sum.inr a
  invFun
    | Sum.inl a => r a
    | Sum.inr a => sr a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance [Fintype A] : Fintype (GenDihedral A) :=
  Fintype.ofEquiv (A ⊕ A) (equivSum A).symm

omit [AddCommGroup A] in
theorem card [Fintype A] : Fintype.card (GenDihedral A) = 2 * Fintype.card A := by
  rw [Fintype.card_congr (equivSum A), Fintype.card_sum, two_mul]

/-- Parity homomorphism `GenDihedral A →* Multiplicative (ZMod 2)`. -/
def parityHom : GenDihedral A →* Multiplicative (ZMod 2) where
  toFun
    | r _ => Multiplicative.ofAdd 0
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> simp [← ofAdd_add]; decide

/-- Rotation embedding `Multiplicative A →* GenDihedral A`. -/
def rotHom : Multiplicative A →* GenDihedral A where
  toFun x := r (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' x y := by simp

/-- Normal subgroup of rotations `ker parityHom`. -/
def rotSubgroup : Subgroup (GenDihedral A) := parityHom.ker

instance : (rotSubgroup (A := A)).Normal := MonoidHom.normal_ker _

theorem mem_rotSubgroup_iff {x : GenDihedral A} :
    x ∈ (rotSubgroup : Subgroup (GenDihedral A)) ↔ ∃ a : A, x = r a := by
  cases x with
  | r a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  | sr a =>
    refine ⟨fun h => ?_, fun ⟨a, ha⟩ => by cases ha⟩
    exfalso
    change parityHom (sr a) = 1 at h
    simp [parityHom] at h

/-- `rotSubgroup` is isomorphic to `Multiplicative A`. -/
def rotSubgroupEquiv : rotSubgroup (A := A) ≃* Multiplicative A where
  toFun x := Multiplicative.ofAdd (match x.1 with | r a => a | sr _ => 0)
  invFun a := ⟨r (Multiplicative.toAdd a), rfl⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | r a => rfl
    | sr a =>
      exfalso
      exact (mem_rotSubgroup_iff.mp hx).elim fun _ h => by cases h
  right_inv a := rfl
  map_mul' x y := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases mem_rotSubgroup_iff.mp hx with ⟨a, rfl⟩
    rcases mem_rotSubgroup_iff.mp hy with ⟨b, rfl⟩
    simp [← ofAdd_add]

/-- The quotient `GenDihedral A ⧸ rotSubgroup` is isomorphic to `Multiplicative (ZMod 2)`. -/
noncomputable def quotientRotEquiv : (GenDihedral A ⧸ rotSubgroup (A := A)) ≃* Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientKerEquivOfSurjective parityHom fun z => by
    fin_cases z
    · exact ⟨r 0, rfl⟩
    · exact ⟨sr 0, rfl⟩)

@[simp] theorem list_prod_r (L : List A) :
    (L.map r).prod = r (Multiplicative.toAdd (L.map Multiplicative.ofAdd).prod) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [ih, toAdd_mul]

theorem list_prod_r_add (L : List A) : (L.map r).prod = r L.sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Characterization of the center of `GenDihedral A`: a rotation `r a` is central iff `a + a = 0`,
and reflections are never central when `2 < |A|` (and we only need rotations here). -/
theorem r_mem_center_iff {a : A} : r a ∈ Subgroup.center (GenDihedral A) ↔ a + a = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hsr := h (sr 0)
    simp only [sr_mul_r, r_mul_sr, zero_add, zero_sub] at hsr
    have ha : a = -a := sr.inj hsr
    calc
      a + a = a + -a := by rw [← ha]
      _ = 0 := add_neg_cancel a
  · intro h2 x
    have ha : -a = a := by
      apply eq_neg_of_add_eq_zero_right at h2
      exact h2.symm
    cases x with
    | r b => simp [add_comm]
    | sr b => simp [sub_eq_add_neg, ha, add_comm]

end GroupInstance

end GenDihedral

section Helpers

/-- `smallDavenport (Multiplicative (ZMod 2)) = 1`. -/
theorem smallDavenport_zmod2 : smallDavenport (Multiplicative (ZMod 2)) = 1 := by
  apply le_antisymm
  · have h : sConst (Multiplicative (ZMod 2)) ≤ 2 := by
      have h1 := sConst_le_card (G := Multiplicative (ZMod 2))
      simpa using h1
    dsimp [smallDavenport]
    omega
  · let T : Multiset (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    have hcard : T.card = 1 := by simp [T]
    have hle : T.card ≤ smallDavenport (Multiplicative (ZMod 2)) := by
      apply le_smallDavenport_of_exists
      rintro ⟨U, hUle, hUne, hUprod⟩
      have hUeq : U = T := by
        have hc := Multiset.card_le_card hUle
        have hpos : 0 < U.card := Multiset.card_pos.mpr hUne
        have hUc : U.card = 1 := by simp only [T, Multiset.card_singleton] at hc; omega
        exact Multiset.eq_of_le_of_card_le hUle (by simp [T, hUc])
      rw [hUeq] at hUprod
      rcases hUprod with ⟨L, hLcoe, hLprod⟩
      have hLlen : L.length = 1 := by
        have := congrArg Multiset.card hLcoe
        simpa [T] using this
      rcases List.length_eq_one_iff.mp hLlen with ⟨x, rfl⟩
      have hx : x ∈ T := by
        rw [← hLcoe]
        exact Multiset.mem_coe.mpr List.mem_cons_self
      simp only [T, Multiset.mem_singleton] at hx
      subst hx
      simp at hLprod
    omega

end Helpers

section TelescopingAndDavenport

variable {A : Type*} [AddCommGroup A]

/-- Consecutive differences of a list in `A`. -/
def diffs : List A → List A
  | [] => []
  | [_] => []
  | b₁ :: b₂ :: rest => (b₂ - b₁) :: diffs (b₂ :: rest)

theorem diffs_length : ∀ L : List A, (diffs L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | b₁ :: b₂ :: rest => by
    simp only [diffs, List.length_cons, diffs_length (b₂ :: rest)]
    omega

/-- Masked sublist of `xs`. -/
def maskSelect {α : Type*} (mask : List Bool) (xs : List α) : List α :=
  (List.zip mask xs).filterMap (fun p => if p.1 then some p.2 else none)

@[simp] theorem maskSelect_nil_left {α : Type*} (xs : List α) : maskSelect [] xs = [] := rfl
@[simp] theorem maskSelect_nil_right {α : Type*} (mask : List Bool) :
    maskSelect mask ([] : List α) = [] := by
  simp [maskSelect]

@[simp] theorem maskSelect_false_cons {α : Type*} (mask : List Bool) (x : α) (xs : List α) :
    maskSelect (false :: mask) (x :: xs) = maskSelect mask xs := by
  simp [maskSelect]

@[simp] theorem maskSelect_true_cons {α : Type*} (mask : List Bool) (x : α) (xs : List α) :
    maskSelect (true :: mask) (x :: xs) = x :: maskSelect mask xs := by
  simp [maskSelect]

theorem maskSelect_append {α : Type*} :
    ∀ (m₁ m₂ : List Bool) (xs₁ xs₂ : List α), m₁.length = xs₁.length →
      maskSelect (m₁ ++ m₂) (xs₁ ++ xs₂) = maskSelect m₁ xs₁ ++ maskSelect m₂ xs₂
  | [], m₂, [], xs₂, _ => by simp
  | b :: m₁, m₂, x :: xs₁, xs₂, hlen => by
    have hlen' : m₁.length = xs₁.length := by simpa using hlen
    cases b <;> simp [maskSelect_append m₁ m₂ xs₁ xs₂ hlen']

theorem maskSelect_replicate_true {α : Type*} :
    ∀ (k : ℕ) (xs : List α), k ≤ xs.length →
      maskSelect (List.replicate k true) xs = xs.take k
  | 0, xs, _ => by simp
  | k + 1, x :: xs, hk => by
    have hk' : k ≤ xs.length := by simpa using hk
    simp [List.replicate_succ, maskSelect_replicate_true k xs hk']

theorem diffs_sum_telescope :
    ∀ (b : A) (rest : List A) (hrest : rest ≠ []),
      (diffs (b :: rest)).sum = rest.getLast hrest - b
  | b, [c], _ => by simp [diffs]
  | b, c :: d :: rest, _ => by
    have hne : d :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := diffs_sum_telescope c (d :: rest) hne
    change (c - b) + (diffs (c :: d :: rest)).sum = (d :: rest).getLast hne - b
    rw [ih]
    abel

theorem diffs_split :
    ∀ (L₁ L₂ : List A) (hL₁ : L₁ ≠ []) (hL₂ : L₂ ≠ []),
      diffs (L₁ ++ L₂) = diffs L₁ ++ [L₂.head hL₂ - L₁.getLast hL₁] ++ diffs L₂
  | [a], b :: rest, _, _ => by simp [diffs]
  | a :: b :: r1, L₂, _, hL₂ => by
    have hne : b :: r1 ≠ [] := List.cons_ne_nil _ _
    have ih := diffs_split (b :: r1) L₂ hne hL₂
    change (b - a) :: diffs ((b :: r1) ++ L₂) =
      (b - a) :: diffs (b :: r1) ++ [L₂.head hL₂ - (b :: r1).getLast hne] ++ diffs L₂
    rw [ih]
    simp [List.append_assoc]

private def takeTruePrefix : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], false :: rest)
  | true :: rest =>
    let sp := takeTruePrefix rest
    (true :: sp.1, sp.2)

private theorem span_true_split (mask : List Bool) :
    let sp := takeTruePrefix mask
    mask = sp.1 ++ sp.2 ∧
    sp.1 = List.replicate sp.1.length true ∧
    (sp.2 = [] ∨ ∃ tail, sp.2 = false :: tail) := by
  induction mask with
  | nil => simp [takeTruePrefix]
  | cons b rest ih =>
    cases b
    · simp [takeTruePrefix]
    · simp only [takeTruePrefix]
      rcases ih with ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, h3⟩
      · simpa using congrArg (true :: ·) h1
      · simp [List.replicate_succ, ← h2]

/-- **Telescoping Differences Realization Lemma**:
For any list `L : List A` and boolean mask `mask` of length `(diffs L).length`, there is a sublist
`P <+ L` whose reflection product `(P.map sr).prod` equals `r (maskSelect mask (diffs L)).sum`,
and `P ≠ []` whenever `true ∈ mask`. -/
theorem telescoping_diffs_realization :
    ∀ (n : ℕ) (L : List A) (mask : List Bool),
      L.length ≤ n → mask.length = (diffs L).length →
      ∃ P : List A, P <+ L ∧
        (P.map GenDihedral.sr).prod = GenDihedral.r (maskSelect mask (diffs L)).sum ∧
        (true ∈ mask → P ≠ []) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L mask hLn hmlen
    cases L with
    | nil =>
      have hm0 : mask = [] := List.eq_nil_of_length_eq_zero (by simpa [diffs] using hmlen)
      subst hm0
      exact ⟨[], List.Sublist.slnil, by simp, fun h => by simp at h⟩
    | cons b₀ rest =>
      cases rest with
      | nil =>
        have hm0 : mask = [] := List.eq_nil_of_length_eq_zero (by simpa [diffs] using hmlen)
        subst hm0
        exact ⟨[], List.nil_sublist _, by simp, fun h => by simp at h⟩
      | cons b₁ tailL =>
        let L := b₀ :: b₁ :: tailL
        have hLn' : tailL.length + 2 ≤ n := hLn
        have hdiff_len : (diffs L).length = tailL.length + 1 := by
          rw [diffs_length L]
          change (tailL.length + 2) - 1 = tailL.length + 1
          omega
        have hmlen_num : mask.length = tailL.length + 1 := hmlen.trans hdiff_len
        have hL_len : L.length = tailL.length + 2 := rfl
        rcases span_true_split mask with ⟨hmask_eq, hones_rep, hrest_cases⟩
        set ones := (takeTruePrefix mask).1
        set restm := (takeTruePrefix mask).2
        by_cases hones0 : ones.length = 0
        · have hones_nil : ones = [] := List.eq_nil_of_length_eq_zero hones0
          rw [hones_nil, List.nil_append] at hmask_eq
          rcases hrest_cases with hrest0 | ⟨tailm, hrest_cons⟩
          · rw [hrest0] at hmask_eq
            subst hmask_eq
            exact ⟨[], List.nil_sublist _, by simp, fun h => by simp at h⟩
          · rw [hrest_cons] at hmask_eq
            subst hmask_eq
            have hlt_n : (b₁ :: tailL).length < n := by
              change tailL.length + 1 < n
              omega
            have hmlen' : tailm.length = (diffs (b₁ :: tailL)).length := by
              rw [diffs_length (b₁ :: tailL)]
              have hml : (false :: tailm).length = (diffs (b₀ :: b₁ :: tailL)).length := hmlen
              rw [diffs_length] at hml
              simp only [List.length_cons] at hml ⊢
              omega
            obtain ⟨P, hPsub, hPprod, hPne⟩ :=
              ih (b₁ :: tailL).length hlt_n (b₁ :: tailL) tailm le_rfl hmlen'
            refine ⟨P, List.Sublist.cons _ hPsub, ?_, ?_⟩
            · simpa [L, diffs] using hPprod
            · intro ht
              apply hPne
              simpa using ht
        · have hk_pos : 0 < ones.length := Nat.pos_of_ne_zero hones0
          set k := ones.length
          have hk_le_mask : k ≤ mask.length := by
            have := congrArg List.length hmask_eq
            rw [List.length_append] at this
            omega
          have hk_lt_L : k + 1 ≤ L.length := by rw [hL_len]; omega
          let L₁ := L.take (k + 1)
          let L₂ := L.drop (k + 1)
          have hLsplit : L₁ ++ L₂ = L := List.take_append_drop (k + 1) L
          have hL₁_len : L₁.length = k + 1 := by
            dsimp [L₁]
            rw [List.length_take]
            omega
          have hL₁_ne : L₁ ≠ [] := List.ne_nil_of_length_eq_add_one (by rw [hL₁_len])
          let x₀ := L₁.head hL₁_ne
          let xk := L₁.getLast hL₁_ne
          have hpair_sub : [x₀, xk] <+ L₁ := by
            cases hL₁eq : L₁ with
            | nil => contradiction
            | cons a r =>
              cases r with
              | nil => simp [hL₁eq] at hL₁_len; omega
              | cons c r' =>
                have hx0 : x₀ = a := by simp [x₀, hL₁eq]
                have hne' : c :: r' ≠ [] := List.cons_ne_nil c r'
                have hxk : xk = (c :: r').getLast hne' := by simp [xk, hL₁eq]
                rw [hx0, hxk]
                have hgl : [(c :: r').getLast hne'] <+ c :: r' :=
                  List.singleton_sublist.mpr (List.getLast_mem hne')
                exact List.Sublist.cons_cons a hgl
          have hpair_prod : ([x₀, xk].map GenDihedral.sr).prod = GenDihedral.r (xk - x₀) := by
            simp
          have htel : (diffs L₁).sum = xk - x₀ := by
            cases hL₁eq : L₁ with
            | nil => contradiction
            | cons a r =>
              cases r with
              | nil => simp [hL₁eq] at hL₁_len; omega
              | cons c r' =>
                have hne' : c :: r' ≠ [] := List.cons_ne_nil c r'
                have hlast : xk = (c :: r').getLast hne' := by simp [xk, hL₁eq]
                have hhead : x₀ = a := by simp [x₀, hL₁eq]
                rw [hlast, hhead]
                exact diffs_sum_telescope a (c :: r') hne'
          rcases hrest_cases with hrest0 | ⟨tailm, hrest_cons⟩
          · -- restm = [], so mask = ones = replicate k true
            have hk_eq : k = (diffs L).length := by
              have h1 := congrArg List.length hmask_eq
              rw [hrest0, List.length_append, List.length_nil, add_zero] at h1
              omega
            have hL₂0 : L₂ = [] := by
              dsimp [L₂]
              rw [List.drop_eq_nil_iff, hL_len]
              omega
            have hL₁_eq : L₁ = L := by
              rw [← hLsplit, hL₂0, List.append_nil]
            have hmask_rep : mask = List.replicate k true := by
              rw [hmask_eq, hrest0, List.append_nil]
              exact hones_rep
            have hsel : maskSelect mask (diffs L) = diffs L₁ := by
              rw [hmask_rep]
              conv_lhs => rw [← hL₁_eq]
              rw [maskSelect_replicate_true k (diffs L₁) (by rw [diffs_length, hL₁_len]; omega)]
              exact List.take_of_length_le (by rw [diffs_length, hL₁_len]; omega)
            refine ⟨[x₀, xk], ?_, ?_, fun _ => List.cons_ne_nil _ _⟩
            · change [x₀, xk] <+ L
              rw [← hL₁_eq]; exact hpair_sub
            · rw [hsel, htel, hpair_prod]
          · -- restm = false :: tailm, so L₂ has length ≥ 1
            have hL₂_ne : L₂ ≠ [] := by
              intro hnil
              have hdrop0 : L.length ≤ k + 1 := List.drop_eq_nil_iff.mp hnil
              have hmlen_r := congrArg List.length hmask_eq
              rw [hrest_cons, List.length_append, List.length_cons] at hmlen_r
              rw [hL_len] at hdrop0
              omega
            have hL₂_lt_n : L₂.length < n := by
              dsimp [L₂]
              rw [List.length_drop, hL_len]
              omega
            have hdiffs_full :
                diffs L = diffs L₁ ++ [L₂.head hL₂_ne - xk] ++ diffs L₂ := by
              conv_lhs => rw [← hLsplit]
              exact diffs_split L₁ L₂ hL₁_ne hL₂_ne
            have hmlen_tail : tailm.length = (diffs L₂).length := by
              have h1 := congrArg List.length hmask_eq
              rw [hrest_cons, List.length_append, List.length_cons] at h1
              have h2 := congrArg List.length hdiffs_full
              simp only [List.length_append, List.length_singleton, diffs_length, hL₁_len] at h2
              have h3 : (diffs L₂).length = L₂.length - 1 := diffs_length L₂
              have hL₂pos : 1 ≤ L₂.length := List.length_pos_of_ne_nil hL₂_ne
              omega
            obtain ⟨P₂, hP₂sub, hP₂prod, _⟩ :=
              ih L₂.length hL₂_lt_n L₂ tailm le_rfl hmlen_tail
            have hsel :
                maskSelect mask (diffs L) = diffs L₁ ++ maskSelect tailm (diffs L₂) := by
              have hl1 : (ones ++ [false]).length = (diffs L₁ ++ [L₂.head hL₂_ne - xk]).length := by
                simp only [List.length_append, List.length_singleton, diffs_length, hL₁_len]
                omega
              have hones_diffs : maskSelect (ones ++ [false]) (diffs L₁ ++ [L₂.head hL₂_ne - xk]) = diffs L₁ := by
                rw [maskSelect_append ones [false] (diffs L₁) [L₂.head hL₂_ne - xk] (by rw [diffs_length, hL₁_len]; omega)]
                rw [hones_rep, maskSelect_replicate_true k (diffs L₁) (by rw [diffs_length, hL₁_len]; omega)]
                simp [diffs_length, hL₁_len]
              rw [hmask_eq, hrest_cons]
              have hmask_assoc : ones ++ (false :: tailm) = (ones ++ [false]) ++ tailm := by
                simp [List.append_assoc]
              have hdiffs_assoc : diffs L = (diffs L₁ ++ [L₂.head hL₂_ne - xk]) ++ diffs L₂ := by
                rw [hdiffs_full, List.append_assoc]
              change maskSelect (ones ++ false :: tailm) (diffs L) = diffs L₁ ++ maskSelect tailm (diffs L₂)
              rw [hmask_assoc, hdiffs_assoc,
                maskSelect_append (ones ++ [false]) tailm (diffs L₁ ++ [L₂.head hL₂_ne - xk]) (diffs L₂) hl1,
                hones_diffs]
            refine ⟨[x₀, xk] ++ P₂, ?_, ?_, fun _ => List.cons_ne_nil _ _⟩
            · change [x₀, xk] ++ P₂ <+ L
              rw [← hLsplit]
              exact hpair_sub.append hP₂sub
            · rw [List.map_append, List.prod_append, hpair_prod, hP₂prod,
                GenDihedral.r_mul_r]
              change GenDihedral.r ((xk - x₀) + (maskSelect tailm (diffs L₂)).sum) =
                GenDihedral.r (maskSelect mask (diffs L)).sum
              rw [hsel, List.sum_append, htel]

private theorem genDihedral_rot_refl_split {A : Type*} (S : Multiset (GenDihedral A)) :
    (S.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)).map GenDihedral.r +
    (S.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)).map GenDihedral.sr = S := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    cases x with
    | r a =>
      have h1 : (GenDihedral.r a ::ₘ s).filterMap (fun y => match y with | GenDihedral.r c => some c | GenDihedral.sr _ => none) =
          a ::ₘ s.filterMap (fun y => match y with | GenDihedral.r c => some c | GenDihedral.sr _ => none) := by simp
      have h2 : (GenDihedral.r a ::ₘ s).filterMap (fun y => match y with | GenDihedral.r _ => none | GenDihedral.sr c => some c) =
          s.filterMap (fun y => match y with | GenDihedral.r _ => none | GenDihedral.sr c => some c) := by simp
      rw [h1, h2, Multiset.map_cons, Multiset.cons_add, ih]
    | sr b =>
      have h1 : (GenDihedral.sr b ::ₘ s).filterMap (fun y => match y with | GenDihedral.r c => some c | GenDihedral.sr _ => none) =
          s.filterMap (fun y => match y with | GenDihedral.r c => some c | GenDihedral.sr _ => none) := by simp
      have h2 : (GenDihedral.sr b ::ₘ s).filterMap (fun y => match y with | GenDihedral.r _ => none | GenDihedral.sr c => some c) =
          b ::ₘ s.filterMap (fun y => match y with | GenDihedral.r _ => none | GenDihedral.sr c => some c) := by simp
      rw [h1, h2, Multiset.map_cons, add_comm, Multiset.cons_add, add_comm, ih]

/-- **Upper bound** `d(GenDihedral A) ≤ d(Multiplicative A) + 1` via Telescoping Differences. -/
theorem smallDavenport_genDihedral_le [Fintype A] :
    smallDavenport (GenDihedral A) ≤ smallDavenport (Multiplicative A) + 1 := by
  classical
  apply smallDavenport_le_of_forall
  intro T hTcard
  let R : Multiset A := T.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)
  let F : Multiset A := T.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)
  have hT_eq : R.map GenDihedral.r + F.map GenDihedral.sr = T := genDihedral_rot_refl_split T
  have hRF_card : R.card + F.card = T.card := by
    have := congrArg Multiset.card hT_eq
    simpa using this
  by_cases hF0 : F = 0
  · have hRcard : sConst (Multiplicative A) ≤ R.card := by
      rw [sConst_eq_smallDavenport_add_one]
      simp [hF0] at hRF_card
      omega
    obtain ⟨U, hUle, hUne, hUprod⟩ := sConst_spec (S := R.map Multiplicative.ofAdd) (by simpa using hRcard)
    have hUle' : U.map Multiplicative.toAdd ≤ R := by
      simpa [Multiset.map_map] using Multiset.map_le_map (f := Multiplicative.toAdd) hUle
    refine ⟨(U.map Multiplicative.toAdd).map GenDihedral.r, ?_, ?_, ?_⟩
    · have h1 := Multiset.map_le_map (f := GenDihedral.r) hUle'
      exact h1.trans (by rw [← hT_eq]; exact Multiset.le_add_right _ _)
    · intro h0
      apply hUne
      have := congrArg Multiset.card h0
      simp only [Multiset.card_map, Multiset.card_zero] at this
      exact Multiset.card_eq_zero.mp this
    · have h := isProductOne_map_monoidHom GenDihedral.rotHom hUprod
      have hmap : U.map GenDihedral.rotHom = (U.map Multiplicative.toAdd).map GenDihedral.r := by
        rw [Multiset.map_map]; rfl
      rwa [hmap] at h
  · obtain ⟨L, hLcoe⟩ := Quotient.exists_rep F
    have hLlen : 1 ≤ L.length := by
      have : 0 < F.card := Multiset.card_pos.mpr hF0
      have h2 : L.length = F.card := by simpa using congrArg Multiset.card hLcoe
      omega
    let D : Multiset A := (diffs L : Multiset A)
    have hDcard : D.card = F.card - 1 := by
      have h2 : L.length = F.card := by simpa using congrArg Multiset.card hLcoe
      simp [D, diffs_length, h2]
    let M : Multiset (Multiplicative A) := (R + D).map Multiplicative.ofAdd
    have hMcard : sConst (Multiplicative A) ≤ M.card := by
      rw [sConst_eq_smallDavenport_add_one]
      simp only [M, Multiset.card_map, Multiset.card_add, hDcard]
      omega
    obtain ⟨U, hUle, hUne, hUprod⟩ := sConst_spec hMcard
    let U' : Multiset A := U.map Multiplicative.toAdd
    have hU'le : U' ≤ R + D := by
      simpa [U', M, Multiset.map_map] using Multiset.map_le_map (f := Multiplicative.toAdd) hUle
    obtain ⟨R₀, D₀, hU'eq_add, hR₀le, hD₀le⟩ := multiset_le_add_elim hU'le
    have hU'eq : R₀ + D₀ = U' := hU'eq_add.symm
    obtain ⟨Mlist, hMsub, hMcoe⟩ := exists_sublist_of_le_coe (diffs L) D₀ hD₀le
    obtain ⟨mask, hmlen, hmsel⟩ := exists_mask_of_sublist hMsub
    change maskSelect mask (diffs L) = Mlist at hmsel
    obtain ⟨P, hPsub, hPprod, hPne⟩ :=
      telescoping_diffs_realization L.length L mask le_rfl hmlen
    have hU'sum : U'.sum = 0 := multiset_sum_toAdd_eq_zero_of_isProductOne hUprod
    have hR₀prod : R₀.sum = -D₀.sum := by
      have hsum : R₀.sum + D₀.sum = 0 := by
        rw [← Multiset.sum_add, hU'eq, hU'sum]
      exact eq_neg_of_add_eq_zero_left hsum
    let S₁ := R₀.map GenDihedral.r
    let S₂ := (P.map GenDihedral.sr : Multiset (GenDihedral A))
    refine ⟨S₁ + S₂, ?_, ?_, ?_⟩
    · rw [← hT_eq]
      refine add_le_add (Multiset.map_le_map hR₀le) ?_
      have hcoeL : (L : Multiset A) = F := hLcoe
      rw [← hcoeL]
      change ((P : Multiset A).map GenDihedral.sr) ≤ (L : Multiset A).map GenDihedral.sr
      exact Multiset.map_le_map hPsub.subperm
    · intro h0
      have hS₁0 : S₁ = 0 := le_antisymm (Multiset.le_add_right _ _ |>.trans_eq h0) (Multiset.zero_le _)
      have hS₂0 : S₂ = 0 := le_antisymm (Multiset.le_add_left _ _ |>.trans_eq h0) (Multiset.zero_le _)
      have hR₀0 : R₀ = 0 := by
        have hc := congrArg Multiset.card hS₁0
        simp only [S₁, Multiset.card_map, Multiset.card_zero] at hc
        exact Multiset.card_eq_zero.mp hc
      have hP0 : P = [] := by
        have hc := congrArg Multiset.card hS₂0
        simp only [S₂, Multiset.coe_card, List.length_map, Multiset.card_zero] at hc
        exact List.eq_nil_of_length_eq_zero hc
      have hD₀0 : D₀ = 0 := by
        by_contra hDne
        have hMne : Mlist ≠ [] := by
          intro hm0
          apply hDne
          rw [← hMcoe, hm0]; rfl
        have ht : true ∈ mask := by
          by_contra hnt
          have hmf : maskSelect mask (diffs L) = [] := by
            clear hmsel
            have mask_all_false : ∀ (m : List Bool) (ds : List A), true ∉ m → maskSelect m ds = [] := by
              intro m ds hnt'
              induction m generalizing ds with
              | nil => simp
              | cons b r ih =>
                cases b
                · cases ds with
                  | nil => simp
                  | cons a xs =>
                    simp only [maskSelect_false_cons]
                    exact ih xs (fun ht' => hnt' (List.mem_cons_of_mem _ ht'))
                · exact False.elim (hnt' List.mem_cons_self)
            exact mask_all_false mask (diffs L) hnt
          rw [hmsel] at hmf
          exact hMne hmf
        exact hPne ht hP0
      apply hUne
      have hU'0 : U' = 0 := by rw [← hU'eq, hR₀0, hD₀0, add_zero]
      have hc := congrArg Multiset.card hU'0
      simp only [U', Multiset.card_map, Multiset.card_zero] at hc
      exact Multiset.card_eq_zero.mp hc
    · obtain ⟨LR, hLR⟩ := Quotient.exists_rep R₀
      have hcoeLR : (LR : Multiset A) = R₀ := hLR
      refine ⟨LR.map GenDihedral.r ++ P.map GenDihedral.sr, ?_, ?_⟩
      · simp [S₁, S₂, ← hcoeLR, Multiset.map_coe]
      · rw [List.prod_append, GenDihedral.list_prod_r_add, hPprod, hmsel]
        have hD₀sum : Mlist.sum = D₀.sum := by
          rw [← hMcoe, Multiset.sum_coe]
        have hLRsum : LR.sum = R₀.sum := by
          rw [← hcoeLR, Multiset.sum_coe]
        rw [hD₀sum, hLRsum, hR₀prod, GenDihedral.r_mul_r, neg_add_cancel, GenDihedral.one_def]

/-- `d(Dih(A)) = d(A) + 1` for every finite abelian group `A`. -/
theorem smallDavenport_genDihedral (A : Type*) [AddCommGroup A] [Fintype A] :
    smallDavenport (GenDihedral A) = smallDavenport (Multiplicative A) + 1 := by
  apply le_antisymm smallDavenport_genDihedral_le
  let := Classical.decPred (· ∈ (GenDihedral.rotSubgroup (A := A)))
  have hge := smallDavenport_ge_normal (GenDihedral.rotSubgroup (A := A))
  rw [smallDavenport_congr (GenDihedral.rotSubgroupEquiv (A := A))] at hge
  rw [smallDavenport_congr (GenDihedral.quotientRotEquiv (A := A)), smallDavenport_zmod2] at hge
  exact hge

/-- `s(Dih(A)) = s(A) + 1` for every finite abelian group `A`. -/
theorem sConst_genDihedral (A : Type*) [AddCommGroup A] [Fintype A] :
    sConst (GenDihedral A) = sConst (Multiplicative A) + 1 := by
  rw [sConst_eq_smallDavenport_add_one, sConst_eq_smallDavenport_add_one, smallDavenport_genDihedral]

end TelescopingAndDavenport

section GeneralDihedralGaoCases

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- **2-Torsion Rotation Majority Case** for ALL `GenDihedral A`:
if `S` has length `s(Dih(A)) + |Dih(A)| - 1` and a `2`-torsion rotation `r a` (`a + a = 0`)
is a most frequently occurring element, then `S` contains a length-`|Dih(A)|` product-one submultiset. -/
theorem gao_genDihedral_two_torsion_majority {S : Multiset (GenDihedral A)} {a : A}
    (ha : a + a = 0)
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hmax : ∀ g : GenDihedral A, S.count g ≤ S.count (GenDihedral.r a)) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S :=
  central_majority_gao (GenDihedral.r_mem_center_iff.mpr ha) hcard hmax

omit [DecidableEq A] in
/-- Helper: extract a length-`|A|` zero-sum submultiset from `R : Multiset A` when
`R.card ≥ |A| + smallDavenport (Multiplicative A)`. -/
private theorem abel_gao_extract {R : Multiset A}
    (hcard : Fintype.card A + smallDavenport (Multiplicative A) ≤ R.card) :
    ∃ R₁ ≤ R, R₁.card = Fintype.card A ∧ R₁.sum = 0 := by
  let M : Multiset (Multiplicative A) := R.map Multiplicative.ofAdd
  have hM : sPrimeConst (Multiplicative A) ≤ M.card := by
    rw [gao_theorem_abelian, sConst_eq_smallDavenport_add_one]
    have h1 : Fintype.card (Multiplicative A) = Fintype.card A := by simp
    simp only [M, Multiset.card_map]
    omega
  obtain ⟨U, hUle, hUcard, hUprod⟩ := sPrimeConst_spec hM
  refine ⟨U.map Multiplicative.toAdd, ?_, ?_, multiset_sum_toAdd_eq_zero_of_isProductOne hUprod⟩
  · simpa [M, Multiset.map_map] using Multiset.map_le_map (f := Multiplicative.toAdd) hUle
  · simpa using hUcard

private theorem abel_gao_two_zero_sum {X : Multiset A}
    (hcard : 2 * Fintype.card A + smallDavenport (Multiplicative A) ≤ X.card) :
    ∃ X₁ X₂ : Multiset A, X₁ + X₂ ≤ X ∧
      X₁.card = Fintype.card A ∧ X₂.card = Fintype.card A ∧ X₁.sum = 0 ∧ X₂.sum = 0 := by
  obtain ⟨X₁, hX₁le, hX₁card, hX₁sum⟩ := abel_gao_extract (R := X) (by omega)
  have hRem_ge : Fintype.card A + smallDavenport (Multiplicative A) ≤ (X - X₁).card := by
    rw [Multiset.card_sub hX₁le, hX₁card]; omega
  obtain ⟨X₂, hX₂le, hX₂card, hX₂sum⟩ := abel_gao_extract (R := X - X₁) hRem_ge
  refine ⟨X₁, X₂, ?_, hX₁card, hX₂card, hX₁sum, hX₂sum⟩
  refine (add_le_add le_rfl hX₂le).trans_eq ?_
  rw [add_comm X₁ (X - X₁), Multiset.sub_add_cancel hX₁le]

private theorem abel_gao_pair_or_shifted (hm_pos : 0 < Fintype.card A) {X : Multiset A}
    (hX_eq : X.card = 2 * Fintype.card A + smallDavenport (Multiplicative A) - 1) (mkW : A → A) :
    (∃ xStar : A, ∃ X₁' X₂ : Multiset A,
      X₁' + X₂ ≤ X ∧ X₁'.card = Fintype.card A - 1 ∧ X₂.card = Fintype.card A - 1 ∧
      X₁'.sum = -xStar ∧ mkW xStar + X₂.sum = 0) ∨
    (∃ X₁ X₂ : Multiset A, X₁ + X₂ ≤ X ∧
      X₁.card = Fintype.card A ∧ X₂.card = Fintype.card A ∧ X₁.sum = 0 ∧ X₂.sum = 0) := by
  set m := Fintype.card A
  obtain ⟨X₁, hX₁le, hX₁card, hX₁sum⟩ := abel_gao_extract (R := X) (by omega)
  let X' := X - X₁
  have hX'_card : X'.card = m + smallDavenport (Multiplicative A) - 1 := by
    rw [Multiset.card_sub hX₁le, hX₁card]; omega
  have hX₁_ne : X₁ ≠ 0 := Multiset.card_pos.mp (by omega)
  obtain ⟨xStar, hxStar⟩ := Multiset.exists_mem_of_ne_zero hX₁_ne
  let X₁' := X₁.erase xStar
  have hX₁'_card : X₁'.card = m - 1 := by rw [Multiset.card_erase_of_mem hxStar, hX₁card]; rfl
  have hX₁'_sum : X₁'.sum = -xStar := by
    rw [← Multiset.cons_erase hxStar, Multiset.sum_cons] at hX₁sum
    exact eq_neg_of_add_eq_zero_right hX₁sum
  let w : A := mkW xStar
  have hAug_card : m + smallDavenport (Multiplicative A) ≤ (X' + {w}).card := by
    simp [hX'_card]; omega
  obtain ⟨U, hUle, hUcard, hUsum⟩ := abel_gao_extract (R := X' + {w}) hAug_card
  by_cases hwU : w ∈ U
  · left
    let X₂ := U.erase w
    have hX₂le : X₂ ≤ X' := multiset_erase_le_of_le_add_singleton hUle
    have hX₂card : X₂.card = m - 1 := by rw [Multiset.card_erase_of_mem hwU, hUcard]; rfl
    have hX₂sum : w + X₂.sum = 0 := by
      have h1 : (w ::ₘ X₂).sum = U.sum := by rw [Multiset.cons_erase hwU]
      rw [Multiset.sum_cons, hUsum] at h1
      exact h1
    have hX₁₂ : X₁' + X₂ ≤ X := by
      refine (add_le_add (Multiset.erase_le xStar X₁) hX₂le).trans_eq ?_
      rw [add_comm X₁ X', Multiset.sub_add_cancel hX₁le]
    exact ⟨xStar, X₁', X₂, hX₁₂, hX₁'_card, hX₂card, hX₁'_sum, hX₂sum⟩
  · right
    have hUle' : U ≤ X' := multiset_le_of_le_add_singleton_notMem hUle hwU
    have hX₁U : X₁ + U ≤ X := by
      refine (add_le_add le_rfl hUle').trans_eq ?_
      rw [add_comm X₁ X', Multiset.sub_add_cancel hX₁le]
    exact ⟨X₁, U, hX₁U, hX₁card, hUcard, hX₁sum, hUsum⟩

omit [Fintype A] [DecidableEq A] in
private theorem list_interleave_sr_prod :
    ∀ (L₁ L₂ : List A), L₁.length = L₂.length →
      ((L₂.zipWith (fun c b => [GenDihedral.sr c, GenDihedral.sr b]) L₁).flatten).prod =
        GenDihedral.r (L₁.sum - L₂.sum)
  | [], [], _ => by simp
  | b :: bs, c :: cs, hlen => by
    have hlen' : bs.length = cs.length := by simpa using hlen
    have ih := list_interleave_sr_prod bs cs hlen'
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, GenDihedral.sr_mul_sr, ih, GenDihedral.r_mul_r,
      List.sum_cons]
    abel_nf

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
private theorem list_interleave_sr_coe :
    ∀ (xs ys : List A), xs.length = ys.length →
      ((ys.zipWith (fun c b => [GenDihedral.sr c, GenDihedral.sr b]) xs).flatten :
          Multiset (GenDihedral A)) =
        (xs : Multiset A).map GenDihedral.sr + (ys : Multiset A).map GenDihedral.sr
  | [], [], _ => by simp
  | [], _ :: _, hxy => by simp at hxy
  | _ :: _, [], hxy => by simp at hxy
  | a :: as, c :: cs, hxy => by
    have hxy' : as.length = cs.length := by simpa using hxy
    rw [List.zipWith_cons_cons, List.flatten_cons, ← Multiset.coe_add,
      list_interleave_sr_coe as cs hxy']
    change ({GenDihedral.sr c} + {GenDihedral.sr a} : Multiset (GenDihedral A)) +
        ((as : Multiset A).map GenDihedral.sr + (cs : Multiset A).map GenDihedral.sr) =
      (a ::ₘ (as : Multiset A)).map GenDihedral.sr + (c ::ₘ (cs : Multiset A)).map GenDihedral.sr
    rw [Multiset.map_cons, Multiset.map_cons]
    simp only [← Multiset.singleton_add]
    abel

omit [DecidableEq A] in
private theorem two_zero_rotations_prodOne {S : Multiset (GenDihedral A)} {R R₁ R₂ : Multiset A}
    (hS_eq : R.map GenDihedral.r ≤ S) (hR₁₂ : R₁ + R₂ ≤ R)
    (hR₁card : R₁.card = Fintype.card A) (hR₂card : R₂.card = Fintype.card A)
    (hR₁sum : R₁.sum = 0) (hR₂sum : R₂.sum = 0) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S := by
  refine ⟨(R₁ + R₂).map GenDihedral.r, (Multiset.map_le_map hR₁₂).trans hS_eq,
    by rw [Multiset.card_map, Multiset.card_add, hR₁card, hR₂card, GenDihedral.card, two_mul], ?_⟩
  obtain ⟨L, hL⟩ := Quotient.exists_rep (R₁ + R₂)
  have hcoeL : (L : Multiset A) = R₁ + R₂ := hL
  refine ⟨L.map GenDihedral.r, by simp [← hcoeL, Multiset.map_coe], ?_⟩
  rw [GenDihedral.list_prod_r_add]
  have hLsum : L.sum = 0 := by
    have := congrArg Multiset.sum hcoeL
    rw [Multiset.sum_coe, Multiset.sum_add, hR₁sum, hR₂sum, add_zero] at this
    exact this
  simp [hLsum]

omit [DecidableEq A] in
private theorem two_zero_reflections_prodOne {S : Multiset (GenDihedral A)} {F F₁ F₂ : Multiset A}
    (hS_eq : F.map GenDihedral.sr ≤ S) (hF₁₂ : F₁ + F₂ ≤ F)
    (hF₁card : F₁.card = Fintype.card A) (hF₂card : F₂.card = Fintype.card A)
    (hF₁sum : F₁.sum = 0) (hF₂sum : F₂.sum = 0) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S := by
  refine ⟨(F₁ + F₂).map GenDihedral.sr, (Multiset.map_le_map hF₁₂).trans hS_eq,
    by rw [Multiset.card_map, Multiset.card_add, hF₁card, hF₂card, GenDihedral.card, two_mul], ?_⟩
  obtain ⟨L₁, hL₁⟩ := Quotient.exists_rep F₁
  obtain ⟨L₂, hL₂⟩ := Quotient.exists_rep F₂
  have hcoe1 : (L₁ : Multiset A) = F₁ := hL₁
  have hcoe2 : (L₂ : Multiset A) = F₂ := hL₂
  have hlen : L₁.length = L₂.length := by
    have h1 : L₁.length = F₁.card := by simpa using congrArg Multiset.card hcoe1
    have h2 : L₂.length = F₂.card := by simpa using congrArg Multiset.card hcoe2
    rw [h1, h2, hF₁card, hF₂card]
  refine ⟨(L₂.zipWith (fun c b => [GenDihedral.sr c, GenDihedral.sr b]) L₁).flatten, ?_, ?_⟩
  · rw [list_interleave_sr_coe L₁ L₂ hlen, hcoe1, hcoe2, Multiset.map_add]
  · rw [list_interleave_sr_prod L₁ L₂ hlen]
    have hs₁ : L₁.sum = 0 := by rw [← Multiset.sum_coe, hcoe1, hF₁sum]
    have hs₂ : L₂.sum = 0 := by rw [← Multiset.sum_coe, hcoe2, hF₂sum]
    simp [hs₁, hs₂]

/-- **At Most Two Reflections Case** for ALL `GenDihedral A`:
every sequence of length `2 * |A| + d(A) + 1` in `Dih(A)` with at most `2` reflections
contains a length-`2 * |A|` product-one submultiset. -/
theorem gao_genDihedral_le_two_reflections (S : Multiset (GenDihedral A))
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hrefl : (S.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)).card ≤ 2) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S := by
  let R : Multiset A := S.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)
  let F : Multiset A := S.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)
  have hS_eq : R.map GenDihedral.r + F.map GenDihedral.sr = S := genDihedral_rot_refl_split S
  have hR_le_S : R.map GenDihedral.r ≤ S := by rw [← hS_eq]; exact Multiset.le_add_right _ _
  have hRF_card : R.card + F.card = S.card := by
    have := congrArg Multiset.card hS_eq
    simpa using this
  have hS_len : S.card = 2 * Fintype.card A + smallDavenport (Multiplicative A) + 1 := by
    rw [hcard, sConst_genDihedral, sConst_eq_smallDavenport_add_one, GenDihedral.card]
    omega
  set m := Fintype.card A
  have hm_pos : 0 < m := Fintype.card_pos
  have hcard_dih : Fintype.card (GenDihedral A) = 2 * m := GenDihedral.card
  by_cases hF_le1 : F.card ≤ 1
  · obtain ⟨R₁, R₂, hR₁₂, hR₁card, hR₂card, hR₁sum, hR₂sum⟩ :=
      abel_gao_two_zero_sum (X := R) (by omega)
    exact two_zero_rotations_prodOne hR_le_S hR₁₂ hR₁card hR₂card hR₁sum hR₂sum
  · have hF2 : F.card = 2 := by change F.card ≤ 2 at hrefl; omega
    obtain ⟨LF, hLFcoe⟩ := Quotient.exists_rep F
    have hLFlen : LF.length = 2 := by simpa [← hLFcoe] using hF2
    rcases List.length_eq_two.mp hLFlen with ⟨b₁, b₂, hLF_eq⟩
    subst hLF_eq
    let c : A := b₂ - b₁
    have hR_eq : R.card = 2 * m + smallDavenport (Multiplicative A) - 1 := by omega
    rcases abel_gao_pair_or_shifted hm_pos hR_eq (fun aStar => c - aStar) with
      ⟨aStar, R₁', R₂, hR₁₂, hR₁'_card, hR₂card, hR₁'_sum, hR₂sum⟩ |
      ⟨R₁, R₂, hR₁₂, hR₁card, hR₂card, hR₁sum, hR₂sum⟩
    · refine ⟨(R₁' + R₂).map GenDihedral.r + F.map GenDihedral.sr,
        by rw [← hS_eq]; exact add_le_add (Multiset.map_le_map hR₁₂) le_rfl,
        by simp only [Multiset.card_add, Multiset.card_map, hR₁'_card, hR₂card, hF2, hcard_dih]; omega, ?_⟩
      obtain ⟨LR, hLR⟩ := Quotient.exists_rep (R₁' + R₂)
      have hcoeLR : (LR : Multiset A) = R₁' + R₂ := hLR
      have hcoeLF : ([b₁, b₂] : Multiset A) = F := hLFcoe
      refine ⟨[GenDihedral.sr b₁, GenDihedral.sr b₂] ++ LR.map GenDihedral.r, ?_, ?_⟩
      · change ([GenDihedral.sr b₁, GenDihedral.sr b₂] : Multiset (GenDihedral A)) +
            (LR.map GenDihedral.r : Multiset (GenDihedral A)) =
          (R₁' + R₂).map GenDihedral.r + F.map GenDihedral.sr
        rw [← hcoeLF, ← hcoeLR]
        simp [Multiset.map_coe, add_comm]
      · rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
          GenDihedral.sr_mul_sr, GenDihedral.list_prod_r_add, GenDihedral.r_mul_r]
        have hLRsum : LR.sum = R₁'.sum + R₂.sum := by
          have := congrArg Multiset.sum hcoeLR
          simpa using this
        have htot : (b₂ - b₁) + LR.sum = 0 := by
          rw [hLRsum, hR₁'_sum]
          calc
            c + (-aStar + R₂.sum) = (c - aStar) + R₂.sum := by abel
            _ = 0 := hR₂sum
        simp [htot]
    · exact two_zero_rotations_prodOne hR_le_S hR₁₂ hR₁card hR₂card hR₁sum hR₂sum

/-- **At Most Two Rotations Case** for ALL `GenDihedral A` (`2 ≤ |A|`):
every sequence of length `2 * |A| + d(A) + 1` in `Dih(A)` with at most `2` rotations
contains a length-`2 * |A|` product-one submultiset. -/
theorem gao_genDihedral_le_two_rotations (hm2 : 2 ≤ Fintype.card A)
    (S : Multiset (GenDihedral A))
    (hcard : S.card = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1)
    (hrot : (S.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)).card ≤ 2) :
    HasLenProductOneSubseq (Fintype.card (GenDihedral A)) S := by
  let R : Multiset A := S.filterMap (fun x => match x with | GenDihedral.r a => some a | GenDihedral.sr _ => none)
  let F : Multiset A := S.filterMap (fun x => match x with | GenDihedral.r _ => none | GenDihedral.sr b => some b)
  have hS_eq : R.map GenDihedral.r + F.map GenDihedral.sr = S := genDihedral_rot_refl_split S
  have hF_le_S : F.map GenDihedral.sr ≤ S := by rw [← hS_eq]; exact Multiset.le_add_left _ _
  have hRF_card : R.card + F.card = S.card := by
    have := congrArg Multiset.card hS_eq
    simpa using this
  have hS_len : S.card = 2 * Fintype.card A + smallDavenport (Multiplicative A) + 1 := by
    rw [hcard, sConst_genDihedral, sConst_eq_smallDavenport_add_one, GenDihedral.card]
    omega
  set m := Fintype.card A
  have hm_pos : 0 < m := Fintype.card_pos
  have hcard_dih : Fintype.card (GenDihedral A) = 2 * m := GenDihedral.card
  by_cases hR_le1 : R.card ≤ 1
  · obtain ⟨F₁, F₂, hF₁₂, hF₁card, hF₂card, hF₁sum, hF₂sum⟩ :=
      abel_gao_two_zero_sum (X := F) (by omega)
    exact two_zero_reflections_prodOne hF_le_S hF₁₂ hF₁card hF₂card hF₁sum hF₂sum
  · have hR2 : R.card = 2 := by change R.card ≤ 2 at hrot; omega
    obtain ⟨LR, hLRcoe⟩ := Quotient.exists_rep R
    have hLRlen : LR.length = 2 := by simpa [← hLRcoe] using hR2
    rcases List.length_eq_two.mp hLRlen with ⟨a₁, a₂, hLR_eq⟩
    subst hLR_eq
    let c : A := a₁ + a₂
    have hF_eq : F.card = 2 * m + smallDavenport (Multiplicative A) - 1 := by omega
    rcases abel_gao_pair_or_shifted hm_pos hF_eq (fun bStar => c + bStar) with
      ⟨bStar, F₁', F₂, hF₁₂, hF₁'_card, hF₂card, hF₁'_sum, hF₂sum⟩ |
      ⟨F₁, F₂, hF₁₂, hF₁card, hF₂card, hF₁sum, hF₂sum⟩
    · refine ⟨R.map GenDihedral.r + (F₁' + F₂).map GenDihedral.sr,
        by rw [← hS_eq]; exact add_le_add le_rfl (Multiset.map_le_map hF₁₂),
        by simp only [Multiset.card_add, Multiset.card_map, hR2, hF₁'_card, hF₂card, hcard_dih]; omega, ?_⟩
      obtain ⟨L₁, hL₁⟩ := Quotient.exists_rep F₁'
      obtain ⟨L₂, hL₂⟩ := Quotient.exists_rep F₂
      have hL₁_pos : 1 ≤ L₁.length := by
        have := congrArg Multiset.card hL₁; simp [hF₁'_card] at this; omega
      have hL₂_pos : 1 ≤ L₂.length := by
        have := congrArg Multiset.card hL₂; simp [hF₂card] at this; omega
      cases L₁ with
      | nil => simp at hL₁_pos
      | cons b₁ bs =>
        cases L₂ with
        | nil => simp at hL₂_pos
        | cons c₁ cs =>
          have hcoe1 : ((b₁ :: bs : List A) : Multiset A) = F₁' := hL₁
          have hcoe2 : ((c₁ :: cs : List A) : Multiset A) = F₂ := hL₂
          have hcoeLR : ([a₁, a₂] : Multiset A) = R := hLRcoe
          have hlen : bs.length = cs.length := by
            have h1 : bs.length + 1 = F₁'.card := by simpa using congrArg Multiset.card hcoe1
            have h2 : cs.length + 1 = F₂.card := by simpa using congrArg Multiset.card hcoe2
            omega
          refine ⟨[GenDihedral.sr c₁, GenDihedral.r a₁, GenDihedral.r a₂, GenDihedral.sr b₁] ++
              (cs.zipWith (fun ci bi => [GenDihedral.sr ci, GenDihedral.sr bi]) bs).flatten, ?_, ?_⟩
          · rw [← Multiset.coe_add, list_interleave_sr_coe bs cs hlen, Multiset.map_add,
              ← hcoeLR, ← hcoe1, ← hcoe2]
            change ({GenDihedral.sr c₁} + ({GenDihedral.r a₁} + ({GenDihedral.r a₂} +
                {GenDihedral.sr b₁})) : Multiset (GenDihedral A)) +
                ((bs : Multiset A).map GenDihedral.sr + (cs : Multiset A).map GenDihedral.sr) =
              (a₁ ::ₘ a₂ ::ₘ (0 : Multiset A)).map GenDihedral.r +
                ((b₁ ::ₘ (bs : Multiset A)).map GenDihedral.sr +
                 (c₁ ::ₘ (cs : Multiset A)).map GenDihedral.sr)
            rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
              Multiset.map_cons, Multiset.map_cons]
            simp only [← Multiset.singleton_add, add_zero]
            abel
          · rw [List.prod_append, list_interleave_sr_prod bs cs hlen]
            simp only [List.prod_cons, List.prod_nil, mul_one, GenDihedral.r_mul_r,
              GenDihedral.r_mul_sr, GenDihedral.sr_mul_sr]
            have hs₁ : b₁ + bs.sum = F₁'.sum := by
              have := congrArg Multiset.sum hcoe1
              rw [Multiset.sum_coe, List.sum_cons] at this
              exact this
            have hs₂ : c₁ + cs.sum = F₂.sum := by
              have := congrArg Multiset.sum hcoe2
              rw [Multiset.sum_coe, List.sum_cons] at this
              exact this
            have htot : b₁ - a₂ - a₁ - c₁ + (bs.sum - cs.sum) = 0 := by
              calc
                b₁ - a₂ - a₁ - c₁ + (bs.sum - cs.sum)
                    = (b₁ + bs.sum) - (c₁ + cs.sum) - (a₁ + a₂) := by abel
                _ = F₁'.sum - F₂.sum - c := by rw [hs₁, hs₂]
                _ = (-bStar) - F₂.sum - c := by rw [hF₁'_sum]
                _ = -((c + bStar) + F₂.sum) := by abel
                _ = 0 := by rw [hF₂sum, neg_zero]
            rw [htot, GenDihedral.one_def]
    · exact two_zero_reflections_prodOne hF_le_S hF₁₂ hF₁card hF₂card hF₁sum hF₂sum

end GeneralDihedralGaoCases

end GaoNonabelian
