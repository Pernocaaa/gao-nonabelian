import GaoNonabelian.WindowAndCosetReduction
import GaoNonabelian.GenDihedral

/-!
# Augmentation-Ideal Nilpotency and Gao's Equality for Finite `p`-Groups

Develops the augmentation filtration of `𝔽_p[G]`, the index-`p` and elementary-abelian-`2`
lifting steps, and the resulting `d(G)` and `s'(G) = s(G) + |G| - 1` proofs for generalized
dihedral `2`-groups, extraspecial `2`-groups `2^{1+2(k+1)}_±`, and modular `p`-groups
`M_{p^{m+3}}`.
-/

namespace GaoNonabelian

local infix:50 " <+ " => List.Sublist

/-! ## Section 1: Finite Group Algebra `𝔽_p[G]` -/

/-- Element of the group algebra `𝔽_p[G]`, represented as coefficient functions `G → ZMod p`. -/
@[ext]
structure GroupAlg (p : ℕ) (G : Type*) where
  coeff : G → ZMod p

namespace GroupAlg

section BasicOps

variable {p : ℕ} {G : Type*}

instance : Zero (GroupAlg p G) := ⟨⟨fun _ => 0⟩⟩
instance : Add (GroupAlg p G) := ⟨fun a b => ⟨fun x => a.coeff x + b.coeff x⟩⟩
instance : Neg (GroupAlg p G) := ⟨fun a => ⟨fun x => -a.coeff x⟩⟩
instance : Sub (GroupAlg p G) := ⟨fun a b => ⟨fun x => a.coeff x - b.coeff x⟩⟩

@[simp] theorem zero_coeff (x : G) : (0 : GroupAlg p G).coeff x = 0 := rfl
@[simp] theorem add_coeff (a b : GroupAlg p G) (x : G) :
    (a + b).coeff x = a.coeff x + b.coeff x := rfl
@[simp] theorem neg_coeff (a : GroupAlg p G) (x : G) :
    (-a).coeff x = -a.coeff x := rfl
@[simp] theorem sub_coeff (a b : GroupAlg p G) (x : G) :
    (a - b).coeff x = a.coeff x - b.coeff x := rfl

instance : AddCommGroup (GroupAlg p G) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  add_comm a b := by ext x; simp [add_comm]
  neg_add_cancel a := by ext x; simp
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]
  zsmul := zsmulRec

instance [One G] [DecidableEq G] : One (GroupAlg p G) :=
  ⟨⟨fun x => if x = 1 then 1 else 0⟩⟩

@[simp] theorem one_coeff [One G] [DecidableEq G] (x : G) :
    (1 : GroupAlg p G).coeff x = if x = 1 then 1 else 0 := rfl

instance [Group G] [Fintype G] : Mul (GroupAlg p G) :=
  ⟨fun a b => ⟨fun x => ∑ y : G, a.coeff y * b.coeff (y⁻¹ * x)⟩⟩

theorem mul_coeff [Group G] [Fintype G] (a b : GroupAlg p G) (x : G) :
    (a * b).coeff x = ∑ y : G, a.coeff y * b.coeff (y⁻¹ * x) := rfl

private theorem groupAlg_mul_assoc [Group G] [Fintype G] (a b c : GroupAlg p G) :
    a * b * c = a * (b * c) := by
  ext x
  simp only [mul_coeff, Finset.sum_mul]
  calc
    ∑ z : G, ∑ y : G, a.coeff y * b.coeff (y⁻¹ * z) * c.coeff (z⁻¹ * x)
        = ∑ y : G, ∑ z : G, a.coeff y * (b.coeff (y⁻¹ * z) * c.coeff (z⁻¹ * x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          ring
    _ = ∑ y : G, a.coeff y * ∑ z : G, b.coeff (y⁻¹ * z) * c.coeff (z⁻¹ * x) := by
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ y : G, a.coeff y * ∑ w : G, b.coeff w * c.coeff (w⁻¹ * (y⁻¹ * x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun z => ?_
          change b.coeff (y⁻¹ * z) * c.coeff (z⁻¹ * x) =
            b.coeff (y⁻¹ * z) * c.coeff ((y⁻¹ * z)⁻¹ * (y⁻¹ * x))
          congr 2
          group

instance [Group G] [Fintype G] [DecidableEq G] : Ring (GroupAlg p G) where
  mul_assoc := groupAlg_mul_assoc
  one_mul a := by
    ext x
    simp [mul_coeff]
  mul_one a := by
    ext x
    simp only [mul_coeff, one_coeff]
    calc
      ∑ y : G, a.coeff y * (if y⁻¹ * x = 1 then 1 else 0)
          = ∑ y : G, if y = x then a.coeff y else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hiff : y⁻¹ * x = 1 ↔ y = x := by
              rw [inv_mul_eq_one, eq_comm]
            by_cases hy : y = x
            · simp [hy]
            · have hy' : y⁻¹ * x ≠ 1 := fun h => hy (hiff.mp h)
              simp [hy, hy']
      _ = a.coeff x := by simp
  zero_mul a := by ext x; simp [mul_coeff]
  mul_zero a := by ext x; simp [mul_coeff]
  left_distrib a b c := by
    ext x
    simp only [mul_coeff, add_coeff]
    simp_rw [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext x
    simp only [mul_coeff, add_coeff]
    simp_rw [add_mul, Finset.sum_add_distrib]

/-- Scalar multiplication by `c : ZMod p`. -/
def smul (c : ZMod p) (a : GroupAlg p G) : GroupAlg p G :=
  ⟨fun x => c * a.coeff x⟩

@[simp] theorem smul_coeff (c : ZMod p) (a : GroupAlg p G) (x : G) :
    (smul c a).coeff x = c * a.coeff x := rfl

@[simp] theorem smul_zero (c : ZMod p) : smul c (0 : GroupAlg p G) = 0 := by
  ext x; simp

@[simp] theorem zero_smul (a : GroupAlg p G) : smul (0 : ZMod p) a = 0 := by
  ext x; simp

@[simp] theorem one_smul (a : GroupAlg p G) : smul (1 : ZMod p) a = a := by
  ext x; simp

theorem smul_add (c : ZMod p) (a b : GroupAlg p G) :
    smul c (a + b) = smul c a + smul c b := by
  ext x; simp [mul_add]

theorem add_smul (c d : ZMod p) (a : GroupAlg p G) :
    smul (c + d) a = smul c a + smul d a := by
  ext x; simp [add_mul]

theorem smul_neg (c : ZMod p) (a : GroupAlg p G) :
    smul c (-a) = -smul c a := by
  ext x; simp

theorem smul_smul (c d : ZMod p) (a : GroupAlg p G) :
    smul c (smul d a) = smul (c * d) a := by
  ext x; simp [mul_assoc]

theorem smul_mul_left [Group G] [Fintype G] (c : ZMod p) (a b : GroupAlg p G) :
    smul c a * b = smul c (a * b) := by
  ext x
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem smul_mul_right [Group G] [Fintype G] (c : ZMod p) (a b : GroupAlg p G) :
    a * smul c b = smul c (a * b) := by
  ext x
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem natCast_mul_eq_smul [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (a : GroupAlg p G) :
    (n : GroupAlg p G) * a = smul (n : ZMod p) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ, add_smul, one_smul]

theorem mul_natCast_eq_smul [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (a : GroupAlg p G) :
    a * (n : GroupAlg p G) = smul (n : ZMod p) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih, Nat.cast_succ, add_smul, one_smul]

theorem natCast_eq_zero_of_dvd [Group G] [Fintype G] [DecidableEq G] {n : ℕ} (hd : p ∣ n) :
    (n : GroupAlg p G) = 0 := by
  have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
  calc
    (n : GroupAlg p G) = (n : GroupAlg p G) * 1 := (mul_one _).symm
    _ = smul (n : ZMod p) 1 := natCast_mul_eq_smul n 1
    _ = 0 := by rw [hz, zero_smul]

/-- Canonical basis element `[g]` in `𝔽_p[G]`. -/
def of [DecidableEq G] (g : G) : GroupAlg p G :=
  ⟨fun x => if x = g then 1 else 0⟩

@[simp] theorem of_coeff [DecidableEq G] (g x : G) :
    (of (p := p) g).coeff x = if x = g then 1 else 0 := rfl

@[simp] theorem of_one [One G] [DecidableEq G] : of (p := p) (1 : G) = 1 := rfl

theorem of_mul [Group G] [Fintype G] [DecidableEq G] (g h : G) :
    of (p := p) g * of h = of (g * h) := by
  ext x
  simp only [mul_coeff, of_coeff]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, one_mul]
    have hiff : g⁻¹ * x = h ↔ x = g * h := inv_mul_eq_iff_eq_mul
    by_cases hx : x = g * h
    · simp [hx]
    · have hx' : g⁻¹ * x ≠ h := fun he => hx (hiff.mp he)
      simp [hx, hx']
  · intro y _ hyg
    simp [hyg]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem of_pow [Group G] [Fintype G] [DecidableEq G] (g : G) (n : ℕ) :
    of (p := p) g ^ n = of (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, of_mul]

theorem commute_of_center [Group G] [Fintype G] [DecidableEq G] {z : G}
    (hz : z ∈ Subgroup.center G) (a : GroupAlg p G) :
    Commute (of (p := p) z) a := by
  ext x
  simp only [mul_coeff, of_coeff]
  calc
    ∑ y : G, (if y = z then (1 : ZMod p) else 0) * a.coeff (y⁻¹ * x)
        = a.coeff (z⁻¹ * x) := by simp
    _ = a.coeff (x * z⁻¹) := by
          have hinv : z⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hz
          rw [Subgroup.mem_center_iff.mp hinv x]
    _ = ∑ y : G, a.coeff y * (if y⁻¹ * x = z then 1 else 0) := by
          symm
          rw [Finset.sum_eq_single (x * z⁻¹)]
          · simp
          · intro y _ hy
            have hne : y⁻¹ * x ≠ z := by
              intro h
              apply hy
              rw [← h]
              group
            simp [hne]
          · intro h
            exact absurd (Finset.mem_univ _) h

/-- Augmentation element `1 - [g]` in `𝔽_p[G]`. -/
def aug [One G] [DecidableEq G] (g : G) : GroupAlg p G :=
  1 - of g

@[simp] theorem aug_one [One G] [DecidableEq G] : aug (p := p) (1 : G) = 0 := by
  simp [aug]

theorem of_mul_aug [Group G] [Fintype G] [DecidableEq G] (g a : G) :
    of (p := p) g * aug a = aug (g * a) - aug g := by
  simp only [aug, mul_sub, mul_one, of_mul]
  abel

theorem aug_mul_of [Group G] [Fintype G] [DecidableEq G] (a g : G) :
    aug (p := p) a * of g = aug (a * g) - aug g := by
  simp only [aug, sub_mul, one_mul, of_mul]
  abel

theorem aug_mul_eq [Group G] [Fintype G] [DecidableEq G] (a b : G) :
    aug (p := p) (a * b) = aug a * of b + aug b := by
  simp only [aug, sub_mul, one_mul, of_mul]
  abel

theorem aug_mul_eq_left [Group G] [Fintype G] [DecidableEq G] (a b : G) :
    aug (p := p) (a * b) = of a * aug b + aug a := by
  simp only [aug, mul_sub, mul_one, of_mul]
  abel

theorem of_mul_aug_conj [Group G] [Fintype G] [DecidableEq G] (g n : G) :
    of (p := p) g * aug n = aug (g * n * g⁻¹) * of g := by
  simp only [aug, mul_sub, sub_mul, mul_one, one_mul, of_mul]
  have h : g * n * g⁻¹ * g = g * n := by group
  rw [h]

theorem aug_mul_of_conj [Group G] [Fintype G] [DecidableEq G] (n g : G) :
    aug (p := p) n * of g = of g * aug (g⁻¹ * n * g) := by
  simp only [aug, sub_mul, mul_sub, one_mul, mul_one, of_mul]
  have h : g * (g⁻¹ * n * g) = n * g := by group
  rw [h]

theorem commute_aug_center [Group G] [Fintype G] [DecidableEq G] {z : G}
    (hz : z ∈ Subgroup.center G) (a : GroupAlg p G) :
    Commute (aug (p := p) z) a := by
  simpa [aug] using (Commute.one_left a).sub_left (commute_of_center hz a)

/-! ### Prime Characteristic Binomial Identity: `(1 - u)^p = 1 - u^p` -/

private theorem prime_not_dvd_factorial_lt {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, k < p → ¬ p ∣ k.factorial
  | 0, _ => by
    simp only [Nat.factorial_zero]
    exact hp.not_dvd_one
  | k + 1, hk => by
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
    · exact prime_not_dvd_factorial_lt hp k (by omega) h2

theorem prime_dvd_choose {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ p.choose i := by
  have hfact := Nat.choose_mul_factorial_mul_factorial (le_of_lt hip)
  have hdvd_p : p ∣ p.factorial := by
    rw [← Nat.mul_factorial_pred hp.ne_zero]
    exact dvd_mul_right p _
  rw [← hfact] at hdvd_p
  rcases hp.dvd_mul.mp hdvd_p with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · exact h1
    · exact absurd h2 (prime_not_dvd_factorial_lt hp i hip)
  · exact absurd h3 (prime_not_dvd_factorial_lt hp (p - i) (by omega))

theorem one_sub_pow_prime [Group G] [Fintype G] [DecidableEq G]
    (hp : p.Prime) (u : GroupAlg p G) :
    (1 - u) ^ p = 1 - u ^ p := by
  have hcomm : Commute (1 : GroupAlg p G) (-u) := Commute.one_left (-u)
  have hpow : (1 + (-u)) ^ p =
      ∑ m ∈ Finset.range (p + 1), (1 : GroupAlg p G) ^ m * (-u) ^ (p - m) * (p.choose m : GroupAlg p G) :=
    hcomm.add_pow p
  rw [sub_eq_add_neg, hpow, Finset.sum_range_succ]
  have hhead : ∑ m ∈ Finset.range p, (1 : GroupAlg p G) ^ m * (-u) ^ (p - m) * (p.choose m : GroupAlg p G) =
      (-u) ^ p := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m hm hm0
      have hmp : m < p := Finset.mem_range.mp hm
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      rw [natCast_eq_zero_of_dvd (prime_dvd_choose hp hmpos hmp), mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr hp.pos) h0
  rw [hhead]
  simp only [one_pow, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have hneg : (-u) ^ p = -(u ^ p) := by
    rw [neg_pow]
    rcases hp.eq_two_or_odd with rfl | hodd
    · rw [neg_one_sq, one_mul]
      have h2 : u ^ 2 + u ^ 2 = 0 := by
        calc
          u ^ 2 + u ^ 2 = (1 + 1 : GroupAlg 2 G) * u ^ 2 := by rw [add_mul, one_mul]
          _ = ((2 : ℕ) : GroupAlg 2 G) * u ^ 2 := by norm_num
          _ = 0 := by rw [natCast_eq_zero_of_dvd (dvd_refl 2), zero_mul]
      exact eq_neg_of_add_eq_zero_left h2
    · have hodd' : Odd p := Nat.odd_iff.mpr hodd
      rw [hodd'.neg_one_pow, neg_one_mul]
  rw [hneg, add_comm, sub_eq_add_neg]

theorem one_sub_pow_prime_pow [Group G] [Fintype G] [DecidableEq G]
    (hp : p.Prime) (u : GroupAlg p G) (e : ℕ) :
    (1 - u) ^ (p ^ e) = 1 - u ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, one_sub_pow_prime hp, ← pow_mul]

theorem aug_pow_prime_pow [Group G] [Fintype G] [DecidableEq G]
    (hp : p.Prime) (g : G) (e : ℕ) :
    aug (p := p) g ^ (p ^ e) = aug (g ^ (p ^ e)) := by
  rw [aug, one_sub_pow_prime_pow hp, of_pow, aug]

theorem one_sub_pow_pred_prime [Group G] [Fintype G] [DecidableEq G]
    (hp : p.Prime) (u : GroupAlg p G) :
    (1 - u) ^ (p - 1) = ∑ k ∈ Finset.range p, u ^ k := by
  have hcoeff : ∀ k : ℕ, k < p →
      (-1 : ZMod p) ^ k * ((p - 1).choose k : ZMod p) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hpas : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
        simpa [Nat.succ_eq_add_one, hp1] using (Nat.choose_succ_succ (p - 1) k).symm
      have hpas_z : ((p - 1).choose k : ZMod p) + ((p - 1).choose (k + 1) : ZMod p) = 0 := by
        have h0 : (p.choose (k + 1) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (prime_dvd_choose hp (Nat.succ_pos k) hk)
        calc
          ((p - 1).choose k : ZMod p) + ((p - 1).choose (k + 1) : ZMod p)
              = ((p.choose (k + 1) : ℕ) : ZMod p) := by norm_cast; rw [hpas]
          _ = 0 := h0
      have hneg : ((p - 1).choose (k + 1) : ZMod p) = -((p - 1).choose k : ZMod p) :=
        eq_neg_of_add_eq_zero_right hpas_z
      calc
        (-1 : ZMod p) ^ (k + 1) * ((p - 1).choose (k + 1) : ZMod p)
            = ((-1 : ZMod p) ^ k * (-1)) * (-((p - 1).choose k : ZMod p)) := by
              rw [pow_succ, hneg]
        _ = (-1 : ZMod p) ^ k * ((p - 1).choose k : ZMod p) := by ring
        _ = 1 := ih'
  have hneg_pow : ∀ k : ℕ, (-u) ^ k = smul ((-1 : ZMod p) ^ k) (u ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_left, mul_neg]
      ext x
      simp only [neg_coeff, smul_coeff]
      rw [pow_succ, pow_succ u k]
      ring
  have hcomm : Commute (-u) (1 : GroupAlg p G) := Commute.one_right (-u)
  have hpow : (-u + 1) ^ (p - 1) =
      ∑ k ∈ Finset.range (p - 1 + 1),
        (-u) ^ k * (1 : GroupAlg p G) ^ (p - 1 - k) * ((p - 1).choose k : GroupAlg p G) :=
    hcomm.add_pow (p - 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [sub_eq_add_neg, add_comm, hpow, hp1]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k < p := Finset.mem_range.mp hk
  have h1 : (1 : GroupAlg p G) ^ (p - 1 - k) = 1 := one_pow _
  rw [h1, mul_one, hneg_pow, mul_natCast_eq_smul, smul_smul,
    mul_comm ((p - 1).choose k : ZMod p), hcoeff k hkp, one_smul]

theorem aug_pow_pred_prime [Group G] [Fintype G] [DecidableEq G]
    (hp : p.Prime) (g : G) :
    aug (p := p) g ^ (p - 1) = ∑ k ∈ Finset.range p, of (p := p) (g ^ k) := by
  rw [aug, one_sub_pow_pred_prime hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact of_pow g k

/-! ### Group Homomorphism Pushforward `mapAlg` -/

/-- Algebra homomorphism `𝔽_p[G] →+* 𝔽_p[H]` induced by `f : G →* H`. -/
def mapAlg {H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (f : G →* H) : GroupAlg p G →+* GroupAlg p H where
  toFun a := ⟨fun y => ∑ x : G, if f x = y then a.coeff x else 0⟩
  map_one' := by
    ext y
    simp only [one_coeff]
    rw [Finset.sum_eq_single (1 : G)]
    · by_cases hy : y = 1
      · subst hy; simp
      · have hy' : (1 : H) ≠ y := Ne.symm hy
        simp [hy, hy']
    · intro x _ hx1
      simp [hx1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  map_mul' a b := by
    ext y
    change (∑ x : G, if f x = y then ∑ u : G, a.coeff u * b.coeff (u⁻¹ * x) else 0) =
      ∑ v : H, (∑ u : G, if f u = v then a.coeff u else 0) *
        (∑ w : G, if f w = v⁻¹ * y then b.coeff w else 0)
    have hL : (∑ x : G, if f x = y then ∑ u : G, a.coeff u * b.coeff (u⁻¹ * x) else 0) =
        ∑ u : G, ∑ w : G, if f (u * w) = y then a.coeff u * b.coeff w else 0 := by
      calc
        ∑ x : G, (if f x = y then ∑ u : G, a.coeff u * b.coeff (u⁻¹ * x) else 0)
            = ∑ x : G, ∑ u : G, if f x = y then a.coeff u * b.coeff (u⁻¹ * x) else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
        _ = ∑ u : G, ∑ x : G, if f x = y then a.coeff u * b.coeff (u⁻¹ * x) else 0 :=
              Finset.sum_comm
        _ = ∑ u : G, ∑ w : G, if f (u * w) = y then a.coeff u * b.coeff w else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun x => ?_
              change (if f x = y then a.coeff u * b.coeff (u⁻¹ * x) else 0) =
                (if f (u * (u⁻¹ * x)) = y then a.coeff u * b.coeff (u⁻¹ * x) else 0)
              rw [mul_inv_cancel_left]
    have hR : (∑ v : H, (∑ u : G, if f u = v then a.coeff u else 0) *
          (∑ w : G, if f w = v⁻¹ * y then b.coeff w else 0)) =
        ∑ u : G, ∑ w : G, if f (u * w) = y then a.coeff u * b.coeff w else 0 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ v : H, ∑ u : G, ∑ w : G,
            (if f u = v then a.coeff u else 0) * (if f w = v⁻¹ * y then b.coeff w else 0)
            = ∑ u : G, ∑ w : G, ∑ v : H,
                (if f u = v then a.coeff u else 0) * (if f w = v⁻¹ * y then b.coeff w else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : G, ∑ w : G, if f (u * w) = y then a.coeff u * b.coeff w else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_eq_single (f u)]
              · simp only [↓reduceIte, map_mul]
                have hiff : f w = (f u)⁻¹ * y ↔ f u * f w = y := eq_inv_mul_iff_mul_eq
                by_cases h : f u * f w = y
                · have h' : f w = (f u)⁻¹ * y := hiff.mpr h
                  simp [h']
                · have h' : f w ≠ (f u)⁻¹ * y := fun he => h (hiff.mp he)
                  simp [h, h']
              · intro v _ hv
                simp [Ne.symm hv]
              · intro h
                exact absurd (Finset.mem_univ _) h
    exact hL.trans hR.symm
  map_zero' := by ext y; simp
  map_add' a b := by
    ext y
    simp only [add_coeff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = y <;> simp [h]

@[simp] theorem mapAlg_of {H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →* H) (g : G) :
    mapAlg (p := p) f (of g) = of (f g) := by
  ext y
  change (∑ x : G, if f x = y then (if x = g then (1 : ZMod p) else 0) else 0) =
    if y = f g then 1 else 0
  rw [Finset.sum_eq_single g]
  · simp [eq_comm]
  · intro x _ hxg
    simp [hxg]
  · intro h
    exact absurd (Finset.mem_univ _) h

@[simp] theorem mapAlg_aug {H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →* H) (g : G) :
    mapAlg (p := p) f (aug g) = aug (f g) := by
  simp [aug, map_sub, mapAlg_of]

theorem mapAlg_list_prod {H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →* H) (L : List (GroupAlg p G)) :
    mapAlg (p := p) f L.prod = (L.map (mapAlg (p := p) f)).prod := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

end BasicOps

end GroupAlg

/-! ## Section 2: Sublist Expansion and `AugNilpotent` -/

section AugmentationNilpotency

/-- `AugNilpotent p G m` asserts that every product of `m` augmentation elements in `𝔽_p[G]`
vanishes. -/
def AugNilpotent (p : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : Prop :=
  ∀ L : List G, L.length = m → (L.map (GroupAlg.aug (p := p))).prod = 0

/-- All sublists of `L` listed recursively (with duplicates preserved). -/
def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: rest => allSublists rest ++ (allSublists rest).map (a :: ·)

private theorem mem_allSublists {α : Type*} :
    ∀ (L M : List α), M ∈ allSublists L → M <+ L
  | [], M, hM => by
    simp only [allSublists, List.mem_singleton] at hM
    subst hM
    exact List.Sublist.slnil
  | a :: rest, M, hM => by
    simp only [allSublists, List.mem_append, List.mem_map] at hM
    rcases hM with h | ⟨M', hM', rfl⟩
    · exact List.Sublist.cons a (mem_allSublists rest M h)
    · exact (mem_allSublists rest M' hM').cons_cons a

private theorem nil_mem_allSublists {α : Type*} (L : List α) : [] ∈ allSublists L := by
  induction L with
  | nil => simp [allSublists]
  | cons a rest ih => simp [allSublists, ih]

private theorem count_nil_allSublists {α : Type*} [DecidableEq α] (L : List α) :
    (allSublists L).count [] = 1 := by
  induction L with
  | nil => simp [allSublists]
  | cons a rest ih =>
    rw [allSublists, List.count_append, ih]
    have h0 : [] ∉ (allSublists rest).map (a :: ·) := by simp
    rw [List.count_eq_zero.mpr h0, add_zero]

private theorem aug_prod_eq_sublists_sum {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ∀ L : List G,
      (L.map (GroupAlg.aug (p := p))).prod =
        ((allSublists L).map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ M.length) (GroupAlg.of M.prod))).sum
  | [] => by simp [allSublists]
  | g :: rest => by
    have ih := aug_prod_eq_sublists_sum (p := p) rest
    simp only [List.map_cons, List.prod_cons, ih, GroupAlg.aug, sub_mul, one_mul]
    rw [allSublists, List.map_append, List.sum_append, sub_eq_add_neg]
    congr 1
    rw [List.map_map]
    clear ih
    have hneg : ∀ xs : List (List G),
        -((xs.map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ M.length) (GroupAlg.of (g * M.prod)))).sum) =
          (xs.map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ (g :: M).length)
            (GroupAlg.of (g :: M).prod))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons M ms ihs =>
        simp only [List.map_cons, List.sum_cons, neg_add_rev]
        rw [add_comm, ← ihs]
        congr 1
        ext x
        simp [pow_succ, mul_comm]
    calc
      -(GroupAlg.of (p := p) g *
          ((allSublists rest).map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ M.length)
            (GroupAlg.of M.prod))).sum)
          = -(((allSublists rest).map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ M.length)
              (GroupAlg.of (p := p) (g * M.prod)))).sum) := by
            congr 1
            induction (allSublists rest) with
            | nil => simp
            | cons M ms ihs =>
              simp only [List.map_cons, List.sum_cons, mul_add, ihs]
              rw [GroupAlg.smul_mul_right, GroupAlg.of_mul]
      _ = ((allSublists rest).map (fun M => GroupAlg.smul ((-1 : ZMod p) ^ (g :: M).length)
            (GroupAlg.of (p := p) (g :: M).prod))).sum := hneg (allSublists rest)

private theorem list_sum_coeff {p : ℕ} {G : Type*} (xs : List (GroupAlg p G)) (x : G) :
    xs.sum.coeff x = (xs.map (fun a => a.coeff x)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- If `(L.map aug).prod = 0` in `𝔽_p[G]` (`p` prime), then `L` has a nonempty product-one sublist. -/
theorem ordered_productOne_of_aug_prod_zero {p : ℕ} {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fact p.Prime] {L : List G}
    (h0 : (L.map (GroupAlg.aug (p := p))).prod = 0) :
    ∃ M, M <+ L ∧ M ≠ [] ∧ M.prod = 1 := by
  have hcoeff : ((L.map (GroupAlg.aug (p := p))).prod).coeff (1 : G) = 0 := by
    rw [h0, GroupAlg.zero_coeff]
  rw [aug_prod_eq_sublists_sum, list_sum_coeff, List.map_map] at hcoeff
  dsimp only [Function.comp_def] at hcoeff
  by_contra hno
  push Not at hno
  have hterm : ∀ M ∈ allSublists L,
      (GroupAlg.smul ((-1 : ZMod p) ^ M.length) (GroupAlg.of (p := p) M.prod)).coeff (1 : G) =
        if M = [] then 1 else 0 := by
    intro M hM
    simp only [GroupAlg.smul_coeff, GroupAlg.of_coeff]
    by_cases hMnil : M = []
    · subst hMnil
      simp
    · have hMp : M.prod ≠ 1 := hno M (mem_allSublists L M hM) hMnil
      simp [hMnil, Ne.symm hMp]
  have hsum_eq :
      ((allSublists L).map (fun M =>
        (GroupAlg.smul ((-1 : ZMod p) ^ M.length) (GroupAlg.of (p := p) M.prod)).coeff (1 : G))).sum =
      ((allSublists L).map (fun M => if M = [] then (1 : ZMod p) else 0)).sum := by
    congr 1
    exact List.map_congr_left hterm
  have hcount_sum : ∀ xs : List (List G),
      (xs.map (fun M => if M = [] then (1 : ZMod p) else 0)).sum = (xs.count [] : ZMod p) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases ha : a = []
      · subst ha
        simp [add_comm]
      · simp [ha]
  rw [hsum_eq, hcount_sum, count_nil_allSublists] at hcoeff
  have h10 : (1 : ZMod p) = 0 := by simp at hcoeff
  exact one_ne_zero h10

theorem sConst_le_of_augNilpotent {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) (h : AugNilpotent p G m) :
    sConst G ≤ m := by
  have hd : smallDavenport G ≤ m - 1 := by
    apply smallDavenport_le_of_forall
    intro S hScard
    rcases Quotient.exists_rep S with ⟨L, hL⟩
    have hLlen : L.length = m := by
      have hc := congrArg Multiset.card hL
      change (L : Multiset G).card = S.card at hc
      rw [Multiset.coe_card, hScard] at hc
      omega
    obtain ⟨M, hMsub, hMne, hMprod⟩ := ordered_productOne_of_aug_prod_zero (h L hLlen)
    refine ⟨(M : Multiset G), ?_, ?_, ⟨M, rfl, hMprod⟩⟩
    · rw [← hL]
      exact Multiset.coe_le.mpr hMsub.subperm
    · intro h0
      apply hMne
      have hc := congrArg Multiset.card h0
      simp only [Multiset.coe_card, Multiset.card_zero] at hc
      exact List.eq_nil_of_length_eq_zero hc
  rw [sConst_eq_smallDavenport_add_one]
  omega

theorem augNilpotent_of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) {m : ℕ} (hG : AugNilpotent p G m) :
    AugNilpotent p H m := by
  intro L hL
  have hL' : (L.map e.symm).length = m := by simpa using hL
  have h0 := congrArg (GroupAlg.mapAlg (p := p) e.toMonoidHom) (hG (L.map e.symm) hL')
  rw [map_zero, GroupAlg.mapAlg_list_prod, List.map_map, List.map_map] at h0
  dsimp only [Function.comp_def] at h0
  have hcongr : L.map (fun x => GroupAlg.mapAlg (p := p) e.toMonoidHom (GroupAlg.aug (p := p) (e.symm x))) =
      L.map (GroupAlg.aug (p := p)) := by
    refine List.map_congr_left fun x _ => ?_
    simp
  rwa [hcongr] at h0

theorem augNilpotent_mono {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : AugNilpotent p G m₁) :
    AugNilpotent p G m₂ := by
  intro L hL
  have htake : (L.take m₁).length = m₁ := by simp [hL, hle]
  have hsplit : L = L.take m₁ ++ L.drop m₁ := (List.take_append_drop m₁ L).symm
  rw [hsplit, List.map_append, List.prod_append, h (L.take m₁) htake, zero_mul]

end AugmentationNilpotency

/-! ## Section 3: Normal Subgroup Augmentation Powers, Direct Products & Universal Gao Criterion -/

section SubgroupAugPow

/-- `InSubgroupAugPow p N k a` holds when `a : GroupAlg p G` lies in the left ideal
`𝔽_p[G] · I(𝔽_p[N])^k` generated by products of `k` augmentation elements `1 - [n]` with `n ∈ N`
(which is a two-sided ideal when `N.Normal`). -/
inductive InSubgroupAugPow (p : ℕ) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N : Subgroup G) : ℕ → GroupAlg p G → Prop
  | zero (k : ℕ) : InSubgroupAugPow p N k 0
  | add {k : ℕ} {a b : GroupAlg p G} :
      InSubgroupAugPow p N k a → InSubgroupAugPow p N k b → InSubgroupAugPow p N k (a + b)
  | neg {k : ℕ} {a : GroupAlg p G} :
      InSubgroupAugPow p N k a → InSubgroupAugPow p N k (-a)
  | smul {k : ℕ} (c : ZMod p) {a : GroupAlg p G} :
      InSubgroupAugPow p N k a → InSubgroupAugPow p N k (GroupAlg.smul c a)
  | gen {k : ℕ} (g : G) (L : List N) (hL : L.length = k) :
      InSubgroupAugPow p N k
        (GroupAlg.of (p := p) g * (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod)

theorem groupAlg_eq_sum_smul_of {p : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (a : GroupAlg p G) :
    a = ∑ x : G, GroupAlg.smul (a.coeff x) (GroupAlg.of (p := p) x) := by
  ext y
  have hcoeff : ∀ (s : Finset G) (f : G → GroupAlg p G),
      (∑ x ∈ s, f x).coeff y = ∑ x ∈ s, (f x).coeff y := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih => simp [hz, ih]
  rw [hcoeff]
  simp only [GroupAlg.smul_coeff, GroupAlg.of_coeff]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    simp [Ne.symm hxy]
  · intro h
    exact absurd (Finset.mem_univ y) h

private theorem list_prod_aug_mul_of {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N : Subgroup G) [N.Normal] (h : G) (L : List N) :
    (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod * GroupAlg.of h =
      GroupAlg.of h *
        ((L.map (fun n : N =>
          (⟨h⁻¹ * (n : G) * h, Subgroup.Normal.conj_mem' ‹N.Normal› (n : G) n.2 h⟩ : N))).map
            (fun n : N => GroupAlg.aug (p := p) (n : G))).prod := by
  induction L with
  | nil => simp
  | cons n rest ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
    rw [← mul_assoc (GroupAlg.aug (p := p) (n : G)), GroupAlg.aug_mul_of_conj]
    simp only [mul_assoc]

theorem inSubgroupAugPow_sub {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {k : ℕ} {a b : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) (hb : InSubgroupAugPow p N k b) :
    InSubgroupAugPow p N k (a - b) := by
  rw [sub_eq_add_neg]
  exact InSubgroupAugPow.add ha (InSubgroupAugPow.neg hb)

theorem inSubgroupAugPow_aug_mem {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {n : G} (hn : n ∈ N) :
    InSubgroupAugPow p N 1 (GroupAlg.aug (p := p) n) := by
  simpa using InSubgroupAugPow.gen (p := p) (N := N) (1 : G) [⟨n, hn⟩] rfl

theorem inSubgroupAugPow_of_mul_left {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {k : ℕ} (h : G) {a : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) :
    InSubgroupAugPow p N k (GroupAlg.of (p := p) h * a) := by
  induction ha with
  | zero =>
    rw [mul_zero]
    exact InSubgroupAugPow.zero _
  | add _ _ iha ihb =>
    rw [mul_add]
    exact InSubgroupAugPow.add iha ihb
  | neg _ iha =>
    rw [mul_neg]
    exact InSubgroupAugPow.neg iha
  | smul c _ iha =>
    rw [GroupAlg.smul_mul_right]
    exact InSubgroupAugPow.smul c iha
  | gen g L hL =>
    rw [← mul_assoc, GroupAlg.of_mul]
    exact InSubgroupAugPow.gen (h * g) L hL

theorem inSubgroupAugPow_of_mul_right {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} [N.Normal] {k : ℕ} (h : G) {a : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) :
    InSubgroupAugPow p N k (a * GroupAlg.of (p := p) h) := by
  induction ha with
  | zero =>
    rw [zero_mul]
    exact InSubgroupAugPow.zero _
  | add _ _ iha ihb =>
    rw [add_mul]
    exact InSubgroupAugPow.add iha ihb
  | neg _ iha =>
    rw [neg_mul]
    exact InSubgroupAugPow.neg iha
  | smul c _ iha =>
    rw [GroupAlg.smul_mul_left]
    exact InSubgroupAugPow.smul c iha
  | gen g L hL =>
    rw [mul_assoc, list_prod_aug_mul_of N h L, ← mul_assoc, GroupAlg.of_mul]
    exact InSubgroupAugPow.gen (g * h) _ (by simpa using hL)

theorem inSubgroupAugPow_sum {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → GroupAlg p G)
    (hf : ∀ i ∈ s, InSubgroupAugPow p N k (f i)) :
    InSubgroupAugPow p N k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact InSubgroupAugPow.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact InSubgroupAugPow.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem inSubgroupAugPow_mul_left {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {k : ℕ} (b : GroupAlg p G) {a : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) :
    InSubgroupAugPow p N k (b * a) := by
  rw [groupAlg_eq_sum_smul_of (p := p) b, Finset.sum_mul]
  refine inSubgroupAugPow_sum Finset.univ _ fun x _ => ?_
  rw [GroupAlg.smul_mul_left]
  exact InSubgroupAugPow.smul _ (inSubgroupAugPow_of_mul_left x ha)

theorem inSubgroupAugPow_mul_right {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} [N.Normal] {k : ℕ} {a : GroupAlg p G} (b : GroupAlg p G)
    (ha : InSubgroupAugPow p N k a) :
    InSubgroupAugPow p N k (a * b) := by
  rw [groupAlg_eq_sum_smul_of (p := p) b, Finset.mul_sum]
  refine inSubgroupAugPow_sum Finset.univ _ fun x _ => ?_
  rw [GroupAlg.smul_mul_right]
  exact InSubgroupAugPow.smul _ (inSubgroupAugPow_of_mul_right x ha)

theorem inSubgroupAugPow_zero_of_all {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N : Subgroup G) (a : GroupAlg p G) :
    InSubgroupAugPow p N 0 a := by
  have h1 : InSubgroupAugPow p N 0 (1 : GroupAlg p G) := by
    simpa using InSubgroupAugPow.gen (p := p) (N := N) (1 : G) [] rfl
  simpa using inSubgroupAugPow_mul_left a h1

theorem inSubgroupAugPow_mul {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} [N.Normal] {k l : ℕ} {a b : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) (hb : InSubgroupAugPow p N l b) :
    InSubgroupAugPow p N (k + l) (a * b) := by
  induction ha generalizing b with
  | zero =>
    rw [zero_mul]
    exact InSubgroupAugPow.zero _
  | add _ _ iha ihb =>
    rw [add_mul]
    exact InSubgroupAugPow.add (iha hb) (ihb hb)
  | neg _ iha =>
    rw [neg_mul]
    exact InSubgroupAugPow.neg (iha hb)
  | smul c _ iha =>
    rw [GroupAlg.smul_mul_left]
    exact InSubgroupAugPow.smul c (iha hb)
  | gen g L hL =>
    induction hb with
    | zero =>
      rw [mul_zero]
      exact InSubgroupAugPow.zero _
    | add _ _ iha' ihb' =>
      rw [mul_add]
      exact InSubgroupAugPow.add iha' ihb'
    | neg _ iha' =>
      rw [mul_neg]
      exact InSubgroupAugPow.neg iha'
    | smul c _ iha' =>
      rw [GroupAlg.smul_mul_right]
      exact InSubgroupAugPow.smul c iha'
    | gen g' L' hL' =>
      let Lconj : List N := L.map (fun n : N =>
        (⟨g'⁻¹ * (n : G) * g', Subgroup.Normal.conj_mem' ‹N.Normal› (n : G) n.2 g'⟩ : N))
      have heq :
          (GroupAlg.of (p := p) g * (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) *
            (GroupAlg.of (p := p) g' * (L'.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) =
          GroupAlg.of (p := p) (g * g') *
            ((Lconj ++ L').map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod := by
        calc
          (GroupAlg.of (p := p) g * (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) *
              (GroupAlg.of (p := p) g' * (L'.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod)
              = GroupAlg.of (p := p) g *
                  ((L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod * GroupAlg.of g') *
                  (L'.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod := by group
          _ = (GroupAlg.of (p := p) g * GroupAlg.of g') *
                ((Lconj.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod *
                 (L'.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) := by
                rw [list_prod_aug_mul_of N g' L]
                simp only [Lconj, mul_assoc]
          _ = GroupAlg.of (p := p) (g * g') *
                ((Lconj ++ L').map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod := by
                rw [GroupAlg.of_mul, List.map_append, List.prod_append]
      rw [heq]
      exact InSubgroupAugPow.gen (g * g') (Lconj ++ L') (by simp [Lconj, hL, hL'])

theorem inSubgroupAugPow_anti_pow {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} [N.Normal] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {a : GroupAlg p G}
    (ha : InSubgroupAugPow p N k₂ a) :
    InSubgroupAugPow p N k₁ a := by
  induction ha with
  | zero => exact InSubgroupAugPow.zero _
  | add _ _ iha ihb => exact InSubgroupAugPow.add iha ihb
  | neg _ iha => exact InSubgroupAugPow.neg iha
  | smul c _ iha => exact InSubgroupAugPow.smul c iha
  | gen g L hL =>
    have hsplit : L = L.take k₁ ++ L.drop k₁ := (List.take_append_drop k₁ L).symm
    have heq : GroupAlg.of (p := p) g * (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod =
        (GroupAlg.of (p := p) g *
          ((L.take k₁).map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) *
          ((L.drop k₁).map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod := by
      conv_lhs => rw [hsplit, List.map_append, List.prod_append, ← mul_assoc]
    rw [heq]
    have hpre : InSubgroupAugPow p N k₁
        (GroupAlg.of (p := p) g *
          ((L.take k₁).map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) :=
      InSubgroupAugPow.gen g (L.take k₁) (by simp [hL, hle])
    exact inSubgroupAugPow_mul_right _ hpre

theorem inSubgroupAugPow_mono_subgroup {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H K : Subgroup G} (hHK : H ≤ K) {k : ℕ} {a : GroupAlg p G}
    (ha : InSubgroupAugPow p H k a) :
    InSubgroupAugPow p K k a := by
  induction ha with
  | zero => exact InSubgroupAugPow.zero _
  | add _ _ iha ihb => exact InSubgroupAugPow.add iha ihb
  | neg _ iha => exact InSubgroupAugPow.neg iha
  | smul c _ iha => exact InSubgroupAugPow.smul c iha
  | gen g L hL =>
    let f : H → K := fun n => ⟨n.1, hHK n.2⟩
    have hcongr : L.map (fun n : H => GroupAlg.aug (p := p) (n : G)) =
        (L.map f).map (fun n : K => GroupAlg.aug (p := p) (n : G)) := by
      rw [List.map_map]
      rfl
    rw [hcongr]
    exact InSubgroupAugPow.gen g (L.map f) (by simpa using hL)

theorem inSubgroupAugPow_zero_of_augNilpotent {p : ℕ} {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {N : Subgroup G} [Fintype N] {m : ℕ}
    (hN : AugNilpotent p N m) {a : GroupAlg p G} (ha : InSubgroupAugPow p N m a) :
    a = 0 := by
  induction ha with
  | zero => rfl
  | add _ _ iha ihb => simp [iha, ihb]
  | neg _ iha => simp [iha]
  | smul c _ iha => simp [iha]
  | gen g L hL =>
    have h0 := congrArg (GroupAlg.mapAlg (p := p) N.subtype) (hN L hL)
    rw [map_zero, GroupAlg.mapAlg_list_prod, List.map_map] at h0
    have heq : L.map (GroupAlg.mapAlg (p := p) N.subtype ∘ GroupAlg.aug (p := p)) =
        L.map (fun n : N => GroupAlg.aug (p := p) (n : G)) := by
      refine List.map_congr_left fun n _ => ?_
      simp
    rw [heq] at h0
    rw [h0, mul_zero]

theorem mapAlg_smul {p : ℕ} {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (f : G →* H) (c : ZMod p) (a : GroupAlg p G) :
    GroupAlg.mapAlg (p := p) f (GroupAlg.smul c a) = GroupAlg.smul c (GroupAlg.mapAlg f a) := by
  ext y
  change (∑ x : G, if f x = y then c * a.coeff x else 0) =
    c * (∑ x : G, if f x = y then a.coeff x else 0)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = y <;> simp [hx]

theorem inSubgroupAugPow_mapAlg {p : ℕ} {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (f : G →* H) {N : Subgroup G} {k : ℕ} {a : GroupAlg p G}
    (ha : InSubgroupAugPow p N k a) :
    InSubgroupAugPow p (N.map f) k (GroupAlg.mapAlg (p := p) f a) := by
  induction ha with
  | zero =>
    rw [map_zero]
    exact InSubgroupAugPow.zero _
  | add _ _ iha ihb =>
    rw [map_add]
    exact InSubgroupAugPow.add iha ihb
  | neg _ iha =>
    rw [map_neg]
    exact InSubgroupAugPow.neg iha
  | smul c _ iha =>
    rw [mapAlg_smul]
    exact InSubgroupAugPow.smul c iha
  | gen g L hL =>
    rw [map_mul, GroupAlg.mapAlg_of, GroupAlg.mapAlg_list_prod, List.map_map]
    let L' : List (N.map f) := L.map (fun n : N => ⟨f (n : G), Subgroup.mem_map_of_mem f n.2⟩)
    have hcongr : L.map (GroupAlg.mapAlg (p := p) f ∘ fun n : N => GroupAlg.aug (p := p) (n : G)) =
        L'.map (fun n : N.map f => GroupAlg.aug (p := p) (n : H)) := by
      rw [List.map_map]
      refine List.map_congr_left fun n _ => ?_
      simp
    rw [hcongr]
    exact InSubgroupAugPow.gen (f g) L' (by rw [List.length_map]; exact hL)

/-! ### Direct Product Preservation (`augNilpotent_prod` & `gao_prod_of_augNilpotent`) -/

private inductive InBiPow (p : ℕ) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N₁ N₂ : Subgroup G) : ℕ → GroupAlg p G → Prop
  | zero (s : ℕ) : InBiPow p N₁ N₂ s 0
  | add {s : ℕ} {a b : GroupAlg p G} :
      InBiPow p N₁ N₂ s a → InBiPow p N₁ N₂ s b → InBiPow p N₁ N₂ s (a + b)
  | neg {s : ℕ} {a : GroupAlg p G} :
      InBiPow p N₁ N₂ s a → InBiPow p N₁ N₂ s (-a)
  | atom (a b : ℕ) {x : GroupAlg p G} :
      InSubgroupAugPow p N₁ a x → InSubgroupAugPow p N₂ b x → InBiPow p N₁ N₂ (a + b) x

/-- **Direct Product Nilpotency Preservation**: if `I(𝔽_p[G₁])^{m₁} = 0` and `I(𝔽_p[G₂])^{m₂} = 0`,
then `I(𝔽_p[G₁ × G₂])^{m₁ + m₂ - 1} = 0`. -/
theorem augNilpotent_prod {p : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : AugNilpotent p G₁ m₁) (h₂ : AugNilpotent p G₂ m₂) :
    AugNilpotent p (G₁ × G₂) (m₁ + m₂ - 1) := by
  classical
  let N₁ : Subgroup (G₁ × G₂) := (MonoidHom.inl G₁ G₂).range
  let N₂ : Subgroup (G₁ × G₂) := (MonoidHom.inr G₁ G₂).range
  have hN₁_norm : N₁.Normal := by
    constructor
    rintro n ⟨g₁, rfl⟩ g
    refine ⟨g.1 * g₁ * g.1⁻¹, Prod.ext (by simp) (by simp)⟩
  have hN₂_norm : N₂.Normal := by
    constructor
    rintro n ⟨g₂, rfl⟩ g
    refine ⟨g.2 * g₂ * g.2⁻¹, Prod.ext (by simp) (by simp)⟩
  let : Fintype N₁ := inferInstance
  let : Fintype N₂ := inferInstance
  let e₁ : G₁ ≃* N₁ :=
    { toFun := fun g₁ => ⟨(g₁, 1), g₁, rfl⟩
      invFun := fun n => n.1.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨p, g₁, rfl⟩; rfl
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  let e₂ : G₂ ≃* N₂ :=
    { toFun := fun g₂ => ⟨(1, g₂), g₂, rfl⟩
      invFun := fun n => n.1.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨p, g₂, rfl⟩; rfl
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  have hN₁_nil : AugNilpotent p N₁ m₁ := augNilpotent_of_mulEquiv e₁ h₁
  have hN₂_nil : AugNilpotent p N₂ m₂ := augNilpotent_of_mulEquiv e₂ h₂
  have hstep : ∀ (g : G₁ × G₂) (s : ℕ) (x : GroupAlg p (G₁ × G₂)),
      InBiPow p N₁ N₂ s x → InBiPow p N₁ N₂ (s + 1) (GroupAlg.aug (p := p) g * x) := by
    rintro ⟨g₁, g₂⟩ s x hx
    have hsplit : GroupAlg.aug (p := p) (g₁, g₂) =
        GroupAlg.aug (g₁, (1 : G₂)) * GroupAlg.of ((1 : G₁), g₂) + GroupAlg.aug ((1 : G₁), g₂) := by
      have h : (g₁, g₂) = (g₁, (1 : G₂)) * ((1 : G₁), g₂) := by simp
      conv_lhs => rw [h, GroupAlg.aug_mul_eq]
    rw [hsplit, add_mul]
    refine InBiPow.add ?_ ?_
    · induction hx with
      | zero =>
        rw [mul_zero]
        exact InBiPow.zero _
      | add _ _ iha ihb =>
        rw [mul_add]
        exact InBiPow.add iha ihb
      | neg _ iha =>
        rw [mul_neg]
        exact InBiPow.neg iha
      | atom a b hx₁ hx₂ =>
        rw [show (a + b) + 1 = (1 + a) + b by omega]
        refine InBiPow.atom (1 + a) b ?_ ?_
        · rw [mul_assoc]
          refine inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem ⟨g₁, rfl⟩) ?_
          exact inSubgroupAugPow_of_mul_left ((1 : G₁), g₂) hx₁
        · exact inSubgroupAugPow_mul_left _ hx₂
    · induction hx with
      | zero =>
        rw [mul_zero]
        exact InBiPow.zero _
      | add _ _ iha ihb =>
        rw [mul_add]
        exact InBiPow.add iha ihb
      | neg _ iha =>
        rw [mul_neg]
        exact InBiPow.neg iha
      | atom a b hx₁ hx₂ =>
        rw [show (a + b) + 1 = a + (1 + b) by omega]
        refine InBiPow.atom a (1 + b) ?_ ?_
        · exact inSubgroupAugPow_mul_left _ hx₁
        · exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem ⟨g₂, rfl⟩) hx₂
  have hmem : ∀ L : List (G₁ × G₂), InBiPow p N₁ N₂ L.length (L.map (GroupAlg.aug (p := p))).prod := by
    intro L
    induction L with
    | nil =>
      simp only [List.length_nil, List.map_nil, List.prod_nil]
      exact InBiPow.atom 0 0
        (inSubgroupAugPow_zero_of_all N₁ 1) (inSubgroupAugPow_zero_of_all N₂ 1)
    | cons g rest ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      exact hstep g rest.length _ ih
  have hvanish : ∀ (s : ℕ) (x : GroupAlg p (G₁ × G₂)),
      InBiPow p N₁ N₂ s x → s = m₁ + m₂ - 1 → x = 0 := by
    intro s x hx hs
    induction hx with
    | zero => rfl
    | add _ _ iha ihb => simp [iha hs, ihb hs]
    | neg _ iha => simp [iha hs]
    | atom a b hx₁ hx₂ =>
      have hor : m₁ ≤ a ∨ m₂ ≤ b := by omega
      rcases hor with ha | hb
      · exact inSubgroupAugPow_zero_of_augNilpotent hN₁_nil
          (inSubgroupAugPow_anti_pow ha hx₁)
      · exact inSubgroupAugPow_zero_of_augNilpotent hN₂_nil
          (inSubgroupAugPow_anti_pow hb hx₂)
  intro L hL
  exact hvanish L.length _ (hmem L) hL

theorem smallDavenport_prod_of_augNilpotent {p : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂] [Fact p.Prime]
    (h₁ : AugNilpotent p G₁ (sConst G₁)) (h₂ : AugNilpotent p G₂ (sConst G₂)) :
    smallDavenport (G₁ × G₂) = smallDavenport G₁ + smallDavenport G₂ := by
  let : Fintype G₁ := ‹Fintype G₁›
  let : Fintype G₂ := ‹Fintype G₂›
  have hs₁ : 1 ≤ sConst G₁ := sConst_pos
  have hs₂ : 1 ≤ sConst G₂ := sConst_pos
  have hprod_nil : AugNilpotent p (G₁ × G₂) (sConst G₁ + sConst G₂ - 1) :=
    augNilpotent_prod hs₁ hs₂ h₁ h₂
  have hupper_s : sConst (G₁ × G₂) ≤ sConst G₁ + sConst G₂ - 1 :=
    sConst_le_of_augNilpotent (by omega) hprod_nil
  have hupper : smallDavenport (G₁ × G₂) ≤ smallDavenport G₁ + smallDavenport G₂ := by
    rw [sConst_eq_smallDavenport_add_one, sConst_eq_smallDavenport_add_one,
      sConst_eq_smallDavenport_add_one] at hupper_s
    omega
  let N : Subgroup (G₁ × G₂) := (MonoidHom.inl G₁ G₂).range
  have hN_norm : N.Normal := by
    constructor
    rintro n ⟨g₁, rfl⟩ g
    refine ⟨g.1 * g₁ * g.1⁻¹, Prod.ext (by simp) (by simp)⟩
  let e₁ : N ≃* G₁ :=
    { toFun := fun n => n.1.1
      invFun := fun g₁ => ⟨(g₁, 1), g₁, rfl⟩
      left_inv := by rintro ⟨p, g₁, rfl⟩; rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e₂ : ((G₁ × G₂) ⧸ N) ≃* G₂ :=
    { toFun := QuotientGroup.lift N (MonoidHom.snd G₁ G₂) (by
        rintro x ⟨g₁, rfl⟩; rfl)
      invFun := fun g₂ => QuotientGroup.mk (1, g₂)
      left_inv := by
        intro q
        refine QuotientGroup.induction_on q ?_
        rintro ⟨a, b⟩
        change QuotientGroup.mk (1, (QuotientGroup.lift N (MonoidHom.snd G₁ G₂) _)
          (QuotientGroup.mk (a, b))) = QuotientGroup.mk (a, b)
        rw [QuotientGroup.lift_mk]
        apply QuotientGroup.eq.mpr
        refine ⟨a, Prod.ext ?_ ?_⟩ <;> simp
      right_inv := fun g₂ => rfl
      map_mul' := by
        intro q₁ q₂
        refine Quotient.inductionOn₂ q₁ q₂ ?_
        intro x y
        rfl }
  have hlow := smallDavenport_ge_normal (G := G₁ × G₂) N
  have hd₁ : ∀ finN : Fintype N, @smallDavenport N _ finN = smallDavenport G₁ := fun finN =>
    @smallDavenport_congr N G₁ _ _ finN _ e₁
  have hd₂ : ∀ finQ : Fintype ((G₁ × G₂) ⧸ N),
      @smallDavenport ((G₁ × G₂) ⧸ N) _ finQ = smallDavenport G₂ := fun finQ =>
    @smallDavenport_congr ((G₁ × G₂) ⧸ N) G₂ _ _ finQ _ e₂
  rw [hd₁ _, hd₂ _] at hlow
  omega

theorem augNilpotent_prod_sConst {p : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂] [Fact p.Prime]
    (h₁ : AugNilpotent p G₁ (sConst G₁)) (h₂ : AugNilpotent p G₂ (sConst G₂)) :
    AugNilpotent p (G₁ × G₂) (sConst (G₁ × G₂)) := by
  have hd := smallDavenport_prod_of_augNilpotent h₁ h₂
  have hs : sConst (G₁ × G₂) = sConst G₁ + sConst G₂ - 1 := by
    rw [sConst_eq_smallDavenport_add_one, sConst_eq_smallDavenport_add_one,
      sConst_eq_smallDavenport_add_one] at *
    omega
  rw [hs]
  exact augNilpotent_prod sConst_pos sConst_pos h₁ h₂

/-! ### Cyclic `p`-groups and the Augmentation-Nilpotency Criterion -/

theorem aug_of_pow {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) : ∀ k : ℕ, ∃ q : GroupAlg p G, GroupAlg.aug (p := p) (g ^ k) = GroupAlg.aug g * q
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := aug_of_pow g k
    refine ⟨GroupAlg.of g * q + 1, ?_⟩
    have hcomm : GroupAlg.of (p := p) g * GroupAlg.aug g = GroupAlg.aug g * GroupAlg.of g := by
      rw [GroupAlg.of_mul_aug_conj]
      simp
    calc
      GroupAlg.aug (p := p) (g ^ (k + 1))
          = GroupAlg.aug (g * g ^ k) := by rw [pow_succ']
      _ = GroupAlg.of g * GroupAlg.aug (g ^ k) + GroupAlg.aug g := GroupAlg.aug_mul_eq_left g (g ^ k)
      _ = GroupAlg.of g * (GroupAlg.aug g * q) + GroupAlg.aug g := by rw [hq]
      _ = (GroupAlg.of g * GroupAlg.aug g) * q + GroupAlg.aug g := by rw [mul_assoc]
      _ = (GroupAlg.aug g * GroupAlg.of g) * q + GroupAlg.aug g := by rw [hcomm]
      _ = GroupAlg.aug g * (GroupAlg.of g * q + 1) := by
          simp only [mul_add, mul_one, mul_assoc]

/-- For cyclic `p`-groups `C_{p^e}`, `I(𝔽_p[C_{p^e}])^{p^e} = 0`. -/
theorem augNilpotent_zmod_pow {p : ℕ} [hp : Fact p.Prime] (e : ℕ) :
    AugNilpotent p (Multiplicative (ZMod (p ^ e))) (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  intro L hL
  let g₀ : Multiplicative (ZMod (p ^ e)) := Multiplicative.ofAdd (1 : ZMod (p ^ e))
  have hg₀_ord : g₀ ^ (p ^ e) = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  have hfactor : ∀ (M : List (Multiplicative (ZMod (p ^ e)))),
      ∃ q : GroupAlg p (Multiplicative (ZMod (p ^ e))),
        (M.map (GroupAlg.aug (p := p))).prod = GroupAlg.aug g₀ ^ M.length * q := by
    intro M
    induction M with
    | nil => exact ⟨1, by simp⟩
    | cons x rest ih =>
      obtain ⟨q, hq⟩ := ih
      have hx : x = g₀ ^ (Multiplicative.toAdd x).val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      obtain ⟨r, hr⟩ := aug_of_pow (p := p) g₀ (Multiplicative.toAdd x).val
      have hx' : GroupAlg.aug (p := p) x = GroupAlg.aug g₀ * r := by
        calc
          GroupAlg.aug (p := p) x = GroupAlg.aug (g₀ ^ (Multiplicative.toAdd x).val) := by rw [← hx]
          _ = GroupAlg.aug g₀ * r := hr
      have hcomm_rg : Commute r (GroupAlg.aug (p := p) g₀ ^ rest.length) := by
        have hz : g₀ ∈ Subgroup.center (Multiplicative (ZMod (p ^ e))) :=
          Subgroup.mem_center_iff.mpr fun z => mul_comm z g₀
        exact ((GroupAlg.commute_aug_center hz r).symm.pow_right rest.length)
      refine ⟨r * q, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.length_cons, hq, hx']
      calc
        (GroupAlg.aug g₀ * r) * (GroupAlg.aug g₀ ^ rest.length * q)
            = GroupAlg.aug g₀ * (r * GroupAlg.aug g₀ ^ rest.length) * q := by group
        _ = GroupAlg.aug g₀ * (GroupAlg.aug g₀ ^ rest.length * r) * q := by rw [hcomm_rg.eq]
        _ = GroupAlg.aug g₀ ^ (rest.length + 1) * (r * q) := by
          rw [pow_succ']
          group
  obtain ⟨q, hq⟩ := hfactor L
  rw [hq, hL, GroupAlg.aug_pow_prime_pow hp.out, hg₀_ord, GroupAlg.aug_one, zero_mul]

private theorem augNilpotent_zmod_congr {p n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m) (hm : AugNilpotent p (Multiplicative (ZMod m)) m) :
    AugNilpotent p (Multiplicative (ZMod n)) n := by
  subst h
  exact hm

/-- General `s'(G)` upper bound from augmentation-ideal nilpotency:
for any finite `p`-group `G` (`|G| = p ^ e`), if `I(𝔽_p[G])^m = 0` with `1 ≤ m ≤ |G|`, then
`s'(G) ≤ m + |G| - 1`. -/
theorem sPrimeConst_le_of_augNilpotent {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [hp : Fact p.Prime] {e m : ℕ} (hm : 1 ≤ m) (hle : m ≤ Fintype.card G)
    (hcard : Fintype.card G = p ^ e) (haug : AugNilpotent p G m) :
    sPrimeConst G ≤ m + Fintype.card G - 1 := by
  apply sPrimeConst_le_of_forall
  intro S hScard
  refine hasLenProductOneSubseq_of_coset_productOne_in_prod_zmod
    (by have := Fintype.card_pos (α := G); omega) ?_
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have hC_nil : AugNilpotent p (Multiplicative (ZMod (Fintype.card G))) (Fintype.card G) :=
    augNilpotent_zmod_congr hcard (augNilpotent_zmod_pow e)
  have hprod_nil : AugNilpotent p (G × Multiplicative (ZMod (Fintype.card G)))
      (m + Fintype.card G - 1) :=
    augNilpotent_prod hm Fintype.card_pos haug hC_nil
  let f : G → G × Multiplicative (ZMod (Fintype.card G)) :=
    fun g => (g, Multiplicative.ofAdd (1 : ZMod (Fintype.card G)))
  rcases Quotient.exists_rep (S.map f) with ⟨L, hL⟩
  change (L : Multiset _) = S.map f at hL
  have hLlen : L.length = m + Fintype.card G - 1 := by
    have hc := congrArg Multiset.card hL
    rw [Multiset.coe_card, Multiset.card_map, hScard] at hc
    exact hc
  obtain ⟨M, hMsub, hMne, hMprod⟩ := ordered_productOne_of_aug_prod_zero (hprod_nil L hLlen)
  refine ⟨(M : Multiset _), ?_, ?_, ⟨M, rfl, hMprod⟩⟩
  · rw [← hL]
    exact Multiset.coe_le.mpr hMsub.subperm
  · intro h0
    apply hMne
    have hc := congrArg Multiset.card h0
    simp only [Multiset.coe_card, Multiset.card_zero] at hc
    exact List.eq_nil_of_length_eq_zero hc

/-- For a finite `p`-group `G` (`|G| = p ^ e`), `AugNilpotent p G (sConst G)` implies
`s'(G) = s(G) + |G| - 1`. -/
theorem gao_of_augNilpotent_sConst {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [hp : Fact p.Prime] {e : ℕ} (hcard : Fintype.card G = p ^ e)
    (haug : AugNilpotent p G (sConst G)) :
    sPrimeConst G = sConst G + Fintype.card G - 1 :=
  le_antisymm (sPrimeConst_le_of_augNilpotent sConst_pos sConst_le_card hcard haug)
    (sPrimeConst_ge G)

theorem gao_prod_of_augNilpotent {p : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂] [hp : Fact p.Prime]
    {e₁ e₂ : ℕ} (hc₁ : Fintype.card G₁ = p ^ e₁) (hc₂ : Fintype.card G₂ = p ^ e₂)
    (h₁ : AugNilpotent p G₁ (sConst G₁)) (h₂ : AugNilpotent p G₂ (sConst G₂)) :
    sPrimeConst (G₁ × G₂) = sConst (G₁ × G₂) + Fintype.card (G₁ × G₂) - 1 := by
  have hcard : Fintype.card (G₁ × G₂) = p ^ (e₁ + e₂) := by
    rw [Fintype.card_prod, hc₁, hc₂, pow_add]
  exact gao_of_augNilpotent_sConst hcard (augNilpotent_prod_sConst h₁ h₂)

end SubgroupAugPow

/-! ## Section 4: Inductive Index-`p` Filtration Lifting Theorem -/

section IndexPFibrationLifting

private inductive InWeight (p : ℕ) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N : Subgroup G) (y : GroupAlg p G) : ℕ → GroupAlg p G → Prop
  | zero (w : ℕ) : InWeight p N y w 0
  | add {w : ℕ} {a b : GroupAlg p G} :
      InWeight p N y w a → InWeight p N y w b → InWeight p N y w (a + b)
  | neg {w : ℕ} {a : GroupAlg p G} :
      InWeight p N y w a → InWeight p N y w (-a)
  | gen (i j w : ℕ) (hw : w ≤ i + j) (z : GroupAlg p G) (hz : InSubgroupAugPow p N j z) :
      InWeight p N y w (y ^ i * z)

private theorem inWeight_mono {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {y : GroupAlg p G} {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {a : GroupAlg p G}
    (ha : InWeight p N y w₂ a) : InWeight p N y w₁ a := by
  induction ha generalizing w₁ with
  | zero => exact InWeight.zero _
  | add _ _ iha ihb => exact InWeight.add (iha hle) (ihb hle)
  | neg _ iha => exact InWeight.neg (iha hle)
  | gen i j _ hw z hz => exact InWeight.gen i j w₁ (le_trans hle hw) z hz

private theorem inWeight_mul_y_left {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {y : GroupAlg p G} {w : ℕ} {a : GroupAlg p G}
    (ha : InWeight p N y w a) : InWeight p N y (w + 1) (y * a) := by
  induction ha with
  | zero =>
    rw [mul_zero]
    exact InWeight.zero _
  | add _ _ iha ihb =>
    rw [mul_add]
    exact InWeight.add iha ihb
  | neg _ iha =>
    rw [mul_neg]
    exact InWeight.neg iha
  | gen i j w₀ hw z hz =>
    rw [← mul_assoc, ← pow_succ']
    exact InWeight.gen (i + 1) j (w₀ + 1) (by omega) z hz

private theorem inWeight_mul_J_right {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} [N.Normal] {y : GroupAlg p G} {w d : ℕ} {a b : GroupAlg p G}
    (ha : InWeight p N y w a) (hb : InSubgroupAugPow p N d b) :
    InWeight p N y (w + d) (a * b) := by
  induction ha with
  | zero =>
    rw [zero_mul]
    exact InWeight.zero _
  | add _ _ iha ihb =>
    rw [add_mul]
    exact InWeight.add iha ihb
  | neg _ iha =>
    rw [neg_mul]
    exact InWeight.neg iha
  | gen i j w₀ hw z hz =>
    rw [mul_assoc]
    exact InWeight.gen i (j + d) (w₀ + d) (by omega) (z * b) (inSubgroupAugPow_mul hz hb)

private theorem inWeight_sum {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {N : Subgroup G} {y : GroupAlg p G} {w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GroupAlg p G) (hf : ∀ i ∈ s, InWeight p N y w (f i)) :
    InWeight p N y w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact InWeight.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact InWeight.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Inductive Index-`p` Filtration Lifting Theorem**:
Given `N ⊴ G` of index `p` (`p` prime), an element `x ∉ N` such that every commutator
`[x, n]` (`n ∈ N`) satisfies `aug [x, n] ∈ J^2` and `aug (x^p) ∈ J^p`, if `I(𝔽_p[N])^{s(N)} = 0`
then `I(𝔽_p[G])^{s(N) + p - 1} = 0`, `d(G) = d(N) + p - 1`, and `I(𝔽_p[G])^{s(G)} = 0`. -/
theorem augNilpotent_index_p_step {p : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [hp : Fact p.Prime] (N : Subgroup G) [N.Normal] [Fintype N]
    (x : G) (hx_not : x ∉ N)
    (hcard_mul : Fintype.card G = p * Fintype.card N)
    (hN : AugNilpotent p N (sConst N))
    (hcomm : ∀ n : N, InSubgroupAugPow p N 2 (GroupAlg.aug (p := p) (x * (n : G) * x⁻¹ * (n : G)⁻¹)))
    (hpow : InSubgroupAugPow p N p (GroupAlg.aug (p := p) (x ^ p))) :
    smallDavenport G = smallDavenport N + p - 1 ∧
      AugNilpotent p G (sConst N + p - 1) ∧
      AugNilpotent p G (sConst G) := by
  classical
  -- Step 1: Coset decomposition `g = x ^ k * n` (`k < p`) via quotient order `p`
  let : Fintype (G ⧸ N) := Quotient.fintype (QuotientGroup.leftRel N)
  have hquot_card : Fintype.card (G ⧸ N) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_mul] at hmul
    have hNpos : 0 < Fintype.card N := Fintype.card_pos
    exact Nat.mul_right_cancel hNpos hmul.symm
  let xbar : G ⧸ N := QuotientGroup.mk x
  have hxbar_ne : xbar ≠ 1 := by
    intro h1
    exact hx_not ((QuotientGroup.eq_one_iff x).mp h1)
  have hord_dvd : orderOf xbar ∣ p := by
    rw [← hquot_card]
    exact orderOf_dvd_card
  have hord : orderOf xbar = p := (Nat.dvd_prime hp.out).mp hord_dvd |>.resolve_left (by
    intro h1
    exact hxbar_ne (orderOf_eq_one_iff.mp h1))
  have hinj : Function.Injective (fun k : Fin p => xbar ^ k.1) := by
    have hinj_le : ∀ (a b : Fin p), a.1 ≤ b.1 → xbar ^ a.1 = xbar ^ b.1 → a = b := by
      intro a b hle hab
      have hpow_eq : xbar ^ (b.1 - a.1) = 1 := by
        have hba : xbar ^ b.1 = xbar ^ (b.1 - a.1) * xbar ^ a.1 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hba] at hab
        exact mul_right_cancel (b := xbar ^ a.1) (by simpa using hab.symm)
      have hdvd : orderOf xbar ∣ (b.1 - a.1) := orderOf_dvd_iff_pow_eq_one.mpr hpow_eq
      rw [hord] at hdvd
      have hlt : b.1 - a.1 < p := by omega
      have hz : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    intro a b hab
    rcases le_total a.1 b.1 with hle | hle
    · exact hinj_le a b hle hab
    · exact (hinj_le b a hle hab.symm).symm
  have hsurj : Function.Surjective (fun k : Fin p => xbar ^ k.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hquot_card]⟩ |>.2
  have hcoset : ∀ g : G, ∃ k : ℕ, k < p ∧ ∃ n : N, g = x ^ k * (n : G) := by
    intro g
    obtain ⟨k, hk⟩ := hsurj (QuotientGroup.mk g)
    have hmk : QuotientGroup.mk (s := N) (x ^ k.1) = QuotientGroup.mk (s := N) g := by
      simpa [xbar, QuotientGroup.mk_pow] using hk
    have hmem : (x ^ k.1)⁻¹ * g ∈ N := QuotientGroup.eq.mp hmk
    refine ⟨k.1, k.2, ⟨(x ^ k.1)⁻¹ * g, hmem⟩, ?_⟩
    simp
  -- Step 2: Lower bound `d(N) + (p - 1) ≤ d(G)`
  have hlow_Q : p - 1 ≤ smallDavenport (G ⧸ N) := by
    have hfree : ¬ HasNonemptyProductOneSubseq (Multiset.replicate (p - 1) xbar) := by
      rintro ⟨U, hUle, hUne, ⟨L, hLcoe, hLprod⟩⟩
      have hLrep : L = List.replicate L.length xbar := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun y hy => ?_⟩
        have hyU : y ∈ U := hLcoe ▸ Multiset.mem_coe.mpr hy
        have hyT : y ∈ Multiset.replicate (p - 1) xbar := Multiset.mem_of_le hUle hyU
        exact (Multiset.mem_replicate.mp hyT).2
      have hLpos : 0 < L.length := by
        by_contra h0
        apply hUne
        have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [← hLcoe, hL0, Multiset.coe_nil]
      have hLlt : L.length < p := by
        have hc := Multiset.card_le_card hUle
        simp only [Multiset.card_replicate, ← hLcoe, Multiset.coe_card] at hc
        have hppos : 0 < p := hp.out.pos
        omega
      have hpow1 : xbar ^ L.length = 1 := by
        have h := hLprod
        rw [hLrep, List.prod_replicate] at h
        exact h
      have hdvd : p ∣ L.length := by
        have := orderOf_dvd_iff_pow_eq_one.mpr hpow1
        rwa [hord] at this
      have := Nat.le_of_dvd hLpos hdvd
      omega
    have hle := le_smallDavenport_of_exists hfree
    simpa [Multiset.card_replicate] using hle
  have hlow_G : smallDavenport N + (p - 1) ≤ smallDavenport G := by
    have hsup := smallDavenport_ge_normal (G := G) N
    change smallDavenport N + @smallDavenport (G ⧸ N) _ (Quotient.fintype (QuotientGroup.leftRel N)) ≤
      smallDavenport G at hsup
    omega
  -- Step 3: Extend commutator condition `aug [x, g] ∈ J^2` to all `g : G`
  have hcomm_all : ∀ g : G, InSubgroupAugPow p N 2 (GroupAlg.aug (p := p) (x * g * x⁻¹ * g⁻¹)) := by
    intro g
    obtain ⟨k, _, n, rfl⟩ := hcoset g
    have hcomm_xk : x * x ^ k = x ^ k * x := (Commute.pow_self x k).eq.symm
    have hconj_eq : x * (x ^ k * (n : G)) * x⁻¹ * (x ^ k * (n : G))⁻¹ =
        x ^ k * (x * (n : G) * x⁻¹ * (n : G)⁻¹) * (x ^ k)⁻¹ := by
      calc
        x * (x ^ k * (n : G)) * x⁻¹ * (x ^ k * (n : G))⁻¹
            = (x * x ^ k) * (n : G) * x⁻¹ * (n : G)⁻¹ * (x ^ k)⁻¹ := by
              rw [mul_inv_rev]
              group
        _ = (x ^ k * x) * (n : G) * x⁻¹ * (n : G)⁻¹ * (x ^ k)⁻¹ := by rw [hcomm_xk]
        _ = x ^ k * (x * (n : G) * x⁻¹ * (n : G)⁻¹) * (x ^ k)⁻¹ := by group
    rw [hconj_eq]
    have hc : GroupAlg.aug (p := p) (x ^ k * (x * (n : G) * x⁻¹ * (n : G)⁻¹) * (x ^ k)⁻¹) =
        GroupAlg.of (x ^ k) * GroupAlg.aug (x * (n : G) * x⁻¹ * (n : G)⁻¹) * GroupAlg.of ((x ^ k)⁻¹) := by
      symm
      rw [GroupAlg.of_mul_aug_conj, mul_assoc, GroupAlg.of_mul, mul_inv_cancel, GroupAlg.of_one, mul_one]
    rw [hc]
    exact inSubgroupAugPow_of_mul_right _ (inSubgroupAugPow_of_mul_left _ (hcomm n))
  -- Step 4: Commutation with `y := aug x`
  let y : GroupAlg p G := GroupAlg.aug (p := p) x
  have hof_comm_y : ∀ g : G, InSubgroupAugPow p N 2 (GroupAlg.of (p := p) g * y - y * GroupAlg.of g) := by
    intro g
    have hid : GroupAlg.of (p := p) g * y - y * GroupAlg.of g =
        -(GroupAlg.aug (p := p) (x * g * x⁻¹ * g⁻¹) * GroupAlg.of (g * x)) := by
      simp only [y, GroupAlg.aug, mul_sub, sub_mul, mul_one, one_mul, GroupAlg.of_mul]
      have hmul : (x * g * x⁻¹ * g⁻¹) * (g * x) = x * g := by group
      rw [hmul]
      abel
    rw [hid]
    exact InSubgroupAugPow.neg (inSubgroupAugPow_of_mul_right (g * x) (hcomm_all g))
  have hJ_comm_y : ∀ (k : ℕ) (a : GroupAlg p G),
      InSubgroupAugPow p N k a → InSubgroupAugPow p N (k + 1) (a * y - y * a) := by
    intro k a ha
    induction ha with
    | zero =>
      simp only [zero_mul, mul_zero, sub_self]
      exact InSubgroupAugPow.zero _
    | add _ _ iha ihb =>
      have hid : ∀ u v : GroupAlg p G,
          (u + v) * y - y * (u + v) = (u * y - y * u) + (v * y - y * v) := by
        intro u v
        simp only [add_mul, mul_add]
        abel
      rw [hid]
      exact InSubgroupAugPow.add iha ihb
    | neg _ iha =>
      have hid : ∀ u : GroupAlg p G, (-u) * y - y * (-u) = -(u * y - y * u) := by
        intro u
        simp only [neg_mul, mul_neg]
        abel
      rw [hid]
      exact InSubgroupAugPow.neg iha
    | smul c _ iha =>
      have hid : ∀ u : GroupAlg p G,
          GroupAlg.smul c u * y - y * GroupAlg.smul c u = GroupAlg.smul c (u * y - y * u) := by
        intro u
        rw [GroupAlg.smul_mul_left, GroupAlg.smul_mul_right]
        ext w
        simp [mul_sub]
      rw [hid]
      exact InSubgroupAugPow.smul c iha
    | gen g L hL =>
      have hprod_comm : ∀ (M : List N),
          InSubgroupAugPow p N (M.length + 1)
            ((M.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod * y -
              y * (M.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod) := by
        intro M
        induction M with
        | nil =>
          simp only [List.map_nil, List.prod_nil, one_mul, mul_one, sub_self]
          exact InSubgroupAugPow.zero _
        | cons n rest ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          let q := (rest.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod
          change InSubgroupAugPow p N (rest.length + 1 + 1)
            ((GroupAlg.aug (n : G) * q) * y - y * (GroupAlg.aug (n : G) * q))
          have hid : (GroupAlg.aug (p := p) (n : G) * q) * y - y * (GroupAlg.aug (n : G) * q) =
              GroupAlg.aug (n : G) * (q * y - y * q) +
                (GroupAlg.aug (n : G) * y - y * GroupAlg.aug (n : G)) * q := by
            simp only [mul_sub, sub_mul, mul_assoc]
            abel
          rw [hid]
          refine InSubgroupAugPow.add ?_ ?_
          · rw [show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega]
            exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem n.2) ih
          · have hny : GroupAlg.aug (p := p) (n : G) * y - y * GroupAlg.aug (n : G) =
                -(GroupAlg.of (n : G) * y - y * GroupAlg.of (n : G)) := by
              simp only [GroupAlg.aug, sub_mul, mul_sub, one_mul, mul_one]
              abel
            have hny_J2 : InSubgroupAugPow p N 2 (GroupAlg.aug (p := p) (n : G) * y - y * GroupAlg.aug (n : G)) := by
              rw [hny]
              exact InSubgroupAugPow.neg (hof_comm_y (n : G))
            have hq_J : InSubgroupAugPow p N rest.length q := by
              simpa [q] using InSubgroupAugPow.gen (p := p) (N := N) (1 : G) rest rfl
            rw [show rest.length + 1 + 1 = 2 + rest.length by omega]
            exact inSubgroupAugPow_mul hny_J2 hq_J
      let P := (L.map (fun n : N => GroupAlg.aug (p := p) (n : G))).prod
      have hid : (GroupAlg.of (p := p) g * P) * y - y * (GroupAlg.of g * P) =
          GroupAlg.of g * (P * y - y * P) + (GroupAlg.of g * y - y * GroupAlg.of g) * P := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
      rw [hid]
      refine InSubgroupAugPow.add ?_ ?_
      · refine inSubgroupAugPow_of_mul_left g ?_
        rw [← hL]
        exact hprod_comm L
      · have hP : InSubgroupAugPow p N L.length P := by
          simpa [P] using InSubgroupAugPow.gen (p := p) (N := N) (1 : G) L rfl
        have hgy_1 : InSubgroupAugPow p N 1 (GroupAlg.of (p := p) g * y - y * GroupAlg.of g) :=
          inSubgroupAugPow_anti_pow (by omega : 1 ≤ 2) (hof_comm_y g)
        rw [← hL, show L.length + 1 = 1 + L.length by omega]
        exact inSubgroupAugPow_mul hgy_1 hP
  -- Step 5: Weight filtration `InWeight`
  have hJ_mul_y_pow : ∀ (i j : ℕ) (z : GroupAlg p G),
      InSubgroupAugPow p N j z → InWeight p N y (i + j) (z * y ^ i) := by
    intro i
    induction i with
    | zero =>
      intro j z hz
      simpa using InWeight.gen 0 j j (by omega) z hz
    | succ i ih =>
      intro j z hz
      have hid : z * y ^ (i + 1) = y * (z * y ^ i) + (z * y - y * z) * y ^ i := by
        rw [pow_succ']
        simp only [sub_mul, mul_assoc]
        abel
      rw [hid]
      refine InWeight.add ?_ ?_
      · rw [show (i + 1) + j = (i + j) + 1 by omega]
        exact inWeight_mul_y_left (ih j z hz)
      · rw [show (i + 1) + j = i + (j + 1) by omega]
        exact ih (j + 1) (z * y - y * z) (hJ_comm_y j z hz)
  have hof_mul_inWeight : ∀ (g : G) (w : ℕ) (a : GroupAlg p G),
      InWeight p N y w a → InWeight p N y w (GroupAlg.of (p := p) g * a) := by
    intro g w a ha
    induction ha with
    | zero =>
      rw [mul_zero]
      exact InWeight.zero _
    | add _ _ iha ihb =>
      rw [mul_add]
      exact InWeight.add iha ihb
    | neg _ iha =>
      rw [mul_neg]
      exact InWeight.neg iha
    | gen i j w₀ hw z hz =>
      have hi : ∀ (i₀ j₀ : ℕ) (z₀ : GroupAlg p G),
          InSubgroupAugPow p N j₀ z₀ →
          InWeight p N y (i₀ + j₀) (GroupAlg.of (p := p) g * (y ^ i₀ * z₀)) := by
        intro i₀
        induction i₀ with
        | zero =>
          intro j₀ z₀ hz₀
          simpa using InWeight.gen 0 j₀ j₀ (by omega) (GroupAlg.of g * z₀)
            (inSubgroupAugPow_of_mul_left g hz₀)
        | succ i₀ ihi =>
          intro j₀ z₀ hz₀
          have hid : GroupAlg.of (p := p) g * (y ^ (i₀ + 1) * z₀) =
              y * (GroupAlg.of g * (y ^ i₀ * z₀)) +
                ((GroupAlg.of g * y - y * GroupAlg.of g) * y ^ i₀) * z₀ := by
            rw [pow_succ']
            simp only [sub_mul, mul_assoc]
            abel
          rw [hid]
          refine InWeight.add ?_ ?_
          · rw [show (i₀ + 1) + j₀ = (i₀ + j₀) + 1 by omega]
            exact inWeight_mul_y_left (ihi j₀ z₀ hz₀)
          · have h1 := hJ_mul_y_pow i₀ 2 (GroupAlg.of g * y - y * GroupAlg.of g) (hof_comm_y g)
            have h2 := inWeight_mul_J_right h1 hz₀
            exact inWeight_mono (by omega : (i₀ + 1) + j₀ ≤ (i₀ + 2) + j₀) h2
      exact inWeight_mono hw (hi i j z hz)
  have hmul_inWeight : ∀ (b : GroupAlg p G) (w : ℕ) (a : GroupAlg p G),
      InWeight p N y w a → InWeight p N y w (b * a) := by
    intro b w a ha
    rw [groupAlg_eq_sum_smul_of (p := p) b, Finset.sum_mul]
    refine inWeight_sum Finset.univ _ fun g _ => ?_
    rw [GroupAlg.smul_mul_left]
    have hsmul : ∀ (c : ZMod p) (w₀ : ℕ) (u : GroupAlg p G),
        InWeight p N y w₀ u → InWeight p N y w₀ (GroupAlg.smul c u) := by
      intro c w₀ u hu
      induction hu with
      | zero =>
        rw [GroupAlg.smul_zero]
        exact InWeight.zero _
      | add _ _ iha ihb =>
        rw [GroupAlg.smul_add]
        exact InWeight.add iha ihb
      | neg _ iha =>
        rw [GroupAlg.smul_neg]
        exact InWeight.neg iha
      | gen i j w₁ hw z hz =>
        rw [← GroupAlg.smul_mul_right]
        exact InWeight.gen i j w₁ hw (GroupAlg.smul c z) (InSubgroupAugPow.smul c hz)
    exact hsmul (b.coeff g) w _ (hof_mul_inWeight g w a ha)
  have haug_step : ∀ (g : G) (w : ℕ) (a : GroupAlg p G),
      InWeight p N y w a → InWeight p N y (w + 1) (GroupAlg.aug (p := p) g * a) := by
    intro g w a ha
    obtain ⟨k, _, n, rfl⟩ := hcoset g
    obtain ⟨q, hq⟩ := aug_of_pow (p := p) x k
    have hsplit : GroupAlg.aug (p := p) (x ^ k * (n : G)) =
        y * (q * GroupAlg.of (n : G)) + GroupAlg.aug (n : G) := by
      rw [GroupAlg.aug_mul_eq, hq, mul_assoc]
    rw [hsplit, add_mul]
    refine InWeight.add ?_ ?_
    · rw [mul_assoc]
      exact inWeight_mul_y_left (hmul_inWeight _ w a ha)
    · induction ha with
      | zero =>
        rw [mul_zero]
        exact InWeight.zero _
      | add _ _ iha ihb =>
        rw [mul_add]
        exact InWeight.add iha ihb
      | neg _ iha =>
        rw [mul_neg]
        exact InWeight.neg iha
      | gen i j w₀ hw z hz =>
        have h1 := hJ_mul_y_pow i 1 (GroupAlg.aug (p := p) (n : G)) (inSubgroupAugPow_aug_mem n.2)
        have h2 := inWeight_mul_J_right h1 hz
        rw [← mul_assoc]
        exact inWeight_mono (by omega : w₀ + 1 ≤ (i + 1) + j) h2
  have hmem : ∀ L : List G, InWeight p N y L.length (L.map (GroupAlg.aug (p := p))).prod := by
    intro L
    induction L with
    | nil =>
      simp only [List.length_nil, List.map_nil, List.prod_nil]
      simpa using InWeight.gen (p := p) (N := N) (y := y) 0 0 0 le_rfl (1 : GroupAlg p G)
        (inSubgroupAugPow_zero_of_all N 1)
    | cons g rest ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      exact haug_step g rest.length _ ih
  -- Step 6: Vanishing of `InWeight (sConst N + p - 1)` using `y^p = aug (x^p) ∈ J^p`
  have hyp_J : InSubgroupAugPow p N p (y ^ p) := by
    have h1 : y ^ p = GroupAlg.aug (p := p) (x ^ p) := by
      simpa [y] using GroupAlg.aug_pow_prime_pow (p := p) (G := G) hp.out x 1
    rwa [h1]
  have hgen_vanish : ∀ (i j : ℕ) (z : GroupAlg p G),
      sConst N + p - 1 ≤ i + j → InSubgroupAugPow p N j z → y ^ i * z = 0 := by
    intro i
    have hppos : 0 < p := hp.out.pos
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j z hsum hz
      by_cases hi : i < p
      · have hj : sConst N ≤ j := by omega
        exact inSubgroupAugPow_zero_of_augNilpotent hN
          (inSubgroupAugPow_mul_left (y ^ i) (inSubgroupAugPow_anti_pow hj hz))
      · have hge_p : p ≤ i := Nat.le_of_not_lt hi
        have hlt : i - p < i := by omega
        have heq : y ^ i * z = y ^ (i - p) * (y ^ p * z) := by
          conv_lhs => rw [show i = (i - p) + p by omega, pow_add, mul_assoc]
        rw [heq]
        exact ih (i - p) hlt (p + j) (y ^ p * z) (by omega) (inSubgroupAugPow_mul hyp_J hz)
  have hvanish : ∀ (w : ℕ) (a : GroupAlg p G), InWeight p N y w a → w = sConst N + p - 1 → a = 0 := by
    intro w a ha hw
    induction ha with
    | zero => rfl
    | add _ _ iha ihb => simp [iha hw, ihb hw]
    | neg _ iha => simp [iha hw]
    | gen i j w₀ hle z hz => exact hgen_vanish i j z (hw ▸ hle) hz
  have hnil : AugNilpotent p G (sConst N + p - 1) := by
    intro L hL
    exact hvanish L.length _ (hmem L) hL
  have hs_le : sConst G ≤ sConst N + p - 1 := by
    have h1 : 1 ≤ sConst N + p - 1 := by
      have := sConst_pos (G := N)
      have := hp.out.one_lt
      omega
    exact sConst_le_of_augNilpotent h1 hnil
  have hd_eq : smallDavenport G = smallDavenport N + p - 1 := by
    rw [sConst_eq_smallDavenport_add_one, sConst_eq_smallDavenport_add_one] at hs_le
    have hppos : 1 ≤ p := hp.out.one_lt.le
    omega
  have hs_eq : sConst G = sConst N + p - 1 := by
    rw [sConst_eq_smallDavenport_add_one, sConst_eq_smallDavenport_add_one, hd_eq]
    have hppos : 1 ≤ p := hp.out.one_lt.le
    omega
  refine ⟨hd_eq, hnil, ?_⟩
  rwa [hs_eq]

end IndexPFibrationLifting

/-! ## Section 5: Iterated Elementary-Abelian-2 Quotient Lifting Theorem -/

section IteratedTwoQuotient

private theorem card_sub_of_fintype {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [Fintype H] : Nat.card H = Fintype.card H :=
  Nat.card_eq_fintype_card

/-- Induction on `r` splitting `|G ⧸ H| = 2^r`: picking any non-identity element in the center
of `G ⧸ H` lifts an index-`2` extension `N ⊴ M` whose squares and commutators stay in
`I(𝔽_2[H])^2`, allowing `augNilpotent_index_p_step` to step `d` and `AugNilpotent` by `+1`. -/
private theorem augNilpotent_of_iterated_two_quotient :
    ∀ (r : ℕ) {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [H.Normal]
      [Fintype H],
      AugNilpotent 2 H (sConst H) →
      Fintype.card G = Fintype.card H * 2 ^ r →
      (∀ g : G, ∃ c : H, (c : G) = g ^ 2 ∧
        InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c)) →
      (∀ g₁ g₂ : G, ∃ c : H, (c : G) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
        InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c)) →
      smallDavenport G = smallDavenport H + r ∧ AugNilpotent 2 G (sConst G)
  | 0, G, _, _, _, H, _, _, hH, hcard, _, _ => by
    have hHcard : Fintype.card H = Fintype.card G := by simpa using hcard.symm
    have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hHcard])
    let e : H ≃* G :=
      { toFun := Subtype.val
        invFun := fun g => ⟨g, htop ▸ Subgroup.mem_top g⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have hd := smallDavenport_congr e
    have hs := sConst_congr e
    refine ⟨by omega, ?_⟩
    rw [← hs]
    exact augNilpotent_of_mulEquiv e hH
  | r + 1, G, _, _, _, H, hHnorm, hfinH, hH, hcard, hsq_H, hcomm_H => by
    classical
    have hsq_mem : ∀ g : G, g ^ 2 ∈ H := fun g => by
      obtain ⟨c, hc, _⟩ := hsq_H g
      rw [← hc]
      exact c.2
    have hcomm_mem : ∀ g₁ g₂ : G, g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ H := fun g₁ g₂ => by
      obtain ⟨c, hc, _⟩ := hcomm_H g₁ g₂
      rw [← hc]
      exact c.2
    have hHlt : Fintype.card H < Fintype.card G := by
      rw [hcard]
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      have hpow : 1 < 2 ^ (r + 1) := Nat.one_lt_pow (Nat.succ_ne_zero r) (by norm_num)
      nlinarith
    have hx_ex : ∃ x : G, x ∉ H := by
      by_contra hno
      push Not at hno
      have htop : H = ⊤ := eq_top_iff.mpr fun g _ => hno g
      have heq : Fintype.card H = Fintype.card G := by
        rw [← Nat.card_eq_fintype_card (α := H), ← Nat.card_eq_fintype_card (α := G), htop]
        exact Subgroup.card_top
      omega
    obtain ⟨x, hx_not⟩ := hx_ex
    have hcos_closed_mul : ∀ {a b : G}, (a ∈ H ∨ x⁻¹ * a ∈ H) → (b ∈ H ∨ x⁻¹ * b ∈ H) →
        (a * b ∈ H ∨ x⁻¹ * (a * b) ∈ H) := by
      intro a b ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (H.mul_mem ha hb)
      · right
        have heq : x⁻¹ * (a * b) = (x⁻¹ * a * (x⁻¹)⁻¹ * a⁻¹) * a * (x⁻¹ * b) := by group
        rw [heq]
        exact H.mul_mem (H.mul_mem (hcomm_mem x⁻¹ a) ha) hb
      · right
        have heq : x⁻¹ * (a * b) = (x⁻¹ * a) * b := by group
        rw [heq]
        exact H.mul_mem ha hb
      · left
        have heq2 : a * b = (x * (x⁻¹ * a) * x⁻¹) * x ^ 2 * (x⁻¹ * b) := by
          rw [sq]
          group
        rw [heq2]
        exact H.mul_mem (H.mul_mem (hHnorm.conj_mem _ ha x) (hsq_mem x)) hb
    let H₁ : Subgroup G :=
      { carrier := {g : G | g ∈ H ∨ x⁻¹ * g ∈ H}
        mul_mem' := hcos_closed_mul
        one_mem' := Or.inl H.one_mem
        inv_mem' := by
          intro a ha
          rcases ha with ha | ha
          · exact Or.inl (H.inv_mem ha)
          · right
            have heq : x⁻¹ * a⁻¹ = (x⁻¹ * a⁻¹ * (x⁻¹)⁻¹ * (a⁻¹)⁻¹) * (x⁻¹ * a)⁻¹ * (x ^ 2)⁻¹ := by
              rw [sq, mul_inv_rev]
              group
            rw [heq]
            exact H.mul_mem (H.mul_mem (hcomm_mem x⁻¹ a⁻¹) (H.inv_mem ha))
              (H.inv_mem (hsq_mem x)) }
    have hH₁_norm : H₁.Normal := by
      constructor
      intro n hn g
      have hcomm_n : g * n * g⁻¹ * n⁻¹ ∈ H := hcomm_mem g n
      have hmem1 : g * n * g⁻¹ * n⁻¹ ∈ H₁ := Or.inl hcomm_n
      have heq : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
      rw [heq]
      exact H₁.mul_mem hmem1 hn
    let : Fintype H₁ := inferInstance
    have hH_le_H₁ : H ≤ H₁ := fun g hg => Or.inl hg
    let Hsub : Subgroup H₁ := H.subgroupOf H₁
    have hHsub_norm : Hsub.Normal := ⟨fun n hn g => hHnorm.conj_mem n.1 hn g.1⟩
    let : Fintype Hsub := inferInstance
    let eH : Hsub ≃* H :=
      { toFun := fun n => ⟨n.1.1, n.2⟩
        invFun := fun n => ⟨⟨n.1, hH_le_H₁ n.2⟩, n.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl }
    have hHsub_nil : AugNilpotent 2 Hsub (sConst Hsub) := by
      have hs := sConst_congr eH.symm
      rw [← hs]
      exact augNilpotent_of_mulEquiv eH.symm hH
    have hHsub_card : Fintype.card Hsub = Fintype.card H := Fintype.card_congr eH.toEquiv
    let equivSumH : H₁ ≃ H ⊕ H :=
      { toFun := fun g =>
          if hg : g.1 ∈ H then Sum.inl ⟨g.1, hg⟩
          else Sum.inr ⟨x⁻¹ * g.1, g.2.resolve_left hg⟩
        invFun
          | Sum.inl n => ⟨n.1, Or.inl n.2⟩
          | Sum.inr n => ⟨x * n.1, Or.inr (by simp [n.2])⟩
        left_inv := by
          rintro ⟨g, hg⟩
          dsimp
          split_ifs with h
          · rfl
          · simp
        right_inv := by
          rintro (n | n)
          · simp [n.2]
          · have hxmn : x * n.1 ∉ H := by
              intro hmem
              apply hx_not
              have : x = (x * n.1) * n.1⁻¹ := by group
              rw [this]
              exact H.mul_mem hmem (H.inv_mem n.2)
            simp [hxmn] }
    have hH₁_card_H : Fintype.card H₁ = 2 * Fintype.card H := by
      rw [Fintype.card_congr equivSumH, Fintype.card_sum, two_mul]
    have hH₁_card : Fintype.card H₁ = 2 * Fintype.card Hsub := by
      rw [hHsub_card, hH₁_card_H]
    let x₁ : H₁ := ⟨x, Or.inr (by simp [H.one_mem])⟩
    have hx₁_not : x₁ ∉ Hsub := hx_not
    let incl : H →* H₁ := Subgroup.inclusion hH_le_H₁
    have hcomm_sub : ∀ n : Hsub, InSubgroupAugPow 2 Hsub 2
        (GroupAlg.aug (p := 2) (x₁ * (n : H₁) * x₁⁻¹ * (n : H₁)⁻¹)) := by
      intro n
      obtain ⟨c, hc_eq, hc_J⟩ := hcomm_H x (n.1 : G)
      have hmap := inSubgroupAugPow_mapAlg incl hc_J
      have hle_sub : (⊤ : Subgroup H).map incl ≤ Hsub := by
        rintro y ⟨w, _, rfl⟩
        exact w.2
      have hsub := inSubgroupAugPow_mono_subgroup hle_sub hmap
      have heq_el : incl c = x₁ * (n : H₁) * x₁⁻¹ * (n : H₁)⁻¹ := by
        apply Subtype.ext
        exact hc_eq
      simpa [heq_el] using hsub
    have hpow_sub : InSubgroupAugPow 2 Hsub 2 (GroupAlg.aug (p := 2) (x₁ ^ 2)) := by
      obtain ⟨c, hc_eq, hc_J⟩ := hsq_H x
      have hmap := inSubgroupAugPow_mapAlg incl hc_J
      have hle_sub : (⊤ : Subgroup H).map incl ≤ Hsub := by
        rintro y ⟨w, _, rfl⟩
        exact w.2
      have hsub := inSubgroupAugPow_mono_subgroup hle_sub hmap
      have heq_el : incl c = x₁ ^ 2 := by
        apply Subtype.ext
        exact hc_eq
      simpa [heq_el] using hsub
    have hstep := augNilpotent_index_p_step (p := 2) Hsub x₁ hx₁_not hH₁_card hHsub_nil hcomm_sub hpow_sub
    rcases hstep with ⟨hd_H₁, _, hH₁_nil⟩
    have hd_Hsub : smallDavenport Hsub = smallDavenport H := smallDavenport_congr eH
    have hsq_H₁ : ∀ g : G, ∃ c : H₁, (c : G) = g ^ 2 ∧
        InSubgroupAugPow 2 (⊤ : Subgroup H₁) 2 (GroupAlg.aug (p := 2) c) := by
      intro g
      obtain ⟨c, hc_eq, hc_J⟩ := hsq_H g
      refine ⟨incl c, hc_eq, ?_⟩
      have hmap := inSubgroupAugPow_mapAlg incl hc_J
      have hm : (⊤ : Subgroup H).map incl ≤ (⊤ : Subgroup H₁) := fun _ _ => trivial
      simpa [incl] using inSubgroupAugPow_mono_subgroup hm hmap
    have hcomm_H₁ : ∀ g₁ g₂ : G, ∃ c : H₁, (c : G) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
        InSubgroupAugPow 2 (⊤ : Subgroup H₁) 2 (GroupAlg.aug (p := 2) c) := by
      intro g₁ g₂
      obtain ⟨c, hc_eq, hc_J⟩ := hcomm_H g₁ g₂
      refine ⟨incl c, hc_eq, ?_⟩
      have hmap := inSubgroupAugPow_mapAlg incl hc_J
      have hm : (⊤ : Subgroup H).map incl ≤ (⊤ : Subgroup H₁) := fun _ _ => trivial
      simpa [incl] using inSubgroupAugPow_mono_subgroup hm hmap
    have hcard_next : Fintype.card G = Fintype.card H₁ * 2 ^ r := by
      rw [hcard, hH₁_card_H, pow_succ']
      ring
    obtain ⟨hd_G, hG_nil⟩ := augNilpotent_of_iterated_two_quotient r H₁ hH₁_nil hcard_next hsq_H₁ hcomm_H₁
    refine ⟨?_, hG_nil⟩
    omega

/-- **Iterated Elementary-Abelian-2 Quotient Theorem**:
If `H ⊴ G` has index `2 ^ r`, `|H| = 2 ^ e`, `I(𝔽_2[H])^{s(H)} = 0`, and every square `g^2`
and commutator `[g₁, g₂]` lies in `H` with augmentation in `J(H)^2`, then
`d(G) = d(H) + r`, `I(𝔽_2[G])^{s(G)} = 0`, and `s'(G) = s(G) + |G| - 1`. -/
theorem gao_of_elemAbelian2_quotient_sq_comm {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [H.Normal] [Fintype H] {e r : ℕ}
    (hH_card : Fintype.card H = 2 ^ e) (hG_card : Fintype.card G = Fintype.card H * 2 ^ r)
    (hH : AugNilpotent 2 H (sConst H))
    (hsq_H : ∀ g : G, ∃ c : H, (c : G) = g ^ 2 ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c))
    (hcomm_H : ∀ g₁ g₂ : G, ∃ c : H, (c : G) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c)) :
    smallDavenport G = smallDavenport H + r ∧
      AugNilpotent 2 G (sConst G) ∧
      sPrimeConst G = sConst G + Fintype.card G - 1 := by
  obtain ⟨hd, hnil⟩ := augNilpotent_of_iterated_two_quotient r H hH hG_card hsq_H hcomm_H
  have hcard : Fintype.card G = 2 ^ (e + r) := by
    rw [hG_card, hH_card, pow_add]
  exact ⟨hd, hnil, gao_of_augNilpotent_sConst hcard hnil⟩

end IteratedTwoQuotient

/-! ## Section 6: Applications to Families of Finite `p`-Groups -/

section ConcreteInfiniteFamilies

/-! ### 6A: Cyclic and Arbitrary Finite Abelian `p`-Groups -/

theorem smallDavenport_zmod_pow {p : ℕ} [hp : Fact p.Prime] (e : ℕ) :
    smallDavenport (Multiplicative (ZMod (p ^ e))) = p ^ e - 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
  have hupper_s : sConst (Multiplicative (ZMod (p ^ e))) ≤ p ^ e :=
    sConst_le_of_augNilpotent hpe_pos (augNilpotent_zmod_pow e)
  have hupper : smallDavenport (Multiplicative (ZMod (p ^ e))) ≤ p ^ e - 1 := by
    rw [sConst_eq_smallDavenport_add_one] at hupper_s
    omega
  let g₀ : Multiplicative (ZMod (p ^ e)) := Multiplicative.ofAdd (1 : ZMod (p ^ e))
  have hfree : ¬ HasNonemptyProductOneSubseq (Multiset.replicate (p ^ e - 1) g₀) := by
    rintro ⟨U, hUle, hUne, ⟨L, hLcoe, hLprod⟩⟩
    have hLrep : L = List.replicate L.length g₀ := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun y hy => ?_⟩
      have hyU : y ∈ U := hLcoe ▸ Multiset.mem_coe.mpr hy
      have hyT : y ∈ Multiset.replicate (p ^ e - 1) g₀ := Multiset.mem_of_le hUle hyU
      exact (Multiset.mem_replicate.mp hyT).2
    have hLpos : 0 < L.length := by
      by_contra h0
      apply hUne
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [← hLcoe, hL0, Multiset.coe_nil]
    have hLlt : L.length < p ^ e := by
      have hc := Multiset.card_le_card hUle
      simp only [Multiset.card_replicate, ← hLcoe, Multiset.coe_card] at hc
      omega
    have hcast : (L.length : ZMod (p ^ e)) = 0 := by
      rw [hLrep, List.prod_replicate] at hLprod
      change Multiplicative.ofAdd ((L.length : ℕ) • (1 : ZMod (p ^ e))) = Multiplicative.ofAdd 0 at hLprod
      have h0 := Multiplicative.ofAdd.injective hLprod
      simpa [nsmul_eq_mul] using h0
    have hdvd : p ^ e ∣ L.length := (ZMod.natCast_eq_zero_iff L.length (p ^ e)).mp hcast
    have := Nat.le_of_dvd hLpos hdvd
    omega
  have hlower : p ^ e - 1 ≤ smallDavenport (Multiplicative (ZMod (p ^ e))) := by
    simpa [Multiset.card_replicate] using le_smallDavenport_of_exists hfree
  exact le_antisymm hupper hlower

theorem augNilpotent_zmod_pow_sConst {p : ℕ} [hp : Fact p.Prime] (e : ℕ) :
    AugNilpotent p (Multiplicative (ZMod (p ^ e))) (sConst (Multiplicative (ZMod (p ^ e)))) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
  have hs : sConst (Multiplicative (ZMod (p ^ e))) = p ^ e := by
    rw [sConst_eq_smallDavenport_add_one, smallDavenport_zmod_pow e]
    omega
  rw [hs]
  exact augNilpotent_zmod_pow e

private def piFinSuccMulEquiv {p r : ℕ} (e : Fin (r + 1) → ℕ) :
    Multiplicative (∀ i : Fin (r + 1), ZMod (p ^ e i)) ≃*
      Multiplicative (ZMod (p ^ e 0)) × Multiplicative (∀ i : Fin r, ZMod (p ^ e i.succ)) where
  toFun f := (Multiplicative.ofAdd (Multiplicative.toAdd f 0),
    Multiplicative.ofAdd fun i => Multiplicative.toAdd f i.succ)
  invFun q := Multiplicative.ofAdd (Fin.cons (Multiplicative.toAdd q.1) (Multiplicative.toAdd q.2))
  left_inv f := by
    apply Multiplicative.toAdd.injective
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv q := by
    ext <;> rfl
  map_mul' f g := by
    ext <;> rfl

theorem augNilpotent_fin_pi_zmod_pow_sConst {p : ℕ} [hp : Fact p.Prime] :
    ∀ (r : ℕ) (e : Fin r → ℕ),
      AugNilpotent p (Multiplicative (∀ i : Fin r, ZMod (p ^ e i)))
        (sConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))))
  | 0, e => by
    have hcard1 : Fintype.card (Multiplicative (∀ i : Fin 0, ZMod (p ^ e i))) = 1 := by
      rw [Fintype.card_congr Multiplicative.toAdd]
      simp
    have hs1 : sConst (Multiplicative (∀ i : Fin 0, ZMod (p ^ e i))) = 1 := by
      have hle := sConst_le_card (G := Multiplicative (∀ i : Fin 0, ZMod (p ^ e i)))
      have hpos := sConst_pos (G := Multiplicative (∀ i : Fin 0, ZMod (p ^ e i)))
      omega
    rw [hs1]
    intro L hL
    rcases List.length_eq_one_iff.mp hL with ⟨g, rfl⟩
    have hg1 : g = 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      exact Fin.elim0 i
    subst hg1
    simp
  | r + 1, e => by
    have : NeZero (p ^ e 0) := ⟨pow_ne_zero (e 0) hp.out.ne_zero⟩
    have : ∀ i : Fin r, NeZero (p ^ e i.succ) := fun i => ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have h0 := augNilpotent_zmod_pow_sConst (p := p) (e 0)
    have hrest := augNilpotent_fin_pi_zmod_pow_sConst (p := p) r (fun i => e i.succ)
    have hprod := augNilpotent_prod_sConst h0 hrest
    let eqv := (piFinSuccMulEquiv (p := p) e).symm
    have hs := sConst_congr eqv
    rw [← hs]
    exact augNilpotent_of_mulEquiv eqv hprod

theorem smallDavenport_fin_pi_zmod_pow {p : ℕ} [hp : Fact p.Prime] :
    ∀ (r : ℕ) (e : Fin r → ℕ),
      smallDavenport (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) = ∑ i : Fin r, (p ^ e i - 1)
  | 0, e => by
    have hcard1 : Fintype.card (Multiplicative (∀ i : Fin 0, ZMod (p ^ e i))) = 1 := by
      rw [Fintype.card_congr Multiplicative.toAdd]
      simp
    have hle := sConst_le_card (G := Multiplicative (∀ i : Fin 0, ZMod (p ^ e i)))
    have hpos := sConst_pos (G := Multiplicative (∀ i : Fin 0, ZMod (p ^ e i)))
    rw [sConst_eq_smallDavenport_add_one] at hle hpos
    simp
    omega
  | r + 1, e => by
    have : NeZero (p ^ e 0) := ⟨pow_ne_zero (e 0) hp.out.ne_zero⟩
    have : ∀ i : Fin r, NeZero (p ^ e i.succ) := fun i => ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have h0 := augNilpotent_zmod_pow_sConst (p := p) (e 0)
    have hrest := augNilpotent_fin_pi_zmod_pow_sConst (p := p) r (fun i => e i.succ)
    have hd_prod := smallDavenport_prod_of_augNilpotent h0 hrest
    rw [smallDavenport_zmod_pow (p := p) (e 0),
      smallDavenport_fin_pi_zmod_pow (p := p) r (fun i => e i.succ)] at hd_prod
    rw [smallDavenport_congr (piFinSuccMulEquiv e), hd_prod, Fin.sum_univ_succ]

theorem gao_theorem_fin_pi_zmod_pow {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (e : Fin r → ℕ) :
    sPrimeConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) =
      sConst (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) +
        Fintype.card (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) - 1 := by
  have : ∀ i : Fin r, NeZero (p ^ e i) := fun i => ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hcard : Fintype.card (Multiplicative (∀ i : Fin r, ZMod (p ^ e i))) = p ^ (∑ i : Fin r, e i) := by
    rw [Fintype.card_congr (Multiplicative.toAdd)]
    simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  exact gao_of_augNilpotent_sConst hcard (augNilpotent_fin_pi_zmod_pow_sConst r e)

/-! ### 6B: All Generalized Dihedral `2`-Groups `GenDihedral A` and Dihedral `2`-Groups -/

theorem augNilpotent_genDihedral_twoGroup {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hA : AugNilpotent 2 (Multiplicative A) (sConst (Multiplicative A))) :
    AugNilpotent 2 (GenDihedral A) (sConst (GenDihedral A)) := by
  classical
  let N := GenDihedral.rotSubgroup (A := A)
  let : Fintype N := inferInstance
  let eRot : Multiplicative A ≃* N := GenDihedral.rotSubgroupEquiv.symm
  have hN_nil : AugNilpotent 2 N (sConst N) := by
    rw [← sConst_congr eRot]
    exact augNilpotent_of_mulEquiv eRot hA
  have hN_card : Fintype.card N = Fintype.card A := by
    rw [Fintype.card_congr GenDihedral.rotSubgroupEquiv.toEquiv,
      Fintype.card_congr Multiplicative.toAdd]
  have hcard_mul : Fintype.card (GenDihedral A) = 2 * Fintype.card N := by
    rw [GenDihedral.card, hN_card]
  let x : GenDihedral A := GenDihedral.sr (0 : A)
  have hx_not : x ∉ N := by
    intro hx
    obtain ⟨a, ha⟩ := GenDihedral.mem_rotSubgroup_iff.mp hx
    simp [x] at ha
  have hcomm : ∀ n : N,
      InSubgroupAugPow 2 N 2 (GroupAlg.aug (p := 2) (x * (n : GenDihedral A) * x⁻¹ * (n : GenDihedral A)⁻¹)) := by
    intro n
    obtain ⟨a, ha⟩ := GenDihedral.mem_rotSubgroup_iff.mp n.2
    have hcomm_eq : x * (n : GenDihedral A) * x⁻¹ * (n : GenDihedral A)⁻¹ =
        (GenDihedral.r (-a)) ^ 2 := by
      rw [ha]
      simp [x, sq]
    have haug2 : GroupAlg.aug (p := 2) (GenDihedral.r (-a) ^ 2) =
        GroupAlg.aug (GenDihedral.r (-a)) * GroupAlg.aug (GenDihedral.r (-a)) := by
      simpa [sq] using (GroupAlg.aug_pow_prime_pow (p := 2) Nat.prime_two (GenDihedral.r (-a)) 1).symm
    rw [hcomm_eq, haug2]
    exact inSubgroupAugPow_mul
      (inSubgroupAugPow_aug_mem (GenDihedral.mem_rotSubgroup_iff.mpr ⟨-a, rfl⟩))
      (inSubgroupAugPow_aug_mem (GenDihedral.mem_rotSubgroup_iff.mpr ⟨-a, rfl⟩))
  have hpow : InSubgroupAugPow 2 N 2 (GroupAlg.aug (p := 2) (x ^ 2)) := by
    have hx2 : x ^ 2 = (1 : GenDihedral A) := by simp [x, sq]
    rw [hx2, GroupAlg.aug_one]
    exact InSubgroupAugPow.zero _
  exact (augNilpotent_index_p_step (p := 2) N x hx_not hcard_mul hN_nil hcomm hpow).2.2

theorem gao_theorem_genDihedral_twoGroup {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {e : ℕ} (hcard : Fintype.card A = 2 ^ e)
    (hA : AugNilpotent 2 (Multiplicative A) (sConst (Multiplicative A))) :
    sPrimeConst (GenDihedral A) = sConst (GenDihedral A) + Fintype.card (GenDihedral A) - 1 := by
  have hG_card : Fintype.card (GenDihedral A) = 2 ^ (e + 1) := by
    rw [GenDihedral.card, hcard, pow_succ']
  exact gao_of_augNilpotent_sConst hG_card (augNilpotent_genDihedral_twoGroup hA)

/-- `s'(G) = s(G) + |G| - 1` for `G = GenDihedral (∀ i : Fin r, ZMod (2 ^ e i))`. -/
theorem gao_theorem_genDihedral_fin_pi_twoPow (r : ℕ) (e : Fin r → ℕ) :
    sPrimeConst (GenDihedral (∀ i : Fin r, ZMod (2 ^ e i))) =
      sConst (GenDihedral (∀ i : Fin r, ZMod (2 ^ e i))) +
        Fintype.card (GenDihedral (∀ i : Fin r, ZMod (2 ^ e i))) - 1 := by
  have : ∀ i : Fin r, NeZero (2 ^ e i) := fun i => ⟨pow_ne_zero _ (by norm_num)⟩
  have hcard : Fintype.card (∀ i : Fin r, ZMod (2 ^ e i)) = 2 ^ (∑ i : Fin r, e i) := by
    simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  exact gao_theorem_genDihedral_twoGroup hcard (augNilpotent_fin_pi_zmod_pow_sConst r e)

def dihedralEquivGenDihedral (n : ℕ) : DihedralGroup n ≃* GenDihedral (ZMod n) where
  toFun
    | DihedralGroup.r i => GenDihedral.r i
    | DihedralGroup.sr i => GenDihedral.sr i
  invFun
    | GenDihedral.r i => DihedralGroup.r i
    | GenDihedral.sr i => DihedralGroup.sr i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_mul' x y := by cases x <;> cases y <;> simp

/-- `s'(DihedralGroup (2 ^ e)) = s(DihedralGroup (2 ^ e)) + |DihedralGroup (2 ^ e)| - 1`. -/
theorem gao_theorem_dihedral_twoPow (e : ℕ) :
    sPrimeConst (DihedralGroup (2 ^ e)) =
      sConst (DihedralGroup (2 ^ e)) + Fintype.card (DihedralGroup (2 ^ e)) - 1 := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  let eqv := dihedralEquivGenDihedral (2 ^ e)
  rw [sPrimeConst_congr eqv, sConst_congr eqv, Fintype.card_congr eqv.toEquiv]
  exact gao_theorem_genDihedral_twoGroup (ZMod.card (2 ^ e)) (augNilpotent_zmod_pow_sConst e)

/-! ### 6C: All Extraspecial `2`-Groups `2^{1+2(k+1)}_+` and `2^{1+2(k+1)}_-` -/

private def esDot {k : ℕ} (u v : Fin (k + 1) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin (k + 1), u i * v i

private theorem esDot_add_left {k : ℕ} (u₁ u₂ v : Fin (k + 1) → ZMod 2) :
    esDot (u₁ + u₂) v = esDot u₁ v + esDot u₂ v := by
  simp only [esDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem esDot_add_right {k : ℕ} (u v₁ v₂ : Fin (k + 1) → ZMod 2) :
    esDot u (v₁ + v₂) = esDot u v₁ + esDot u v₂ := by
  simp only [esDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem esDot_zero_left {k : ℕ} (v : Fin (k + 1) → ZMod 2) :
    esDot (0 : Fin (k + 1) → ZMod 2) v = 0 := by
  simp [esDot]

private theorem esDot_zero_right {k : ℕ} (u : Fin (k + 1) → ZMod 2) :
    esDot u (0 : Fin (k + 1) → ZMod 2) = 0 := by
  simp [esDot]

private theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

private theorem zmod2_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem zmod2_pi_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i
  exact zmod2_add_self (u i)

/-- The extraspecial `2`-group `2^{1 + 2(k+1)}_+` of order `2 ^ (2 * k + 3)` (central product
of `k + 1` copies of `D_8`). `k = 0` is `D_8`, `k = 1` is `2^{1+4}_+`, etc. -/
@[ext]
structure Extraspecial2Plus (k : ℕ) where
  u : Fin (k + 1) → ZMod 2
  v : Fin (k + 1) → ZMod 2
  z : ZMod 2
  deriving DecidableEq

namespace Extraspecial2Plus

instance (k : ℕ) : One (Extraspecial2Plus k) := ⟨⟨0, 0, 0⟩⟩

instance (k : ℕ) : Mul (Extraspecial2Plus k) :=
  ⟨fun x y => ⟨x.u + y.u, x.v + y.v, x.z + y.z + esDot x.u y.v⟩⟩

instance (k : ℕ) : Inv (Extraspecial2Plus k) :=
  ⟨fun x => ⟨x.u, x.v, x.z + esDot x.u x.v⟩⟩

@[simp] theorem one_u (k : ℕ) : (1 : Extraspecial2Plus k).u = 0 := rfl
@[simp] theorem one_v (k : ℕ) : (1 : Extraspecial2Plus k).v = 0 := rfl
@[simp] theorem one_z (k : ℕ) : (1 : Extraspecial2Plus k).z = 0 := rfl
@[simp] theorem mul_u {k : ℕ} (x y : Extraspecial2Plus k) : (x * y).u = x.u + y.u := rfl
@[simp] theorem mul_v {k : ℕ} (x y : Extraspecial2Plus k) : (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_z {k : ℕ} (x y : Extraspecial2Plus k) :
    (x * y).z = x.z + y.z + esDot x.u y.v := rfl
@[simp] theorem inv_u {k : ℕ} (x : Extraspecial2Plus k) : x⁻¹.u = x.u := rfl
@[simp] theorem inv_v {k : ℕ} (x : Extraspecial2Plus k) : x⁻¹.v = x.v := rfl
@[simp] theorem inv_z {k : ℕ} (x : Extraspecial2Plus k) : x⁻¹.z = x.z + esDot x.u x.v := rfl

instance (k : ℕ) : Group (Extraspecial2Plus k) where
  mul := (· * ·)
  mul_assoc x y w := by
    ext i
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_z, mul_u, mul_v, esDot_add_left, esDot_add_right]
      ring
  one := 1
  one_mul x := by ext i <;> simp [esDot_zero_left]
  mul_one x := by ext i <;> simp [esDot_zero_right]
  inv := Inv.inv
  inv_mul_cancel x := by
    ext i
    · exact zmod2_add_self (x.u i)
    · exact zmod2_add_self (x.v i)
    · simp only [mul_z, inv_z, inv_u, one_z]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]

def equivProd (k : ℕ) :
    Extraspecial2Plus k ≃ (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) × ZMod 2 where
  toFun x := (x.u, x.v, x.z)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (Extraspecial2Plus k) :=
  Fintype.ofEquiv _ (equivProd k).symm

theorem card (k : ℕ) : Fintype.card (Extraspecial2Plus k) = 2 ^ (2 * k + 3) := by
  rw [Fintype.card_congr (equivProd k), Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

end Extraspecial2Plus

/-- The extraspecial `2`-group `2^{1 + 2(k+1)}_-` of order `2 ^ (2 * k + 3)` (central product
of `Q_8` with `k` copies of `D_8`). `k = 0` is `Q_8`, `k = 1` is `2^{1+4}_-`, etc. -/
@[ext]
structure Extraspecial2Minus (k : ℕ) where
  u : Fin (k + 1) → ZMod 2
  v : Fin (k + 1) → ZMod 2
  z : ZMod 2
  deriving DecidableEq

namespace Extraspecial2Minus

instance (k : ℕ) : One (Extraspecial2Minus k) := ⟨⟨0, 0, 0⟩⟩

instance (k : ℕ) : Mul (Extraspecial2Minus k) :=
  ⟨fun x y => ⟨x.u + y.u, x.v + y.v,
    x.z + y.z + esDot x.u y.v + x.u 0 * y.u 0 + x.v 0 * y.v 0⟩⟩

instance (k : ℕ) : Inv (Extraspecial2Minus k) :=
  ⟨fun x => ⟨x.u, x.v, x.z + esDot x.u x.v + x.u 0 * x.u 0 + x.v 0 * x.v 0⟩⟩

@[simp] theorem one_u (k : ℕ) : (1 : Extraspecial2Minus k).u = 0 := rfl
@[simp] theorem one_v (k : ℕ) : (1 : Extraspecial2Minus k).v = 0 := rfl
@[simp] theorem one_z (k : ℕ) : (1 : Extraspecial2Minus k).z = 0 := rfl
@[simp] theorem mul_u {k : ℕ} (x y : Extraspecial2Minus k) : (x * y).u = x.u + y.u := rfl
@[simp] theorem mul_v {k : ℕ} (x y : Extraspecial2Minus k) : (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_z {k : ℕ} (x y : Extraspecial2Minus k) :
    (x * y).z = x.z + y.z + esDot x.u y.v + x.u 0 * y.u 0 + x.v 0 * y.v 0 := rfl
@[simp] theorem inv_u {k : ℕ} (x : Extraspecial2Minus k) : x⁻¹.u = x.u := rfl
@[simp] theorem inv_v {k : ℕ} (x : Extraspecial2Minus k) : x⁻¹.v = x.v := rfl
@[simp] theorem inv_z {k : ℕ} (x : Extraspecial2Minus k) :
    x⁻¹.z = x.z + esDot x.u x.v + x.u 0 * x.u 0 + x.v 0 * x.v 0 := rfl

instance (k : ℕ) : Group (Extraspecial2Minus k) where
  mul := (· * ·)
  mul_assoc x y w := by
    ext i
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_z, mul_u, mul_v, esDot_add_left, esDot_add_right, Pi.add_apply]
      ring
  one := 1
  one_mul x := by ext i <;> simp [esDot_zero_left]
  mul_one x := by ext i <;> simp [esDot_zero_right]
  inv := Inv.inv
  inv_mul_cancel x := by
    ext i
    · exact zmod2_add_self (x.u i)
    · exact zmod2_add_self (x.v i)
    · simp only [mul_z, inv_z, inv_u, inv_v, one_z]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]

def equivProd (k : ℕ) :
    Extraspecial2Minus k ≃ (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) × ZMod 2 where
  toFun x := (x.u, x.v, x.z)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (Extraspecial2Minus k) :=
  Fintype.ofEquiv _ (equivProd k).symm

theorem card (k : ℕ) : Fintype.card (Extraspecial2Minus k) = 2 ^ (2 * k + 3) := by
  rw [Fintype.card_congr (equivProd k), Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

end Extraspecial2Minus

private def toZMod4 (a b : ZMod 2) : ZMod 4 := (a.val + 2 * b.val : ℕ)
private def fromZMod4 (x : ZMod 4) : ZMod 2 × ZMod 2 := ((x.val % 2 : ℕ), (x.val / 2 : ℕ))

private theorem toZMod4_fromZMod4 :
    ∀ x : ZMod 4, toZMod4 (fromZMod4 x).1 (fromZMod4 x).2 = x := by decide

private theorem fromZMod4_toZMod4 :
    ∀ a b : ZMod 2, fromZMod4 (toZMod4 a b) = (a, b) := by decide

private theorem toZMod4_add_carry :
    ∀ a₁ b₁ a₂ b₂ : ZMod 2,
      toZMod4 (a₁ + a₂) (b₁ + b₂ + a₁ * a₂) = toZMod4 a₁ b₁ + toZMod4 a₂ b₂ := by decide

private theorem augNilpotent_zmod4_prod_fin_zmod2 (k : ℕ) :
    AugNilpotent 2 (Multiplicative (ZMod 4) × Multiplicative (Fin k → ZMod 2))
      (sConst (Multiplicative (ZMod 4) × Multiplicative (Fin k → ZMod 2))) := by
  have h1 := augNilpotent_zmod_pow_sConst (p := 2) 2
  have h2 := augNilpotent_fin_pi_zmod_pow_sConst (p := 2) k (fun _ => 1)
  change AugNilpotent 2 (Multiplicative (ZMod (2 ^ 2))) _ at h1
  simpa using augNilpotent_prod_sConst h1 h2

private theorem smallDavenport_zmod4_prod_fin_zmod2 (k : ℕ) :
    smallDavenport (Multiplicative (ZMod 4) × Multiplicative (Fin k → ZMod 2)) = 3 + k := by
  have h1 := augNilpotent_zmod_pow_sConst (p := 2) 2
  have h2 := augNilpotent_fin_pi_zmod_pow_sConst (p := 2) k (fun _ => 1)
  change AugNilpotent 2 (Multiplicative (ZMod (2 ^ 2))) _ at h1
  have hprod := smallDavenport_prod_of_augNilpotent h1 h2
  change smallDavenport (Multiplicative (ZMod (2 ^ 2)) × Multiplicative (Fin k → ZMod (2 ^ 1))) = 3 + k
  rw [hprod, smallDavenport_zmod_pow (p := 2) 2, smallDavenport_fin_pi_zmod_pow (p := 2) k (fun _ => 1)]
  simp

private def es2PlusH (k : ℕ) : Subgroup (Extraspecial2Plus k) where
  carrier := {x | x.v 0 = x.u 0 ∧ ∀ i : Fin k, x.v i.succ = 0}
  mul_mem' := by
    rintro x y ⟨hx0, hxs⟩ ⟨hy0, hys⟩
    refine ⟨?_, fun i => ?_⟩
    · simp [hx0, hy0]
    · simp [hxs i, hys i]
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := fun ⟨hx0, hxs⟩ => ⟨hx0, hxs⟩

private theorem es2Plus_elem_sq_cases {k : ℕ} (x : Extraspecial2Plus k) :
    x ^ 2 = 1 ∨ x ^ 2 = ⟨0, 0, 1⟩ := by
  have hx2 : x ^ 2 = ⟨0, 0, esDot x.u x.v⟩ := by
    ext i
    · rw [sq]; exact zmod2_add_self (x.u i)
    · rw [sq]; exact zmod2_add_self (x.v i)
    · simp only [sq, Extraspecial2Plus.mul_z]
      rw [zmod2_add_self, zero_add]
  rw [hx2]
  rcases zmod2_zero_or_one (esDot x.u x.v) with h | h
  · left; rw [h]; rfl
  · right; rw [h]

private theorem es2Plus_comm_cases {k : ℕ} (x y : Extraspecial2Plus k) :
    x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = ⟨0, 0, 1⟩ := by
  have hc : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, esDot x.u y.v + esDot y.u x.v⟩ := by
    ext i
    · simp only [Extraspecial2Plus.mul_u, Extraspecial2Plus.inv_u, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]
    · simp only [Extraspecial2Plus.mul_v, Extraspecial2Plus.inv_v, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]
    · simp only [Extraspecial2Plus.mul_z, Extraspecial2Plus.mul_u, Extraspecial2Plus.inv_z,
        Extraspecial2Plus.inv_u, Extraspecial2Plus.inv_v, esDot_add_left]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl]
  rw [hc]
  rcases zmod2_zero_or_one (esDot x.u y.v + esDot y.u x.v) with h | h
  · left; rw [h]; rfl
  · right; rw [h]

private theorem es2Plus_H_normal (k : ℕ) : (es2PlusH k).Normal := by
  constructor
  intro n hn g
  have hcm : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
  rw [hcm]
  refine (es2PlusH k).mul_mem ?_ hn
  rcases es2Plus_comm_cases g n with h1 | h1 <;> rw [h1]
  · exact (es2PlusH k).one_mem
  · exact ⟨rfl, fun _ => rfl⟩

private def es2PlusHEquiv (k : ℕ) :
    es2PlusH k ≃* (Multiplicative (ZMod 4) × Multiplicative (Fin k → ZMod 2)) where
  toFun x := (Multiplicative.ofAdd (toZMod4 (x.1.u 0) x.1.z),
    Multiplicative.ofAdd (fun i => x.1.u i.succ))
  invFun q :=
    let p4 := fromZMod4 (Multiplicative.toAdd q.1)
    let f := Multiplicative.toAdd q.2
    ⟨⟨Fin.cons p4.1 f, Fin.cons p4.1 0, p4.2⟩, ⟨rfl, fun _ => rfl⟩⟩
  left_inv := by
    rintro ⟨⟨u, v, z⟩, ⟨hv0, hvs⟩⟩
    apply Subtype.ext
    ext i
    · dsimp
      rw [fromZMod4_toZMod4]
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · dsimp
      rw [fromZMod4_toZMod4]
      induction i using Fin.cases with
      | zero => exact hv0.symm
      | succ j => exact (hvs j).symm
    · dsimp
      rw [fromZMod4_toZMod4]
  right_inv := by
    rintro ⟨q1, q2⟩
    ext
    · change toZMod4 (fromZMod4 (Multiplicative.toAdd q1)).1 (fromZMod4 (Multiplicative.toAdd q1)).2 =
        Multiplicative.toAdd q1
      exact toZMod4_fromZMod4 _
    · rfl
  map_mul' x y := by
    rcases x with ⟨⟨xu, xv, xz⟩, ⟨hxv0, hxvs⟩⟩
    rcases y with ⟨⟨yu, yv, yz⟩, ⟨hyv0, hyvs⟩⟩
    have hyv0' : yv 0 = yu 0 := hyv0
    have hyvs' : ∀ i : Fin k, yv i.succ = 0 := hyvs
    have hdot : esDot xu yv = xu 0 * yu 0 := by
      simp only [esDot, Fin.sum_univ_succ]
      rw [hyv0']
      simp [hyvs']
    ext
    · change toZMod4 (xu 0 + yu 0) (xz + yz + esDot xu yv) = toZMod4 (xu 0) xz + toZMod4 (yu 0) yz
      rw [hdot, toZMod4_add_carry]
    · rfl

/-- `d(Extraspecial2Plus k) = 2 * k + 4`. -/
theorem smallDavenport_extraspecial2Plus (k : ℕ) :
    smallDavenport (Extraspecial2Plus k) = 2 * k + 4 := by
  classical
  have := es2Plus_H_normal k
  let H := es2PlusH k
  let : Fintype H := inferInstance
  let eH := es2PlusHEquiv k
  have hH_card : Fintype.card H = 2 ^ (k + 2) := by
    rw [Fintype.card_congr eH.toEquiv, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
  have hG_card : Fintype.card (Extraspecial2Plus k) = Fintype.card H * 2 ^ (k + 1) := by
    rw [Extraspecial2Plus.card, hH_card, ← pow_add]
    congr 1
    omega
  have hH_nil : AugNilpotent 2 H (sConst H) := by
    rw [← sConst_congr eH.symm]
    exact augNilpotent_of_mulEquiv eH.symm (augNilpotent_zmod4_prod_fin_zmod2 k)
  let u₀ : H := ⟨⟨Fin.cons 1 0, Fin.cons 1 0, 0⟩, ⟨rfl, fun _ => rfl⟩⟩
  have hu₀_sq : (u₀ ^ 2 : H) = ⟨⟨0, 0, 1⟩, ⟨rfl, fun _ => rfl⟩⟩ := by
    apply Subtype.ext
    ext i
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp [u₀, sq, esDot, Fin.sum_univ_succ]
  let zc : H := ⟨⟨0, 0, 1⟩, ⟨rfl, fun _ => rfl⟩⟩
  have hzc_J2 : InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) zc) := by
    have haug2 : GroupAlg.aug (p := 2) (u₀ ^ 2) = GroupAlg.aug u₀ * GroupAlg.aug u₀ := by
      simpa [sq] using (GroupAlg.aug_pow_prime_pow (p := 2) Nat.prime_two u₀ 1).symm
    rw [show zc = u₀ ^ 2 from hu₀_sq.symm, haug2]
    exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem (by trivial)) (inSubgroupAugPow_aug_mem (by trivial))
  have hsq : ∀ g : Extraspecial2Plus k, ∃ c : H, (c : Extraspecial2Plus k) = g ^ 2 ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g
    rcases es2Plus_elem_sq_cases g with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hcomm : ∀ g₁ g₂ : Extraspecial2Plus k, ∃ c : H, (c : Extraspecial2Plus k) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g₁ g₂
    rcases es2Plus_comm_cases g₁ g₂ with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hres := gao_of_elemAbelian2_quotient_sq_comm H hH_card hG_card hH_nil hsq hcomm
  rw [hres.1, smallDavenport_congr eH, smallDavenport_zmod4_prod_fin_zmod2]
  omega

theorem augNilpotent_extraspecial2Plus (k : ℕ) :
    AugNilpotent 2 (Extraspecial2Plus k) (sConst (Extraspecial2Plus k)) := by
  classical
  have := es2Plus_H_normal k
  let H := es2PlusH k
  let : Fintype H := inferInstance
  let eH := es2PlusHEquiv k
  have hH_card : Fintype.card H = 2 ^ (k + 2) := by
    rw [Fintype.card_congr eH.toEquiv, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
  have hG_card : Fintype.card (Extraspecial2Plus k) = Fintype.card H * 2 ^ (k + 1) := by
    rw [Extraspecial2Plus.card, hH_card, ← pow_add]
    congr 1
    omega
  have hH_nil : AugNilpotent 2 H (sConst H) := by
    rw [← sConst_congr eH.symm]
    exact augNilpotent_of_mulEquiv eH.symm (augNilpotent_zmod4_prod_fin_zmod2 k)
  let u₀ : H := ⟨⟨Fin.cons 1 0, Fin.cons 1 0, 0⟩, ⟨rfl, fun _ => rfl⟩⟩
  have hu₀_sq : (u₀ ^ 2 : H) = ⟨⟨0, 0, 1⟩, ⟨rfl, fun _ => rfl⟩⟩ := by
    apply Subtype.ext
    ext i
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp [u₀, sq, esDot, Fin.sum_univ_succ]
  let zc : H := ⟨⟨0, 0, 1⟩, ⟨rfl, fun _ => rfl⟩⟩
  have hzc_J2 : InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) zc) := by
    have haug2 : GroupAlg.aug (p := 2) (u₀ ^ 2) = GroupAlg.aug u₀ * GroupAlg.aug u₀ := by
      simpa [sq] using (GroupAlg.aug_pow_prime_pow (p := 2) Nat.prime_two u₀ 1).symm
    rw [show zc = u₀ ^ 2 from hu₀_sq.symm, haug2]
    exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem (by trivial)) (inSubgroupAugPow_aug_mem (by trivial))
  have hsq : ∀ g : Extraspecial2Plus k, ∃ c : H, (c : Extraspecial2Plus k) = g ^ 2 ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g
    rcases es2Plus_elem_sq_cases g with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hcomm : ∀ g₁ g₂ : Extraspecial2Plus k, ∃ c : H, (c : Extraspecial2Plus k) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g₁ g₂
    rcases es2Plus_comm_cases g₁ g₂ with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  exact (gao_of_elemAbelian2_quotient_sq_comm H hH_card hG_card hH_nil hsq hcomm).2.1

/-- `s'(Extraspecial2Plus k) = s(Extraspecial2Plus k) + |Extraspecial2Plus k| - 1`. -/
theorem gao_theorem_extraspecial2Plus (k : ℕ) :
    sPrimeConst (Extraspecial2Plus k) =
      sConst (Extraspecial2Plus k) + Fintype.card (Extraspecial2Plus k) - 1 :=
  gao_of_augNilpotent_sConst (Extraspecial2Plus.card k) (augNilpotent_extraspecial2Plus k)

private def es2MinusH (k : ℕ) : Subgroup (Extraspecial2Minus k) where
  carrier := {x | x.v = 0}
  mul_mem' := by
    intro x y hx hy
    have hx0 : x.v = 0 := hx
    have hy0 : y.v = 0 := hy
    change x.v + y.v = 0
    simp [hx0, hy0]
  one_mem' := rfl
  inv_mem' := fun hx => hx

private theorem es2Minus_elem_sq_cases {k : ℕ} (x : Extraspecial2Minus k) :
    x ^ 2 = 1 ∨ x ^ 2 = ⟨0, 0, 1⟩ := by
  have hx2 : x ^ 2 = ⟨0, 0, esDot x.u x.v + x.u 0 * x.u 0 + x.v 0 * x.v 0⟩ := by
    ext i
    · rw [sq]; exact zmod2_add_self (x.u i)
    · rw [sq]; exact zmod2_add_self (x.v i)
    · simp only [sq, Extraspecial2Minus.mul_z]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]
  rw [hx2]
  rcases zmod2_zero_or_one (esDot x.u x.v + x.u 0 * x.u 0 + x.v 0 * x.v 0) with h | h
  · left; rw [h]; rfl
  · right; rw [h]

private theorem es2Minus_comm_cases {k : ℕ} (x y : Extraspecial2Minus k) :
    x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = ⟨0, 0, 1⟩ := by
  have hc : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, esDot x.u y.v + esDot y.u x.v⟩ := by
    ext i
    · simp only [Extraspecial2Minus.mul_u, Extraspecial2Minus.inv_u, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]
    · simp only [Extraspecial2Minus.mul_v, Extraspecial2Minus.inv_v, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]
    · simp only [Extraspecial2Minus.mul_z, Extraspecial2Minus.mul_u, Extraspecial2Minus.mul_v,
        Extraspecial2Minus.inv_z, Extraspecial2Minus.inv_u, Extraspecial2Minus.inv_v,
        esDot_add_left, Pi.add_apply]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl, show (4 : ZMod 2) = 0 from rfl]
  rw [hc]
  rcases zmod2_zero_or_one (esDot x.u y.v + esDot y.u x.v) with h | h
  · left; rw [h]; rfl
  · right; rw [h]

private theorem es2Minus_H_normal (k : ℕ) : (es2MinusH k).Normal := by
  constructor
  intro n hn g
  have hcm : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
  rw [hcm]
  refine (es2MinusH k).mul_mem ?_ hn
  rcases es2Minus_comm_cases g n with h1 | h1 <;> rw [h1]
  · exact (es2MinusH k).one_mem
  · rfl

private def es2MinusHEquiv (k : ℕ) :
    es2MinusH k ≃* (Multiplicative (ZMod 4) × Multiplicative (Fin k → ZMod 2)) where
  toFun x := (Multiplicative.ofAdd (toZMod4 (x.1.u 0) x.1.z),
    Multiplicative.ofAdd (fun i => x.1.u i.succ))
  invFun q :=
    let p4 := fromZMod4 (Multiplicative.toAdd q.1)
    let f := Multiplicative.toAdd q.2
    ⟨⟨Fin.cons p4.1 f, 0, p4.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨u, v, z⟩, hv⟩
    have hv0 : v = 0 := hv
    apply Subtype.ext
    ext i
    · dsimp
      rw [fromZMod4_toZMod4]
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · dsimp
      simp [hv0]
    · dsimp
      rw [fromZMod4_toZMod4]
  right_inv := by
    rintro ⟨q1, q2⟩
    ext
    · change toZMod4 (fromZMod4 (Multiplicative.toAdd q1)).1 (fromZMod4 (Multiplicative.toAdd q1)).2 =
        Multiplicative.toAdd q1
      exact toZMod4_fromZMod4 _
    · rfl
  map_mul' x y := by
    rcases x with ⟨⟨xu, xv, xz⟩, hxv⟩
    rcases y with ⟨⟨yu, yv, yz⟩, hyv⟩
    have hx0 : xv = 0 := hxv
    have hy0 : yv = 0 := hyv
    ext
    · change toZMod4 (xu 0 + yu 0)
        (xz + yz + esDot xu yv + xu 0 * yu 0 + xv 0 * yv 0) =
        toZMod4 (xu 0) xz + toZMod4 (yu 0) yz
      rw [hx0, hy0, esDot_zero_right]
      simp [toZMod4_add_carry]
    · rfl

/-- `d(Extraspecial2Minus k) = 2 * k + 4`. -/
theorem smallDavenport_extraspecial2Minus (k : ℕ) :
    smallDavenport (Extraspecial2Minus k) = 2 * k + 4 := by
  classical
  have := es2Minus_H_normal k
  let H := es2MinusH k
  let : Fintype H := inferInstance
  let eH := es2MinusHEquiv k
  have hH_card : Fintype.card H = 2 ^ (k + 2) := by
    rw [Fintype.card_congr eH.toEquiv, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
  have hG_card : Fintype.card (Extraspecial2Minus k) = Fintype.card H * 2 ^ (k + 1) := by
    rw [Extraspecial2Minus.card, hH_card, ← pow_add]
    congr 1
    omega
  have hH_nil : AugNilpotent 2 H (sConst H) := by
    rw [← sConst_congr eH.symm]
    exact augNilpotent_of_mulEquiv eH.symm (augNilpotent_zmod4_prod_fin_zmod2 k)
  let u₀ : H := ⟨⟨Fin.cons 1 0, 0, 0⟩, rfl⟩
  have hu₀_sq : (u₀ ^ 2 : H) = ⟨⟨0, 0, 1⟩, rfl⟩ := by
    apply Subtype.ext
    ext i
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp [u₀, sq]
    · simp [u₀, sq, esDot]
  let zc : H := ⟨⟨0, 0, 1⟩, rfl⟩
  have hzc_J2 : InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) zc) := by
    have haug2 : GroupAlg.aug (p := 2) (u₀ ^ 2) = GroupAlg.aug u₀ * GroupAlg.aug u₀ := by
      simpa [sq] using (GroupAlg.aug_pow_prime_pow (p := 2) Nat.prime_two u₀ 1).symm
    rw [show zc = u₀ ^ 2 from hu₀_sq.symm, haug2]
    exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem (by trivial)) (inSubgroupAugPow_aug_mem (by trivial))
  have hsq : ∀ g : Extraspecial2Minus k, ∃ c : H, (c : Extraspecial2Minus k) = g ^ 2 ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g
    rcases es2Minus_elem_sq_cases g with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hcomm : ∀ g₁ g₂ : Extraspecial2Minus k, ∃ c : H, (c : Extraspecial2Minus k) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g₁ g₂
    rcases es2Minus_comm_cases g₁ g₂ with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hres := gao_of_elemAbelian2_quotient_sq_comm H hH_card hG_card hH_nil hsq hcomm
  rw [hres.1, smallDavenport_congr eH, smallDavenport_zmod4_prod_fin_zmod2]
  omega

theorem augNilpotent_extraspecial2Minus (k : ℕ) :
    AugNilpotent 2 (Extraspecial2Minus k) (sConst (Extraspecial2Minus k)) := by
  classical
  have := es2Minus_H_normal k
  let H := es2MinusH k
  let : Fintype H := inferInstance
  let eH := es2MinusHEquiv k
  have hH_card : Fintype.card H = 2 ^ (k + 2) := by
    rw [Fintype.card_congr eH.toEquiv, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
  have hG_card : Fintype.card (Extraspecial2Minus k) = Fintype.card H * 2 ^ (k + 1) := by
    rw [Extraspecial2Minus.card, hH_card, ← pow_add]
    congr 1
    omega
  have hH_nil : AugNilpotent 2 H (sConst H) := by
    rw [← sConst_congr eH.symm]
    exact augNilpotent_of_mulEquiv eH.symm (augNilpotent_zmod4_prod_fin_zmod2 k)
  let u₀ : H := ⟨⟨Fin.cons 1 0, 0, 0⟩, rfl⟩
  have hu₀_sq : (u₀ ^ 2 : H) = ⟨⟨0, 0, 1⟩, rfl⟩ := by
    apply Subtype.ext
    ext i
    · simp only [u₀, sq]
      exact zmod2_add_self _
    · simp [u₀, sq]
    · simp [u₀, sq, esDot]
  let zc : H := ⟨⟨0, 0, 1⟩, rfl⟩
  have hzc_J2 : InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) zc) := by
    have haug2 : GroupAlg.aug (p := 2) (u₀ ^ 2) = GroupAlg.aug u₀ * GroupAlg.aug u₀ := by
      simpa [sq] using (GroupAlg.aug_pow_prime_pow (p := 2) Nat.prime_two u₀ 1).symm
    rw [show zc = u₀ ^ 2 from hu₀_sq.symm, haug2]
    exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem (by trivial)) (inSubgroupAugPow_aug_mem (by trivial))
  have hsq : ∀ g : Extraspecial2Minus k, ∃ c : H, (c : Extraspecial2Minus k) = g ^ 2 ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g
    rcases es2Minus_elem_sq_cases g with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  have hcomm : ∀ g₁ g₂ : Extraspecial2Minus k, ∃ c : H, (c : Extraspecial2Minus k) = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∧
      InSubgroupAugPow 2 (⊤ : Subgroup H) 2 (GroupAlg.aug (p := 2) c) := by
    intro g₁ g₂
    rcases es2Minus_comm_cases g₁ g₂ with h | h
    · refine ⟨1, h.symm, ?_⟩
      rw [GroupAlg.aug_one]
      exact InSubgroupAugPow.zero _
    · exact ⟨zc, h.symm, hzc_J2⟩
  exact (gao_of_elemAbelian2_quotient_sq_comm H hH_card hG_card hH_nil hsq hcomm).2.1

/-- `s'(Extraspecial2Minus k) = s(Extraspecial2Minus k) + |Extraspecial2Minus k| - 1`. -/
theorem gao_theorem_extraspecial2Minus (k : ℕ) :
    sPrimeConst (Extraspecial2Minus k) =
      sConst (Extraspecial2Minus k) + Fintype.card (Extraspecial2Minus k) - 1 :=
  gao_of_augNilpotent_sConst (Extraspecial2Minus.card k) (augNilpotent_extraspecial2Minus k)

/-! ### 6D: All Modular `p`-Groups `M_{p^{m+3}} = C_{p^{m+2}} ⋊ C_p` (Every Prime `p`) -/

/-- The modular `p`-group `M_{p^{m+3}} = C_{p^{m+2}} ⋊ C_p` of order `p ^ (m + 3)` for any
prime `p` and `m : ℕ` (including `D_8` when `p = 2, m = 0` and odd-prime nonabelian groups). -/
@[ext]
structure ModularPGroup (p m : ℕ) where
  a : ZMod (p ^ (m + 2))
  b : ZMod p
  deriving DecidableEq

namespace ModularPGroup

section BasicModular

variable {p m : ℕ}

instance : One (ModularPGroup p m) := ⟨⟨0, 0⟩⟩

instance : Mul (ModularPGroup p m) :=
  ⟨fun x y => ⟨x.a + y.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * y.a, x.b + y.b⟩⟩

instance : Inv (ModularPGroup p m) :=
  ⟨fun x => ⟨-x.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * x.a, -x.b⟩⟩

@[simp] theorem one_a : (1 : ModularPGroup p m).a = 0 := rfl
@[simp] theorem one_b : (1 : ModularPGroup p m).b = 0 := rfl
@[simp] theorem mul_a (x y : ModularPGroup p m) :
    (x * y).a = x.a + y.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * y.a := rfl
@[simp] theorem mul_b (x y : ModularPGroup p m) : (x * y).b = x.b + y.b := rfl
@[simp] theorem inv_a (x : ModularPGroup p m) :
    x⁻¹.a = -x.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * x.a := rfl
@[simp] theorem inv_b (x : ModularPGroup p m) : x⁻¹.b = -x.b := rfl

def equivProd (p m : ℕ) : ModularPGroup p m ≃ ZMod (p ^ (m + 2)) × ZMod p where
  toFun x := (x.a, x.b)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end BasicModular

section GroupStr

variable {p m : ℕ}

private theorem step_sq_zero :
    ((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) = 0 := by
  have hdvd : p ^ (m + 2) ∣ p ^ (m + 1) * p ^ (m + 1) := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow p (by omega)
  norm_cast
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

private theorem step_p_mul_zero :
    (p : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) = 0 := by
  have hdvd : p ^ (m + 2) ∣ p * p ^ (m + 1) := by
    rw [← pow_succ']
  norm_cast
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

variable [hp : Fact p.Prime]

instance : Fintype (ModularPGroup p m) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact Fintype.ofEquiv _ (equivProd p m).symm

private theorem val_add_step_eq (b₁ b₂ : ZMod p) :
    ((b₁ + b₂).val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) =
      ((b₁.val + b₂.val : ℕ) : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hdiv : b₁.val + b₂.val = (b₁ + b₂).val + p * ((b₁.val + b₂.val) / p) := by
    have hmod : (b₁ + b₂).val = (b₁.val + b₂.val) % p := ZMod.val_add b₁ b₂
    rw [hmod]
    exact (Nat.mod_add_div (b₁.val + b₂.val) p).symm
  conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, add_mul, mul_right_comm (p : ZMod (p ^ (m + 2))),
    step_p_mul_zero, zero_mul, add_zero]

private theorem val_add_neg_step_eq (b : ZMod p) :
    ((b.val + (-b).val : ℕ) : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hzero : (b + -b).val = 0 := by simp
  have hmod : (b.val + (-b).val) % p = 0 := by
    rw [← ZMod.val_add, hzero]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  rw [hq, Nat.cast_mul, mul_right_comm (p : ZMod (p ^ (m + 2))), step_p_mul_zero, zero_mul]

instance : Group (ModularPGroup p m) where
  mul := (· * ·)
  mul_assoc x y w := by
    ext
    · simp only [mul_a, mul_b]
      have hss : ((x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
          ((y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) = 0 := by
        calc
          ((x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
              ((y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a)
              = (x.b.val : ZMod (p ^ (m + 2))) * (y.b.val : ZMod (p ^ (m + 2))) *
                  (((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) * w.a := by ring
          _ = 0 := by rw [step_sq_zero, mul_zero, zero_mul]
      have hstep : (((x.b + y.b).val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) * w.a =
          ((x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) +
            (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) * w.a := by
        rw [val_add_step_eq]
        push_cast
        ring
      calc
        x.a + y.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * y.a + w.a +
            ((x.b + y.b).val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a
            = x.a + y.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * y.a + w.a +
                ((x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) +
                  (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) * w.a := by rw [hstep]
        _ = x.a + (y.a + w.a + (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) +
              (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) *
                (y.a + w.a + (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) -
              ((x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
                ((y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) := by ring
        _ = x.a + (y.a + w.a + (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) +
              (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) *
                (y.a + w.a + (y.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * w.a) := by
              rw [hss, sub_zero]
    · simp [add_assoc]
  one := 1
  one_mul x := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    ext <;> simp
  mul_one x := by
    ext <;> simp
  inv := Inv.inv
  inv_mul_cancel x := by
    ext
    · simp only [mul_a, inv_a, inv_b, one_a]
      have h0 : (((-x.b).val : ZMod (p ^ (m + 2))) + x.b.val) * (p ^ (m + 1) : ℕ) = 0 := by
        have hv := val_add_neg_step_eq (m := m) x.b
        rw [Nat.cast_add] at hv
        rw [add_comm (x.b.val : ZMod (p ^ (m + 2)))] at hv
        exact hv
      calc
        (-x.a + (x.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * x.a) + x.a +
            ((-x.b).val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * x.a
            = ((((-x.b).val : ZMod (p ^ (m + 2))) + x.b.val) * (p ^ (m + 1) : ℕ)) * x.a := by ring
        _ = 0 := by rw [h0, zero_mul]
    · simp

theorem card (p m : ℕ) [hp : Fact p.Prime] :
    Fintype.card (ModularPGroup p m) = p ^ (m + 3) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Fintype.card_congr (equivProd p m), Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ]

end GroupStr

end ModularPGroup

/-- Computes `d(M_{p^{m+3}})` and `AugNilpotent p (M_{p^{m+3}}) (s(M_{p^{m+3}}))` by applying
`augNilpotent_index_p_step` over the cyclic normal subgroup `N ≅ ZMod (p^{m+2})` using
`[x, n] = a * p^{m+1}` lying inside `N^p`. -/
private theorem modularPGroup_setup {p m : ℕ} [hp : Fact p.Prime] :
    smallDavenport (ModularPGroup p m) = p ^ (m + 2) + p - 2 ∧
      AugNilpotent p (ModularPGroup p m) (sConst (ModularPGroup p m)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let fN : Multiplicative (ZMod (p ^ (m + 2))) →* ModularPGroup p m :=
    { toFun := fun a => ⟨Multiplicative.toAdd a, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by
        ext <;> simp only [ModularPGroup.mul_a, ModularPGroup.mul_b, ZMod.val_zero,
          Nat.cast_zero, zero_mul, add_zero]; rfl }
  let N : Subgroup (ModularPGroup p m) := fN.range
  let eN : Multiplicative (ZMod (p ^ (m + 2))) ≃* N :=
    { toFun := fun a => ⟨fN a, a, rfl⟩
      invFun := fun n => Multiplicative.ofAdd n.1.a
      left_inv := fun a => by simp [fN]
      right_inv := by rintro ⟨n, a, rfl⟩; rfl
      map_mul' := fun x y => by apply Subtype.ext; exact map_mul fN x y }
  have hN_norm : N.Normal := by
    constructor
    rintro n ⟨a, rfl⟩ g
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd a +
      (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * Multiplicative.toAdd a), ?_⟩
    ext
    · simp only [fN, MonoidHom.coe_mk, OneHom.coe_mk, ModularPGroup.mul_a, ModularPGroup.inv_a,
        ModularPGroup.mul_b, toAdd_ofAdd]
      have hss : ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
          ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * g.a) = 0 := by
        calc
          ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
              ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * g.a)
              = (g.b.val : ZMod (p ^ (m + 2))) * (g.b.val : ZMod (p ^ (m + 2))) *
                  (((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) * g.a := by ring
          _ = 0 := by rw [ModularPGroup.step_sq_zero, mul_zero, zero_mul]
      have hval_b0 : (g.b + 0).val = g.b.val := by simp
      symm
      rw [hval_b0]
      calc
        g.a + Multiplicative.toAdd a + (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) *
            Multiplicative.toAdd a +
            (-g.a + (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * g.a) +
            (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) *
              (-g.a + (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * g.a)
            = Multiplicative.toAdd a +
                (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * Multiplicative.toAdd a +
                ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ)) *
                  ((g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * g.a) := by ring
        _ = Multiplicative.toAdd a +
              (g.b.val : ZMod (p ^ (m + 2))) * (p ^ (m + 1) : ℕ) * Multiplicative.toAdd a := by
              rw [hss, add_zero]
    · simp [fN]
  let : Fintype N := inferInstance
  have hN_card : Fintype.card N = p ^ (m + 2) := by
    rw [← Fintype.card_congr eN.toEquiv, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hG_card : Fintype.card (ModularPGroup p m) = p * Fintype.card N := by
    rw [ModularPGroup.card, hN_card, pow_succ']
  have hN_nil : AugNilpotent p N (sConst N) := by
    rw [← sConst_congr eN]
    exact augNilpotent_of_mulEquiv eN (augNilpotent_zmod_pow_sConst (m + 2))
  let x : ModularPGroup p m := ⟨0, 1⟩
  have hx_not : x ∉ N := by
    rintro ⟨a, ha⟩
    have hb : (0 : ZMod p) = 1 := congrArg ModularPGroup.b ha
    exact zero_ne_one hb
  have hx_pow_fn : ∀ k : ℕ, x ^ k = ⟨0, (k : ZMod p)⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext
      · simp [x]
      · simp [x]
  have hpow : InSubgroupAugPow p N p (GroupAlg.aug (p := p) (x ^ p)) := by
    have hx_p : x ^ p = 1 := by
      rw [hx_pow_fn p, ZMod.natCast_self]
      rfl
    rw [hx_p, GroupAlg.aug_one]
    exact InSubgroupAugPow.zero _
  have hfn_pow : ∀ (n : N) (k : ℕ), (n ^ k : N).1 = ⟨k * (n : ModularPGroup p m).a, 0⟩ := by
    intro n k
    obtain ⟨a, ha⟩ := n.2
    have hnb : (n : ModularPGroup p m).b = 0 := by rw [← ha]; rfl
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ, Subgroup.coe_mul, ih]
      ext
      · simp [add_mul, add_comm]
      · simp [hnb]
  have hcomm : ∀ n : N,
      InSubgroupAugPow p N 2 (GroupAlg.aug (p := p) (x * (n : ModularPGroup p m) * x⁻¹ * (n : ModularPGroup p m)⁻¹)) := by
    intro n
    obtain ⟨a, ha⟩ := n.2
    have hnb : (n : ModularPGroup p m).b = 0 := by rw [← ha]; rfl
    have hna : (n : ModularPGroup p m) = ⟨(n : ModularPGroup p m).a, 0⟩ := by
      ext <;> simp [hnb]
    have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
    have hcomm_eq : x * (n : ModularPGroup p m) * x⁻¹ * (n : ModularPGroup p m)⁻¹ =
        ((n : ModularPGroup p m) ^ (p ^ (m + 1))) := by
      rw [← Subgroup.coe_pow, hfn_pow n (p ^ (m + 1))]
      conv_lhs => rw [hna]
      ext
      · simp only [x, ModularPGroup.mul_a, ModularPGroup.inv_a, ModularPGroup.mul_b,
          ModularPGroup.inv_b, zero_add, add_zero, h1val, Nat.cast_one, one_mul, mul_zero,
          ZMod.val_zero, add_neg_cancel]
        ring
      · simp [x]
    rw [hcomm_eq, ← GroupAlg.aug_pow_prime_pow hp.out (n : ModularPGroup p m) (m + 1)]
    have hle2 : 2 ≤ p ^ (m + 1) := by
      have hp2 : 2 ≤ p := hp.out.two_le
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [show p ^ (m + 1) = 2 + (p ^ (m + 1) - 2) by omega, pow_add, sq]
    refine inSubgroupAugPow_mul_right _ ?_
    exact inSubgroupAugPow_mul (inSubgroupAugPow_aug_mem n.2) (inSubgroupAugPow_aug_mem n.2)
  have hstep := augNilpotent_index_p_step (p := p) N x hx_not hG_card hN_nil hcomm hpow
  have hdN : smallDavenport N = p ^ (m + 2) - 1 := by
    rw [← smallDavenport_congr eN, smallDavenport_zmod_pow (p := p) (m + 2)]
  have hpe : 1 ≤ p ^ (m + 2) := Nat.one_le_pow (m + 2) p hp.out.pos
  have hp1 : 1 ≤ p := hp.out.pos
  refine ⟨?_, hstep.2.2⟩
  omega

/-- `d(ModularPGroup p m) = p ^ (m + 2) + p - 2`. -/
theorem smallDavenport_modularPGroup (p m : ℕ) [Fact p.Prime] :
    smallDavenport (ModularPGroup p m) = p ^ (m + 2) + p - 2 :=
  (modularPGroup_setup (p := p) (m := m)).1

theorem augNilpotent_modularPGroup (p m : ℕ) [Fact p.Prime] :
    AugNilpotent p (ModularPGroup p m) (sConst (ModularPGroup p m)) :=
  (modularPGroup_setup (p := p) (m := m)).2

/-- `s'(ModularPGroup p m) = s(ModularPGroup p m) + |ModularPGroup p m| - 1`. -/
theorem gao_theorem_modularPGroup (p m : ℕ) [Fact p.Prime] :
    sPrimeConst (ModularPGroup p m) =
      sConst (ModularPGroup p m) + Fintype.card (ModularPGroup p m) - 1 :=
  gao_of_augNilpotent_sConst (ModularPGroup.card p m) (augNilpotent_modularPGroup p m)

end ConcreteInfiniteFamilies

end GaoNonabelian
