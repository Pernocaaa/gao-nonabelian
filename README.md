# Nonabelian Zhuang–Gao Conjecture in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24574343.svg)](https://doi.org/10.5281/zenodo.24574343)

Lean 4 formalization (Mathlib `v4.36.0`) of results on the nonabelian Zhuang–Gao conjecture.

## 1. Conjecture and Notation

For a finite group $G$:

- $s(G)$ (`GaoNonabelian.sConst`): the least $m \in \mathbb{N}$ such that every multiset of length $m$ over $G$ contains a nonempty product-one submultiset.
- $d(G) := s(G) - 1$ (`GaoNonabelian.smallDavenport`): the **small Davenport constant** (maximum length of a product-one-free multiset over $G$).
- $`s'(G)`$ (`GaoNonabelian.sPrimeConst`): the least $m \in \mathbb{N}$ such that every multiset of length $m$ over $G$ contains a product-one submultiset of length $`\lvert G\rvert`$.

**Conjecture (Zhuang–Gao, 2005 / Open Problem Garden #337).** For every finite group $G$,

$$s'(G) = s(G) + \lvert G\rvert - 1 = d(G) + \lvert G\rvert.$$

Formalized as `GaoNonabelian.GaoNonabelianConjecture` in [`GaoNonabelian/Defs.lean`](GaoNonabelian/Defs.lean).

**Notation:** This repository uses the Open Problem Garden #337 convention ($`s(G) = d(G) + 1`$ and $`s'(G)`$). In Geroldinger–Gao–Grynkiewicz–Zhong, $`s'(G)`$ is written $E(G)$, $s(G)$ denotes the Erdős–Ginzburg–Ziv constant (subsequences of length $`\exp(G)`$), and $D(G)$ denotes the large Davenport constant ($D(G) = d(G) + 1$ for abelian $G$, while $D(D_n) = 2n > n + 1 = d(D_n) + 1$ for $n \ge 3$).

## 2. Verification and Build

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain)), `mathlib` `v4.36.0` ([`lakefile.toml`](lakefile.toml))
- **Library:** 20 Lean 4 files (`GaoNonabelian.lean` and 19 modules, 27,980 lines), 2,406 declarations (2,093 theorems, 263 definitions, 50 inductive/constructor/recursor declarations).
- **Axioms & Kernel Replay:** Verified via `leanchecker --fresh` and [`verify/audit_all_axioms.lean`](verify/audit_all_axioms.lean) — standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`/`Lean.ofReduceBool`, and no user `partial` or `unsafe` definitions.
- **Specification Check:** Verified with `SafeVerify --disallow-partial` against a Mathlib-only target ([`verify/target_standalone.lean`](verify/target_standalone.lean), 29 declarations) and a 19-module target ([`verify/target_full.lean`](verify/target_full.lean), 51 theorems).

Build and run the verification suite ([`verify/`](verify/), excluded from the default Lake target):

```bash
lake build
powershell -ExecutionPolicy Bypass -File verify/run_verify.ps1
```

## 3. Modules

| Module | Section | Scope |
| :--- | :--- | :--- |
| [`GaoNonabelian.lean`](GaoNonabelian.lean) | §1 | Imports all 19 library modules |
| [`GaoNonabelian/Defs.lean`](GaoNonabelian/Defs.lean) | §2 | Core predicates, $d(G)$, $s(G)$, $`s_k(G)`$ (`harborthConst`), $`s'(G)`$, `GaoNonabelianConjecture`, invariance lemmas |
| [`GaoNonabelian/MultisetUtils.lean`](GaoNonabelian/MultisetUtils.lean) | §2 | Multiset lifting, layer partitions, prefix-sum intervals, greedy short-block extraction |
| [`GaoNonabelian/Kemperman.lean`](GaoNonabelian/Kemperman.lean) | §2 | Nonabelian Kemperman inequality and iterated $B_1 \cdots B_h$ product-set bound |
| [`GaoNonabelian/DeVosLemma.lean`](GaoNonabelian/DeVosLemma.lean) | §2 | DeVos's lemma, central-majority criterion, abelian Gao theorem ($`s'(G) = s(G) + \lvert G\rvert - 1`$) |
| [`GaoNonabelian/WindowAndCosetReduction.lean`](GaoNonabelian/WindowAndCosetReduction.lean) | §2 | Window extraction, center-power multiplicity bound, $G \times C_n$ coset embedding, abelian subgroup support |
| [`GaoNonabelian/DistinctProdSet.lean`](GaoNonabelian/DistinctProdSet.lean) | §3 | Restricted $r$-distinct-element product sets $\Pi_r(A)$ and $D_3$-triple classification |
| [`GaoNonabelian/OddCommSubsetBound.lean`](GaoNonabelian/OddCommSubsetBound.lean) | §3 | Odd-order commutative subset lower bounds for $\Pi_r(A)$ |
| [`GaoNonabelian/FullCosetBound.lean`](GaoNonabelian/FullCosetBound.lean) | §3 | Abelianization automorphism obstruction and full-coset impossibility |
| [`GaoNonabelian/DistinctProdPredBound.lean`](GaoNonabelian/DistinctProdPredBound.lean) | §3 | $\lvert\Pi_{\lvert A\rvert-1}(A)\rvert \ge \lvert A\rvert$ outside $D_3$-triples, $\ge \lvert A\rvert - 1$ in general, and $\lvert\Pi_{m-1}(A)\rvert \ge m$ for $4 \le m \le \lvert A\rvert$ |
| [`GaoNonabelian/SmallMultiplicity.lean`](GaoNonabelian/SmallMultiplicity.lean) | §4 | $h(S) \le 2$ case, nonabelian Freiman $3/2$-theorem, coset rigidity, $h(S) \le 3$ slack bounds & $P_1 Q_1$ collapse |
| [`GaoNonabelian/GroupAlgebraGao.lean`](GaoNonabelian/GroupAlgebraGao.lean) | §5 | Group algebra $\mathbb{F}_p[G]$, ordered-sublist Olson bound, index-$`p`$ lifting, abelian/dihedral/extraspecial/modular $p$-groups |
| [`GaoNonabelian/JenningsFiltration.lean`](GaoNonabelian/JenningsFiltration.lean) | §5 | Arbitrary-depth $p$-Jennings filtrations and exact nilpotency index $t(H_{p^3}) = 4p - 3$ |
| [`GaoNonabelian/GenDihedral.lean`](GaoNonabelian/GenDihedral.lean) | §6 | Generalized dihedral groups $\mathrm{Dih}(A)$, $d(\mathrm{Dih}(A)) = d(A) + 1$, reflection/rotation cases |
| [`GaoNonabelian/DihedralGroups.lean`](GaoNonabelian/DihedralGroups.lean) | §6 | Twisted-shift reduction, Kemperman proof of $d(D_n) = n$, reflection bounds, $`s'(D_3) = 9`$ |
| [`GaoNonabelian/AlternatingFour.lean`](GaoNonabelian/AlternatingFour.lean) | §6 | $d(A_4) = 4$, $s(A_4) = 5$, Harborth constant $s_6(A_4) = 10$, $`s'(A_4) = 16`$ |
| [`GaoNonabelian/PowerBlockExtraction.lean`](GaoNonabelian/PowerBlockExtraction.lean) | §7 | Degree-weighted $g_0$-power theorems and center-power interleaved completion |
| [`GaoNonabelian/BlockInterleaving.lean`](GaoNonabelian/BlockInterleaving.lean) | §7 | Power-block interleaving, central-intersection involution bound, $(2,3)$-reservoirs |
| [`GaoNonabelian/PairFreeAndLargeCenter.lean`](GaoNonabelian/PairFreeAndLargeCenter.lean) | §7 | Pair-free shifted complements, exponent-3 case, $B_6$ reservoirs, large-center $h \le 2$ bounds |
| [`GaoNonabelian/MinimalCounterexample.lean`](GaoNonabelian/MinimalCounterexample.lean) | §7 | Length-complete reservoirs, subgroup/quotient lifting, minimal-counterexample reduction & bounds |

## 4. Main Results

| Result | Lean 4 Declaration | Source File |
| :--- | :--- | :--- |
| Nonabelian Kemperman inequality | `GaoNonabelian.kemperman_nonabelian`, `kemperman_list_prod` | [`Kemperman.lean`](GaoNonabelian/Kemperman.lean) |
| DeVos's lemma & abelian Gao theorem | `GaoNonabelian.devos_lemma`, `central_majority_gao`, `gao_theorem_abelian` | [`DeVosLemma.lean`](GaoNonabelian/DeVosLemma.lean) |
| Center-power multiplicity & coset embedding | `GaoNonabelian.center_quotient_multiplicity_gao`, `gao_iff_coset_productOne_in_prod_zmod` | [`WindowAndCosetReduction.lean`](GaoNonabelian/WindowAndCosetReduction.lean) |
| Distinct-element product lower bounds | `GaoNonabelian.card_distinctProdSet_pred_ge`, `card_distinctProdSet_pred_ge_sub_one`, `card_distinctProdSet_ge_of_four_le` | [`DistinctProdPredBound.lean`](GaoNonabelian/DistinctProdPredBound.lean) |
| Harborth constant $s_k(G)$ API & divisor reduction | `GaoNonabelian.harborthConst`, `harborthConst_ge`, `harborthConst_card_eq_sPrimeConst`, `gao_of_harborthConst_le` | [`Defs.lean`](GaoNonabelian/Defs.lean), [`MinimalCounterexample.lean`](GaoNonabelian/MinimalCounterexample.lean) |
| $h(S) \le 2$ Zhuang–Gao case | `GaoNonabelian.gao_of_max_count_le_two` | [`SmallMultiplicity.lean`](GaoNonabelian/SmallMultiplicity.lean) |
| Nonabelian Freiman $3/2$-theorem | `GaoNonabelian.freiman_three_halves_nonabelian` | [`SmallMultiplicity.lean`](GaoNonabelian/SmallMultiplicity.lean) |
| $h(S) \le 3$ bounds ($\lvert A_3\rvert \le d(G) + t$, $\lvert G\rvert \le 2d(G) + 2$, index-$2$ cosets, $P_1 Q_1$ collapse) | `GaoNonabelian.gao_of_max_count_le_three_of_card_three_le_d`, `gao_of_max_count_le_three_of_card_three_le_add_slack`, `gao_of_max_count_le_three_of_subset_index_two_coset`, `prod_layers_collapse_of_not_hasLenProductOne_max_count_le_three` | [`SmallMultiplicity.lean`](GaoNonabelian/SmallMultiplicity.lean) |
| Ordered-sublist Olson bound & index-$`p`$ lifting | `GaoNonabelian.ordered_productOne_of_aug_prod_zero`, `augNilpotent_index_p_step` | [`GroupAlgebraGao.lean`](GaoNonabelian/GroupAlgebraGao.lean) |
| Abelian, $\mathrm{Dih}_2$, extraspecial $2_{\pm}^{1+2(k+1)}$, modular $M_{p^{m+3}}$ cases | `GaoNonabelian.gao_theorem_fin_pi_zmod_pow`, `gao_theorem_genDihedral_twoGroup`, `gao_theorem_extraspecial2Plus`, `gao_theorem_extraspecial2Minus`, `gao_theorem_modularPGroup` | [`GroupAlgebraGao.lean`](GaoNonabelian/GroupAlgebraGao.lean) |
| Arbitrary-depth Jennings filtration nilpotency | `GaoNonabelian.augNilpotent_of_isJenningsSeries`, `sPrimeConst_le_of_isJenningsSeries` | [`JenningsFiltration.lean`](GaoNonabelian/JenningsFiltration.lean) |
| Exact Heisenberg nilpotency $t(H_{p^3}) = 4p - 3$ | `GaoNonabelian.augNilpotent_heisenbergPGroup`, `not_augNilpotent_heisenbergPGroup_pred` | [`JenningsFiltration.lean`](GaoNonabelian/JenningsFiltration.lean) |
| Generalized dihedral $d(\mathrm{Dih}(A)) = d(A) + 1$ & reflection/rotation cases | `GaoNonabelian.smallDavenport_genDihedral`, `gao_genDihedral_two_torsion_majority`, `gao_genDihedral_le_two_reflections`, `gao_genDihedral_le_two_rotations` | [`GenDihedral.lean`](GaoNonabelian/GenDihedral.lean) |
| Classical dihedral $d(D_n) = n$ & $`s'(D_3) = 9`$ | `GaoNonabelian.smallDavenport_dihedral`, `gao_theorem_dihedral_three` | [`DihedralGroups.lean`](GaoNonabelian/DihedralGroups.lean) |
| Alternating group $A_4$ ($d = 4$, $s_6 = 10$, $`s' = 16`$) | `GaoNonabelian.smallDavenport_A4`, `s6_A4`, `harborthConst_six_A4`, `sPrimeConst_A4`, `gao_theorem_A4` | [`AlternatingFour.lean`](GaoNonabelian/AlternatingFour.lean) |
| Involution-bound & exponent-$3$ cases ($h \le 3$) | `GaoNonabelian.gao_of_max_count_le_three_of_mem_center_of_involution_bound`, `gao_of_pair_free_exponent_three` | [`BlockInterleaving.lean`](GaoNonabelian/BlockInterleaving.lean), [`PairFreeAndLargeCenter.lean`](GaoNonabelian/PairFreeAndLargeCenter.lean) |
| Minimal-counterexample reduction & $h \le 3$ bounds | `GaoNonabelian.gao_conjecture_iff_minimalUncoveredPair`, `minimalUncoveredPair_structural_bounds`, `minimalUncoveredPair_prod_layers_collapse` | [`MinimalCounterexample.lean`](GaoNonabelian/MinimalCounterexample.lean) |
