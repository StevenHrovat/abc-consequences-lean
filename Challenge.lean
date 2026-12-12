/-
Copyright 2026 Steven Hrovat.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Two consequences of the $abc$ conjecture (Challenge)

Statements only. Both theorems have the form "$abc$ implies $X$", with the $abc$ conjecture
(`ABC.AbcConjecture`) as an explicit hypothesis; the $abc$ conjecture itself is not proved here.

* `Erdos398.erdos_398.variants.of_abc`: $abc$ implies that $n! + 1 = m^2$ has only finitely many
  solutions (Brocard's problem) [Ov93].
* `FermatCatalanConjecture.fermat_catalan.variants.of_abc`: $abc$ implies the Fermat–Catalan
  conjecture [Wa15].

*References:*
- [Ov93] M. Overholt, *The Diophantine equation $n! + 1 = m^2$*, Bull. London Math. Soc. **25**
  (1993), no. 2, 104.
- [Wa15] M. Waldschmidt, *Lecture on the $abc$ conjecture and some of its consequences*, in
  *Mathematics in the 21st Century*, Springer Proc. Math. Stat. **98**, Springer (2015), 211–230.
-/

@[expose] public section

open scoped Function

namespace ABC

/-- The radical of $n$: the product of the distinct prime factors of $n$ (so $\operatorname{rad}(1) = 1$). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
The **$abc$ conjecture** (Masser–Oesterlé), as a proposition: for every real $\varepsilon > 0$,
there are only finitely many triples $(a, b, c)$ of pairwise coprime positive integers with
$a + b = c$ and $c > \operatorname{rad}(abc)^{1+\varepsilon}$.
It is an open problem; it is **not** assumed as an axiom here. It appears only as a hypothesis of
the two theorems.
-/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ) ^ (1 + ε) < c}.Finite

end ABC

namespace FermatCatalanConjecture

/--
The set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$, with $a, b, c$ pairwise
coprime positive integers and $m, n, k$ positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

/-- The set of triples $(a^m, b^n, c^k)$ arising from solutions in `FermatCatalanSet'`. -/
def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat–Catalan conjecture is true: `FermatCatalanSet` is finite. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

end FermatCatalanConjecture

namespace Erdos398

open Nat

/--
Overholt [Ov93] proved that the $abc$ conjecture implies finiteness of the solutions of
$n! + 1 = m^2$ (Brocard's problem). The argument applies $abc$ at $\varepsilon = \tfrac{1}{2}$ to
the coprime triple $(1, n!, m^2)$; the key point is $\operatorname{rad}(n!) = n\# \le 4^n$.
-/
theorem erdos_398.variants.of_abc (habc : ABC.AbcConjecture) :
    {n | ∃ m, n ! + 1 = m ^ 2}.Finite := by
  sorry

end Erdos398

namespace FermatCatalanConjecture

/--
The $abc$ conjecture implies the Fermat–Catalan conjecture (Waldschmidt [Wa15]): applied at
$\varepsilon = \tfrac{1}{41}$ to the triple $(a^m, b^n, c^k)$, using that
$\tfrac1m+\tfrac1n+\tfrac1k \le \tfrac{41}{42}$ whenever it is below $1$.
-/
theorem fermat_catalan.variants.of_abc (habc : ABC.AbcConjecture) : fermatCatalanConjecture := by
  sorry

end FermatCatalanConjecture
