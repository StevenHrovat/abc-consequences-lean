# abc-consequences-lean (DRAFT, not published)

Lean 4 / Mathlib proofs of two conditional implications, each with the abc conjecture as an explicit hypothesis:

* `Erdos398.erdos_398.variants.of_abc`: abc ⟹ `{n | ∃ m, n ! + 1 = m ^ 2}` is finite (Brocard's problem, Overholt 1993).
* `FermatCatalanConjecture.fermat_catalan.variants.of_abc`: abc ⟹ Fermat–Catalan conjecture (Waldschmidt 2015).

The abc conjecture is not proved here and is not an axiom.

* `Challenge.lean`: statements (Mathlib-only imports).
* `Solution.lean`: proofs.
* `comparator.json`: Comparator configuration listing both theorems.
* `formalization.yaml`: Palomar metadata.

These proofs were moved out of google-deepmind/formal-conjectures PR #9921 per review.
Build: `lake build` (Lean v4.33.1, Mathlib v4.33.1). Axioms of both theorems: `propext`, `Classical.choice`, `Quot.sound`.
