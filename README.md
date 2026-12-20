# ERL-Lean

**Machine-verified foundations of Existential Realist Logic in Lean 4**

ERL-Lean is an open-source formalization of Existential Realist Logic (ERL), a philosophical logic that distinguishes present existence from the broader notion of reality. It connects the logical foundations developed in *Logic of ER I–IV* with machine-checked definitions, theorems, and counterexamples.

[Online documentation](https://tenz-in.github.io/ERL-Lean/) · [Source code accompanying ERL V](https://github.com/tenz-in/ERL-Lean/tree/cb8943db5df21e2f4df42d122e6cc30ea9b0e36b) · [License](LICENSE)

## Philosophical background

Existential Realism distinguishes two predicates:

- **E(x):** x is presently instantiated at the time of evaluation.
- **R(x):** x is real at the time of evaluation, which may include preserved historical occurrences.

This distinction allows the logic to express the idea that something can be real without presently existing. Quantification ranges over an outer semantic domain; existence restrictions are expressed within the language itself. Tense operators relate evaluations at different times.

ERL-Lean investigates the formal consequences of this framework. Its purpose is not to establish the metaphysical truth of Existential Realism, but to make the represented logical claims precise, inspectable, and independently checkable.

## Research paper — Logic of ER V

*Logic of ER V: Machine-Verified Foundations of Existential Realist Logic in Lean 4*  
Tenzin C. Trepp and Luis Gustavo B. Pinho (2026)
https://doi.org/10.5281/zenodo.25443308

The following sections provide a condensed, accessible account of the accompanying paper.

### From named formulas to scoped syntax

The named language uses familiar variable names, while the internal scoped language identifies variable occurrences by their positions in a binding context. This representation makes variable scope explicit and facilitates formal reasoning about substitution and evaluation.

For example, in `∀x E(x)`, the occurrence of `x` is represented internally by a reference to its binder rather than by its name.

The two representations are connected by verified translation and evaluation theorems. The direct correspondence currently covers the fragment containing existence applied to variables, universal quantification, negation, implication, conjunction, and the universal future and past operators.

### Main machine-checked results

| Result | What it establishes | Lean source |
| --- | --- | --- |
| Semantic correspondence | Successfully translated formulas agree in truth value when the named and scoped variable environments correspond. | [`Named.correspondence`](ERL/Logic/Named.lean#L318) |
| Scoped round trip | A formula in the supported scoped fragment can be embedded into named syntax and recovered by translation, given a distinct-name context of matching length. | [`Named.roundtrip`](ERL/Logic/NamedRoundtrip.lean#L70) |
| Free-for criterion | The executable variable-substitution check agrees exactly with the formal direct free-for judgment. | [`Named.freeForCheck_correct`](ERL/Logic/Named.lean#L122) |
| Semantic substitution | Under direct free-for, substituting a variable agrees semantically with updating the corresponding variable assignment. | [`Named.substitution_semantics`](ERL/Logic/Named.lean#L254) |
| Structural alpha-equivalence | Alpha-related formulas in a shared context have equal successful translations. The converse holds for recursively primitive formulas in a distinct-name context, given successful equal translations. | [`Named.alpha_sound`](ERL/Logic/NamedAlpha.lean#L136), [`Named.alpha_complete`](ERL/Logic/NamedAlpha.lean#L263) |

The wider library also includes an explicit two-time model and a soundness-based non-derivability result for the represented calculus. These are specific formal results, not a consistency proof of the entire manuscript system. See [`Consistency.lean`](ERL/Logic/Consistency.lean).

### A metatheoretical finding: meaning versus syntactic structure

Consider two formulas:

```text
∀x (E(x) ∧ E(x))
∀x ¬(E(x) → ¬E(x))
```

The first uses conjunction; the second expresses it through negation and implication. Translation expands conjunction into its primitive representation, so both formulas produce the same scoped expression.

However, the original formulas are not structurally alpha-equivalent: changing the names of bound variables cannot change the logical constructors of a formula.

Both the translation collision and the absence of structural alpha-equivalence are verified in [`NamedAlpha.lean`](ERL/Logic/NamedAlpha.lean#L31).

This example illustrates an important distinction: a translation can preserve semantics without preserving every feature of the original syntax. It explains why the converse alpha-equivalence theorem requires a restricted grammar.

### Relationship to ERL I–IV

The maintained library takes the Final General Author Editions of 30 October 2026 as its source specification.

| Source | Research focus | Representation in ERL-Lean |
| --- | --- | --- |
| ERL I | Core logic, semantics, soundness and conservative predicate extension | [Syntax, semantics and metatheory](ERL/Logic/) |
| ERL II | Comparative temporal ontology and frame classes | [Frames](ERL/Logic/Frames.lean), [ontology profiles](ERL/Logic/Profiles.lean) and selected invariance results |
| ERL III | Conditional physical models and underdetermination | [Abstract physical interfaces](ERL/Physics/Interfaces.lean) |
| ERL IV | Branching reality, open futures and agency | [Branching frames, semantics and examples](ERL/Branching/) |

Coverage varies by result: some statements are directly represented by checked theorems, others by conditional interfaces or research constructions. The online documentation provides further source-level detail.

### Scope and open questions

- Full equivalence with the manuscript's named grammar remains open. Reality predicates, equality, ordinary predicates, constants and general terms are outside the direct named–scoped correspondence, although broader scoped or semantic representations support selected results involving them.
- The current free-for test concerns direct variable replacement without preliminary alpha-renaming. Its relationship to the full manuscript convention remains to be settled.
- Some branching and agency results require explicit hypotheses, including the local live-history witness relevant to ERL IV.
- The physical interfaces do not establish empirical adequacy or independently derive physical geometry or quantum dynamics.

A successful Lean build checks the encoded proof terms under their stated assumptions and dependencies. It establishes neither unrestricted consistency of ERL nor the truth of the underlying metaphysical theory.

## Repository structure

```text
ERL/
  Logic/        Syntax, semantics, translation and metatheory
  Branching/    Branching histories, live continuations and agency
  Physics/      Conditional physical interfaces
  Audit.lean    Transitive axiom-dependency audit
ERL.lean        Library entry point
scripts/        Build and audit scripts
docs/           Online documentation
```

## Build and verify

The library uses **Lean 4.19.0**, pinned in [`lean-toolchain`](lean-toolchain), with no external Lake packages.

Install the pinned Lean toolchain using your preferred Lean toolchain manager (such as elan), then run:

```sh
git clone https://github.com/tenz-in/ERL-Lean.git
cd ERL-Lean
lake build
lake env lean ERL/Audit.lean
```

Alternatively, from PowerShell:

```powershell
./scripts/build.ps1
./scripts/audit.ps1
```

The build checks the represented formal statements. [`ERL/Audit.lean`](ERL/Audit.lean) prints the transitive axiom dependencies of selected declarations. The permitted standard dependencies in the project verification record are `propext`, `Classical.choice`, and `Quot.sound`.

For the exact source revision referenced by the paper, use the [ERL V source snapshot](https://github.com/tenz-in/ERL-Lean/tree/cb8943db5df21e2f4df42d122e6cc30ea9b0e36b).

## Reference and citation

Trepp, T. C., & Pinho, L. G. B. (2026). *Logic of ER V: Machine-Verified Foundations of Existential Realist Logic in Lean 4.* https://doi.org/10.5281/zenodo.25443308

When citing a particular machine-checked result, please also identify the Lean declaration and the repository commit used.

For the philosophical background, see [Existential Realism](https://tenz.in/en/existential-realism/).

## License

Source code and the online documentation in this repository are licensed under [Apache-2.0](LICENSE).
