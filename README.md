# ERL-Lean

Lean 4 formalization of scoped ERL syntax, semantics and conditional results.
The library uses Lean 4.19.0 with no external Lake packages.

Install the pinned Lean toolchain using your preferred Lean toolchain manager.
From this directory run ./scripts/build.ps1 and ./scripts/audit.ps1.
The audit prints transitive dependencies of selected declarations.
The build checks encoded statements under their explicit hypotheses.
Full named-source equivalence and the author convention for free-for remain open.

Source code and the online documentation in this repository are licensed under [Apache-2.0](LICENSE).

[Online documentation](https://tenz-in.github.io/ERL-Lean/)