# The 0-rotatability of regular spiders

A regular spider consists of one hub and k paths (legs), each of length L edges, meeting only at the hub. The conjecture is that for any prescribed vertex of this tree there is a graceful labeling: the vertices have distinct labels 0 through kL, the absolute differences along edges are exactly 1 through kL, and the prescribed vertex is labeled 0.

The proof uses the paired-leg extension: add two length-L legs while preserving one existing zero label and a cut/weight invariant. The labels in two alternating bands derive from a graceful permutation with a specified start. The accompanying formal proof handles all positive k and L without a finite restriction; the path seed constructions and every small case are included. This proves the stated equal-length result, not the stronger 0-rotatability or gracefulness conjectures for arbitrary trees.

## Verification

- `Challenge.lean` defines the exact indexed graph and states the theorem, independently of the proof development. Its deliberate `sorry` is the conventional challenge hole only.
- `Solution.lean` supplies the proof of the identical statement, using the full development in the other modules.
- `comparator.json` selects that statement and permits only the three standard Lean axioms.
- The original version was locally verified with Lean 4.19.0; the current port also builds successfully on 4.37.1. Local Comparator could not initialize its sandbox (read-only /root in the execution environment); the external Palomar check is pending. Run `lake build` and `lake comparator` on a clean clone.
- This package is prepared for independent machine verification. No independent human review or priority determination is claimed.

## Provenance

The result addresses the conjecture in Rofa (arXiv:2312.16235; see also arXiv:2611.29448 for length four). The work credits the root labeling construction of Rofa and classical path-labeling results of Rosa and Monopoli. Dumitru and Nacu (Hexagon:2612.05303v1 and Hexagon:2612.07875v1) establish ordinary gracefulness with bounded numbers of nontrivial legs of arbitrary lengths; their latter paper also uses cut-and-gap insertion for hub-zero labelings. Our statement concerns arbitrary numbers of equal-length legs and a prescribed arbitrary zero vertex. Related work is listed in the structured metadata. Steven Ball directs the research; the proof and Lean formalization were developed with substantial ChatGPT (Vex) assistance. AI use is disclosed; priority is not asserted.

Licensed under Apache-2.0. See LICENSE.
