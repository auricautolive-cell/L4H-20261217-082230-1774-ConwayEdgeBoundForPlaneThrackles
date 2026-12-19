# Lean replay of Song's seventeen-vertex theta instance

This supplement verifies the conditional exclusion of the rotation named `theta_2_8_8_rot1` in Filković's census. It builds the symmetry-constrained DIMACS formula in Lean and compares each of its seven branches with the corresponding file from Song's archive. The streaming checker passes each accepted branch's unsatisfiability result to `SongTheta.no_pattern_of_branch_unsat`.

The kernel verifies that each symmetry maps an admissible crossing pattern to an admissible pattern. The least word in the orbit satisfies the three lexicographic comparisons. `SongTheta.constrained_sat` carries that result into the CNF, and `SongTheta.reduce_to_after_song` gives the resulting 48-entry census obligation once the branch results are supplied. [Song's symmetry argument and certificates](https://arxiv.org/html/2612.06932v1#S6.SS2) · [Filković's definitions](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310/lean/formula)

## Replay

Use Lean 4.35.0 in a Lake workspace pinned to Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its dependencies built. Check out Filković's source repository at `80fed7267f0df626ac98b610164c63117e195310`. Download Song's full archive using the verification guide and extract the seven CNF and LRAT pairs into one directory. [Download guide](https://zenodo.org/records/24785780)

The script takes a temporary copy of Filković's pinned sources and applies `lean-4.35.0.patch`. The patch uses the clause representation and LRAT checking functions shipped with Lean 4.35.0. It leaves the formula generator and certificate reader unchanged.

Run the following from this directory. Supply three absolute paths. The final line reports the exclusion after all seven branches return unsatisfiability.

```sh
sh replay.sh /path/to/lake-workspace /path/to/ctc /path/to/certificates
```

Pass `--build-only` before the three paths to compile the proof and checker without reading the certificate files.

The frozen Conway conjecture still requires the other census entries and the reduction from drawings to the census. The files in this supplement are research contributions to that problem. Original code and prose in this directory are shared under CC BY 4.0. The imported formalization and checker from Filković retain their upstream MIT license. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Upstream source and license](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310)
