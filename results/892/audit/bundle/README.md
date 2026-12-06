# Open Math Chat 892 independent audit

The written all-ratio proof and the priority audit are in Audit.md. The exact Lean target is Audit892.All892. The theorem Audit892.allFromConstructions exposes the three remaining inputs. Audit892.bigGoal and the six-good upper and lower certificates are unconditional under their stated instance hypotheses.

Audit892.lean is a single source file. It incorporates the finite Hall module from mathlib (with its Apache-2.0 notice), the zero-loss source originally distributed with attempt 1, the eight charging lemmas originally distributed with attempt 2, and the new audit. There are no generated object files. Verification needs Lean 4.19.0 and a built mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b. The source SHA-256 is fd76d9ff64f334e66d522a37b7f24ad9312a48aba275ddf5c5dc68a495529224.

To replay after extracting into an owner-only directory, run

    python3 verify.py --lean /path/to/lean-4.19.0-linux/bin/lean --mathlib /path/to/mathlib4

An optional --archive-stdin reads the same bundle's bytes on standard input. On Linux the script checks CPU, memory, disk and load, sets affinity to one allowed CPU at nice +15, and enforces per-run memory and time limits. The Lean file embeds the finite Hall module because the prebuilt cache in this workspace does not include its compiled object. Its three immediate dependencies are available in the cache.

Verification.log records the actual integrated Lean replay. six.py directly enumerates the six-good example. test_transfers.py is the script from the original attempt 2 and does not constitute an exhaustive test of arbitrary instances. Numbers and input fingerprints are in Evidence.txt.