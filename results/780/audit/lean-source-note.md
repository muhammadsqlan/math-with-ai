# Lean source for the Finch cube shadow moment

The single Lean block below is the complete contents of `CubeShadow780.lean`. Copy it as UTF-8 with LF line endings and a final newline. It includes the original pair-counting certificate and the independent extension to normalized sphere integrals.

Use Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In a project with that revision and its compiled mathlib cache, run the following commands.

```sh
sha256sum CubeShadow780.lean
lake env lean -j1 CubeShadow780.lean
```

Expected source SHA-256 is `e5b50a054c17f43863dbff393604b904663a17de90442f521ee86dc5e6aaea4d`. Every printed axiom list consists of `propext`, `Classical.choice`, and `Quot.sound`. The cloud run used a single pinned CPU at nice level 19. Dependencies missing from its read-only olean caches were elaborated from that same mathlib revision in the input stream.

[CubeShadow780.lean](CubeShadow780.lean)
