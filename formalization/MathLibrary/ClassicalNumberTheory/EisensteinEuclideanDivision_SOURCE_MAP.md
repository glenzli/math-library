# Eisenstein 整数实际范数除法

- 原书 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 34–47 定理27.2（原文包含证明、无单列配答）。
- 固定 revision 83557766cc91383beb8d514e1de88083b5494b33；精确 SHA 见对应 JSONL。
- 真实整数二次代数与共轭、正范数，逐坐标对z·conj(w)/N(w)最近整数取整，以整数除余精确证明半格界，构造实际商余，4N(r)≤3N(w)、有理3/4界及严格范数下降均成立。只覆盖原编号，不冒认下文PID/UFD。
- Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。依赖 EisensteinPrincipalIndex.lean 2e0b539765d022b9bde427bc5bac741197291a81a389671ba1f8f25f3058bd78 / olean e9d30e40442a874d516493ec9a5e1da25e00f73378b90c3d93333f69fa8e9bdf。
- 严格单目标、源索引及独立标准公理回放。
