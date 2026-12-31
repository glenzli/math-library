# Eisenstein 整数乘积与范数例题

- 原文 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 107–111, ch27-ex01；配答 books/classical-number-theory/SOLUTIONS.md 1488–1492, ch27-ex01-answer。
- 固定原文 revision 83557766cc91383beb8d514e1de88083b5494b33，精确 SHA 见对应 JSONL。
- 直接用 Mathlib QuadraticAlgebra ℤ (-1) (-1) 的真实坐标环及 canonical root、norm MonoidHom，算原题乘法、因子和积的范数并验证可乘性；仅本例，不冒认一般复嵌入、几何、Euclidean 性或素数分类。
- Lean 4.29.1, Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；Basic.lean 791551e59e55d75035cff26ecec2f3c14d398773c4e159cd9d85e7d0f896b585, Basic.olean 6f47035a6e0560878726061a894e60ddea3bfdd5db7767ff5139c5d2468d9363。
- 严格目标、源索引及独立标准公理回放。
