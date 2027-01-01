# Eisenstein 整数中的七个素数例

- [原题](../../../books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md) 119–123 行（`ch27-ex03`），[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1500–1504 行；固定修订 `83557766cc91383beb8d514e1de88083b5494b33`。
- 在实际的 Eisenstein 整数环中，2、5、11 为素元；3 由范数为 3 的素元 $1-\omega$ 的平方乘单位得到；7、13、19 各为一对不相伴共轭素元之积。7 和 13 的见证分别是 $2-\omega$ 和 $3-\omega$，与原答相同。
- 依赖已验证的实际主理想指数、有限域中的无根条件、六个单位。Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。
- [精确来源及公理复验索引](../../source-anchors/book-classical-number-theory/eisenstein-prime-examples.jsonl)；[Math Workspace 锚点](../../source-anchors/book-classical-number-theory/appendix-by-eisenstein-prime-examples.md)。
- 只覆盖所列七例，不把这些结果计作一般分解定理的形式化。
