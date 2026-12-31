# Eisenstein 整数六单位与范数一

- 原文 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 113–117, ch27-ex02；配答 books/classical-number-theory/SOLUTIONS.md 1494–1498, ch27-ex02-answer。
- 固定原文 revision 83557766cc91383beb8d514e1de88083b5494b33，精确 SHA 见对应 JSONL。
- 真实 Mathlib quadratic algebra 范数非负，整数坐标范数一的完整六组枚举。用标准 Mathlib isUnit_iff_norm_isUnit 可得单位充要，star 为实际左右逆；六个单位表达恰为 ±1、±ω、±ω²。仅本题，不冒认其他编号、一般复嵌入或 Euclidean 结构。
- Lean 4.29.1, Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Dependency EisensteinProductExample.lean 165c58f5a8b930cbd657bc03bc7c1ef426b57bfebf643c3f2ad2d3210d33e543, olean d588f356893be92367ff0b8dca60e962033b43129682f113e1369a73664f2d52.
- 严格独立目标、源索引及标准公理回放。
