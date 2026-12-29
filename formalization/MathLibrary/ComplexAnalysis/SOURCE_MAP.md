# 《复分析》第一章习题的 Lean 来源

本批对应教材 Git 修订 `83557766cc91383beb8d514e1de88083b5494b33` 的 [第一章](../../../books/complex-analysis/01_complex_plane_and_holomorphic_derivative.md)和[配对题解](../../../books/complex-analysis/SOLUTIONS.md#第一章)。原文和答案的完整文件及条目区间的 SHA-256 见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)。两道题的稳定标识和答案配对见[锚文稿](../../source-anchors/book-complex-analysis/01-plane-and-derivative-exercises.md)。

| 习题 | 题面行 | 题解行 | 状态 | 对应数学内容 |
| --- | --- | --- | --- | --- |
| `ch01-ex01` | 167–171 | 5–23 | 完成 | 重合端点给出全平面，`Complex.re_add_im` 给出坐标参数式。不同端点时平移至中点并除以端点差，将等距条件化为归一化坐标实部为零。参数式双向成立，方向非零，并由 Mathlib 的实内积定理得到与端点差垂直。 |
| `ch01-ex02` | 173–177 | 25–40 | 完成 | 对每个非零增量给出原题解的精确差商。以穿孔邻域极限刻画复导数，限制到实轴和虚轴后比较极限，再在原点沿全复平面取极限。可微点恰为原点，导数为 $2-i$，任何非空开集都包含不可微点。 |

第一章正文与习题 1.3–1.5 尚未在本索引中复核。

在 `formalization/` 使用 `lean-toolchain` 和 `lake-manifest.json` 锁定的版本复核本批。

```sh
lake --wfail build MathLibrary.ComplexAnalysis.PlaneAndDerivativeExercises
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
