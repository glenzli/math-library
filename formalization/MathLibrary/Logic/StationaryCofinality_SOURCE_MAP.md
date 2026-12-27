# 指定共尾性的驻集：形式化来源

- [稳定锚文稿](../../source-anchors/book-stationary-cofinality/01-stationary-cofinality.md) 与 [独立来源索引](../../source-anchors/book-stationary-cofinality/stationary-cofinality.jsonl)。
- `MathLibrary.Logic.StationaryCofinality.stationary_cofinality_class` 完整覆盖《逻辑与集合论》第二十章命题 20.1，一个源对象、一个锚定声明。输入为正则不可数基数 κ、无限正则基数 ν 且 ν<κ；结论为实际的全部指定共尾性点构成驻集。`Cardinal.IsRegular ν` 的定义本身包括无限条件；并非只对 ω 或后继基数成立。
- 复用已独立验证并提交的 `MathLibrary.Logic.ClubStationary`（tree `1485bb96f1e9512171424edef1941b5f709736d2`，模块 SHA-256 `8bb1147f35dab8c880d5422e12bf47c8251d77c575f4422d82f37c6a641eaaf0`）；真实 `Stationary` 定义要求空间内子集及与每个闭无界集相交。未改动依赖模块。
- 对任意给定 club，使用 `WellFounded.fix Ordinal.lt_wf` 逐阶段构造属于该 club 的序数；每一阶段只依赖此前各项，先由正则性及指标基数界证明严格上确界低于 κ，从无界性选择更高点。利用真实递归方程证明整个 ν 长序列严格递增。证明完整序列的上确界仍低于 κ，所有成员严格低于它，且它是非零极限；调用 Mathlib 既有共尾性公式及 ν 正则性得上确界共尾性恰为 ν。再证明 C∩δ 的实际序数上确界等于 δ，用原定义的闭性得到 δ 属于 C。序列、共尾性和驻性均为证明内容而不是假设。
- Mathlib 已有超限递归、序数共尾性与正则基数小族上确界工具，直接复用；未发现此完整驻集定理。固定教材修订 `757b946c7da2a5a39cd52d1be5bf0136ca08bd32`，章文件 SHA-256 与之前独立核验记录精确一致。未重复计入 20.2、20.3，不宣称本章习题或模型/迫使语义形式化。
- 定向复现：`lake build MathLibrary.Logic.StationaryCofinality`；`python3 verify_sources.py --index source-anchors/book-stationary-cofinality/stationary-cofinality.jsonl`（在 formalization 目录，依赖已提交）。
