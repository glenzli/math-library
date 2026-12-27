# 后继基数的驻集分拆：形式化来源

- [稳定锚文稿](../../source-anchors/book-stationary-splitting/01-stationary-splitting.md) 与 [独立来源索引](../../source-anchors/book-stationary-splitting/stationary-splitting.jsonl)。
- `MathLibrary.Logic.StationarySplitting.successor_stationary_partition` 完整覆盖《逻辑与集合论》第二十章定理 20.3，一个源对象、一个锚定声明；Mathlib 的无限鸽巢原理与后继基数正则性是依赖，不是重复实现对象。
- 依赖独立释放的 `MathLibrary.Logic.ClubStationary`（结果 `math1228-lean-club-stationary-validated`，tree `1485bb96f1e9512171424edef1941b5f709736d2`，模块 SHA-256 `8bb1147f35dab8c880d5422e12bf47c8251d77c575f4422d82f37c6a641eaaf0`），原模块保持逐字节不变。发布或构建需先包含该模块。
- 依原文定义，真正的驻集 `S⊆κ` 对每个闭无界集相交。模块证明合法尾部为闭无界、驻集截取该尾部仍驻；利用序数和基数关系及真实等势关系构造各 `eβ`，而非输入双射证书。Fodor 的适用条件逐项检查，包括值域和严格压低性；从驻纤维非空证明指标确实低于 λ。无限鸽巢原理和后继基数性质推出同一指标的纤维基数等于 κ，构造对应的双射，选取 κ 个两两不交的驻子集。
- 最后显式把剩余点加入编号零的驻子集；分别证明每个集合驻、集合两两不交、并等于原始 `S`。最终索引域是整个 `Iio (succ λ).ord`，恰为 κ 项，不只是一个下界、互不相交的族或局部覆盖。不存在额外关于驻性或分拆的证书假设。
- 固定教材修订 `9d25a70dae453d22eb61256702227f264994e9b6`，源章 SHA-256 与此前独立审核记录相同。20.1、习题及迫使模型不在本批计数内。
- 定向复现：`lake build MathLibrary.Logic.StationarySplitting`；`python3 verify_sources.py --index source-anchors/book-stationary-splitting/stationary-splitting.jsonl`（在 formalization 目录，并已包含 ClubStationary）。
