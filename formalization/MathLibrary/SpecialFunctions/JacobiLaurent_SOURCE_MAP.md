# Jacobi Laurent 双边递推与一致绝对收敛

- 对应《特殊函数》78.1 的两个独立原文对象：双边系数递推的解，以及任意紧闭环带上的一致绝对收敛。精确原文区间、Git 修订、哈希、稳定锚、证明说明与 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/jacobi-laurent.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/03-jacobi-laurent.md)明确固定 $0<q<1$、整数指标和复数系数。Lean 将递推等价于闭式，而非只证明单边归纳；显式给出非负可求和、与环带中复数无关的控制项，并分别证明复数部分和网及其模的部分和网一致收敛。附加的级数移位关系属于已证明的辅助结论，不单列为第三个原文对象。
- Mathlib 已提供 JacobiTheta₂ 的以复指数表示的可求和性、通用比值判别、整数求和与一致求和判别。本模块直接调用通用结论，补足此处 Laurent 系数递推及整数幂环带控制与源文语义对齐；并非重复构造 JacobiTheta₂。
- **边界**：尚未从无限乘积的全纯性与系数唯一性导出该递推，尚未确定 $c_0$，未证明 Durfee 分拆恒等式、三重积、theta 乘积与零点，不等于 78.1 全部或整章形式化。原章及习题解答均未修改。
- 固定 Lean 与 Mathlib 的局部验证：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.JacobiLaurent
  python3 verify_sources.py --index source-anchors/book-special-functions/jacobi-laurent.jsonl
  ```

  四个来源对应声明及附加移位定理仅使用标准 Lean 核公理 `propext`、`Classical.choice`、`Quot.sound`。锚点审阅在隔离的 Math Workspace 快照捕获与复验，不修改共享聚合或其他代理的状态。
