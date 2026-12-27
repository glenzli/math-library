# Euler 第二 q 级数：真实无限积与绝对收敛

- 对应《特殊函数》76.3 的两个独立原文对象：Euler 第二 q 级数的无限积恒等式，以及全平面绝对收敛。精确原文区间、Git 修订、来源哈希、稳定锚和五条对应 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/euler-second-q-series.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/04-euler-second-q-series.md) 与 Lean 保持固定实数 $0<q<1$、任意复数 $z$。直接复用已形式化的有限 q-Pochhammer 积与 q-factorial 定义，严格验证分母非零和系数递推。以比例趋零证明每个闭圆盘上的一致绝对控制；在零点用一致收敛取得连续性。由系数等式得到函数移位，有限迭代及趋零，再借用 Mathlib 的绝对尾扰动乘积收敛定理取极限。即使 $z$ 恰产生某个零因子也成立，过程中没有除以乘积或级数值。辅助移位等式另核验，不另计独立源对象。
- 本地 Mathlib 具有标准普通 Pochhammer、多项式与乘积/求和判别，但未检得本第二 q-Euler 展开的直接定理；通用工具直接复用，不重复实现。
- **边界**：已证明实际 `HasProd` 及对应 `tprod = tsum`，并非形式级数或有限近似。但未声称已证明一般无限 q-二项式、Euler 第一级数、全纯性、经典极限或整章。原章节和题解均未修改。
- 固定 Lean 和 Mathlib 局部真实验证：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.EulerQSeries
  python3 verify_sources.py --index source-anchors/book-special-functions/euler-second-q-series.jsonl
  ```

  五个来源对应声明及辅助移位定理仅依赖标准核公理 `propext`、`Classical.choice`、`Quot.sound`。Math Workspace 在隔离快照捕获语义审阅并复验，不修改共享聚合或其他代理的状态。
