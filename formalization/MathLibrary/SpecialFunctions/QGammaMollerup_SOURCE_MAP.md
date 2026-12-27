# q-Gamma 的对数割线夹逼与唯一性

- 独立源对象 2：《特殊函数》77.2 的对数割线不等式以及满足正值、归一化、q 步递推、对数凸性的函数的唯一性。原文区间、Git 修订、哈希、稳定锚和两条对应 Lean 声明见 [来源索引](../../source-anchors/book-special-functions/q-gamma-uniqueness.jsonl)。
- [锚文稿](../../source-anchors/book-special-functions/02-q-gamma-uniqueness.md) 与 Lean 的假设和结论吻合：正实轴上对数凸，固定 $0<q<1$，实数 $x>0$。显式验证 q 括号正性、对数递推、整数点归一化差、凸函数相邻割线界、平移后括号的极限和正实对数的单射性。上界采用弦线法；唯一性证明使用任意 $x>0$ 的相邻割线和自然平移，不必依赖无限积或假定极限存在。
- Mathlib 4.29.1 提供普通 Gamma 的 Bohr–Mollerup 定理及凸函数割线基础事实，但本地检索没有普通 q-Gamma 步递推的直接唯一性定理。新增本模块不是直接重命名普通 Gamma 定理。
- 仅证明唯一性（至多一个）与正文中的对数割线不等式；不宣称已构造 77.1 的 q-Gamma 无限乘积、全部乘积夹逼公式、证明存在性、统一经典极限、Jackson Beta 积分或整章形式化。
- 独立验证（固定 Lean/Mathlib）：

  ```sh
  cd formalization
  lake build MathLibrary.SpecialFunctions.QGammaMollerup
  python3 verify_sources.py --index source-anchors/book-special-functions/q-gamma-uniqueness.jsonl
  ```

  两条核心声明的核公理仅为 `propext`、`Classical.choice`、`Quot.sound`。Math Workspace 在本批隔离快照重建锚点、捕获语义审阅并复验，不修改共享模块聚合或其他代理的审阅状态。
