# 穿入迫使的真实主条件边界：形式化来源

- [稳定锚文稿](../../source-anchors/book-logic-and-set-theory/28-master-condition-boundary.md) 与 [独立来源索引](../../source-anchors/book-logic-and-set-theory/master-condition-boundary.jsonl)。
- `MathLibrary.Logic.ClubShootingMaster.master_condition_boundary` 对应固定源28.3证明27–29行的真实外部末端条件边界子对象。复用已验证的 ClubShootingUnion.Condition/EndExt/Tail/实际 tail_dense（冻结树 dc2068fa631fa9f1a19c925d2c332c68ff0da1ee）、ClubShootingCap 的 LocalCap、小族实际链及真实封顶加强（冻结树 aee114b1b7b0e852b56ac09c46cf8303342160ac），同一实际条件类型和末端关系，不重写27.2、27.3。复用 Mathlib 序数实际传递、集合成员及子集；未找到本源实际主条件边界的现成 Mathlib 对应。
- `CompatibleOn P` 要求真正允许条件作共同加强；`PredenseOn P` 精确要求在 q 下的所有实际允许加强都与指定集合中某允许成员真相容。`MasterOn` 对实际指定 H 稠密族中的每一在 P 上真正稠密的集合，检查其与 H 的交在 q 下预稠密。H 和稠密族局部显式，未假定真实初等性或完整 proper。证明若 q 真加强每个局部稠密要求的一个 H 允许成员，则 q 主条件：任一 r≤q 本身即共同加强，亦证明主条件加强仍主。
- `PositiveData` 仅给源需用的 δ∈S 时旧小条件族、共尾序列、稠密枚举、小族包含于 H、真实封顶旧可用和封顶点确为指定δ。调用上一批真 cap 递归及真末端延长全链，链逐步从小族中选择实际 D_n 成员，因小族⊆H 故实际见证也在 H。每个稠密要求的枚举见证由 q 真加强，得到真实主条件。这里无需 D_n 开放性；不把 q 属于每个 D 当成假设。
- 反向给更直接的同源固定初段论证，不额外需泛型存在：候选 q 是允许主条件，复用实际尾端稠密在 q 下取实际允许加强 r 中某 z>δ。对任一α<δ，H 的尾端稠密要求属于真实指定族，且由真实 tail_dense 确实稠密。用主条件在 r 处取得实际 b∈H∩D 及共同允许加强 t。H 截断界给 b 的见证 α<a<δ；t 包含 a 且真末端延长 r，r 中 z>δ>a，故固定初段证明 a∈r。对每个α皆可，r 的真实闭性在非零极限 δ<θ 给 δ∈r⊆S。这是对原文取泛型并闭性论证的直接更强局部证明，不假定 q 已含 δ，也不假定存在任意外部泛型。
- 全部局部旧条件显式：真实序数截止/δ非零极限、S无界、允许族单点尾扩张闭包、H 内真实点严格低于 δ、每个 α<δ 尾端要求旧可用；δ∈S 时原文给局部旧小族、稠密枚举、确切封顶旧可用。不从外部构造或选择推出旧初等性、旧模型整体公理或这些内部闭包；不是完整内部28.3、28.4驻性的证明、一般 proper、相对一致性或 CH。固定源修订 dea445f3a2bc0b0ee7af880891724509c0231dc1，章 SHA 与独立严审冻结记录一致。只计一个明确外部真实组合证明子对象。
- 新锚使用实际书域 `source-anchors/book-logic-and-set-theory/`，独立章节号28；Math Workspace 隔离索引识别 bookKey=book-logic-and-set-theory, chapter=28，无编号重复。未移动旧锚或修改共享配置。
- 复现：formalization 目录 `lake build MathLibrary.Logic.ClubShootingMaster` 和 `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/master-condition-boundary.jsonl`。
