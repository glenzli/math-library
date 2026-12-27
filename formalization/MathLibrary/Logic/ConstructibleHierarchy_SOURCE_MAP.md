# 构造层的传递性和序数刻度：形式化来源

- [稳定锚文稿](../../source-anchors/book-constructible-hierarchy/01-constructible-hierarchy.md) 与 [独立来源索引](../../source-anchors/book-constructible-hierarchy/constructible-hierarchy.jsonl)。
- `MathLibrary.Logic.ConstructibleHierarchy.constructible_layer_properties` 完整覆盖《逻辑与集合论》第十七章定理 17.1 的四项数学结论，一个源对象、一个锚定声明。Mathlib 已有真实 ZFSet、IsOrdinal/VonNeumann 和序数超限递归；没有查到实际 L 层传递性和序数刻度的完整定理。实际 `constructible` 递归为零层空、后继 `Def`、非零极限此前各层之并，分别证明三种方程。
- 依赖 `ConstructibleInitialStages` 的实际 `Def` 与初始层模块（已验证结果 `math1228-lean-constructible-initial-validated`，tree `6b08edaa632ef245dd1a629c63e8ca667fc9b4e8`，模块 SHA-256 `b724923269aa6b78709f867db32ee1e9e5d0e03232957f46d6dade1a57db1d9a`）及已发布 `FiniteLevyReflection` 的集合论语法和相对化语义；需将上述依赖先或同批纳入仓库，本批未修改任一旧模块。额外证明一般递归的有限段、ω 及 ω+1 与此前初始递归定义逐对象相同；这是连接兼容性，不重计 17.2 对象。
- 证明传递 M 的成员可用实际参数及成员关系公式定义，因此 M⊆Def(M)，而 Def(M) 每个元素为真实 M 子集，故传递。`ordinalF` 是真实的集合论公式，采用等价的有界性质“传递且每个元素传递”；对相对语义逐项展开，用真实传递性保证有界量词的全体候选，证明本层成员的公式判定 iff `ZFSet.IsOrdinal`。若当前层真实序数部分是 α，则此无参数公式定义其真实子集 α，使 α 实际进入下一层；未输入外部序数定义证书。后继层任意序数的成员亦为序数而都属于前一层，所以该序数是 α 的子集，最多新添 α。
- 定理对实际全超限递归归纳证明每层传递、与先前层的包含、同层 V 包含及真实序数部分恰为 α；极限处理真实层并与任一较低序数有更高且仍低于极限的后继。公开定理的最后一项为 `x ∈ constructible α ∧ x.IsOrdinal ↔ x ∈ α.toZFSet`，直接对应交 Ord = α，不只声称一侧包含。
- 固定源修订 `4f25fe002178b966890f268fec35143b02227e3d`，源章 SHA-256 与历史独立审核记录精确一致。不据此宣称 L 满足 ZFC、GCH、语义内部统一真谓词、相对一致性或习题完成；Lean 标准公理检查也不是 ZF 内公理独立性的元证明。
- 定向复现：`lake build MathLibrary.Logic.ConstructibleHierarchy`、`python3 verify_sources.py --index source-anchors/book-constructible-hierarchy/constructible-hierarchy.jsonl`（在 formalization 目录，依赖需已包含）。本批无共享聚合或旧文件编辑。
