# Cohen 偶奇分裂与乘积泛型：形式化来源

- [稳定锚文稿](../../source-anchors/book-cohen-product/01-cohen-product.md) 与 [独立来源索引](../../source-anchors/book-cohen-product/cohen-product.jsonl)。
- `MathLibrary.Logic.CohenProduct.cohen_even_odd_product` 对应《逻辑与集合论》21.3 第39行的独立未编号乘积结论；不重计此前第35–37行的稠密 Gδ 结果。实际证明有限部分函数条件与其二因子乘积的双射保序反映序、泛型序列偶奇位对形成乘积泛型滤子、重复序列对不形成乘积泛型滤子（若旧乘积族含实际稠密区分要求）。未找到 Mathlib 中直接对应的 Cohen 偶奇乘积定理。
- 使用第13批 `CohenReal` 的实际有限定义域 Bool 函数、有限图关系、实际稠密集与序列 Meets（验证树 3d91b301987da401676cd1af55c98e7e4f3fbc8f，Lean 文件 SHA-256 acdbdd544bbca5f37b0693f488b29cd673cd6fde2204604a4853e71af94e9874），需先或同批发布依赖。本批不改依赖。对有限域沿 $n\mapsto2n+k$ 取确切逆像定义 part，值取原域坐标值；反向用两个映射域的并形成 merge，按奇偶在实际半域取值。逐值证明 Holds 与偶、奇位置一一对应，完整证明 split 与 merge 互逆并保持加强的两个方向；`splitEquiv` 是真实 Equiv，其双射在锚定主定理中明确断言。没有假定该同构或相容性。
- `ProductGeneric` 明确由非空、向弱闭、有向和遇指定旧族每个实际稠密成员构成。两完整序列的成对有限片段分别取空域、向弱闭、在每个坐标用两个有限域的并和该完整序列限制，实际成为乘积滤子。`pullback_dense` 由双射和保序证明指定乘积稠密集的逆像实际稠密；若其逆像属于旧单条件族，则原序列 Meets 提供实际有限条件，分裂是偶奇子序列的有限部分函数，从而证明整个乘积滤子泛型。
- `Different` 要求存在共同坐标且两值相反。独立证明实际稠密：从两有限域的并之外任选新坐标，分别填 false、true 并保持原图，得共同加强。若重复同一完整序列的片段滤子与该要求交会，则同一坐标取互反位，矛盾。故结论对任意完整序列成立，特别是两个分别泛型但相同的序列。仅显式假设旧集合族提供逆像闭包、区分稠密集属于旧乘积族；原文传递模型可提供这些局部集合闭包，但本批不机械证明 M⊨ZFC、旧模型内同构存在、迫使扩张或独立性。
- 固定修订 7e4d45d1f65b872a74bcb72633b08b1decd0b132，源章 SHA 与此前独立审核冻结记录一致。复现：`lake build MathLibrary.Logic.CohenProduct`，`python3 verify_sources.py --index source-anchors/book-cohen-product/cohen-product.jsonl`（formalization 目录，依赖先入库）。本批无共享聚合或旧文件修改。
