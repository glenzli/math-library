# 命题真值表、对偶行数及具体单规则推导：来源

- [实际书域03锚](../../source-anchors/book-logic-and-set-theory/03-propositional-examples.md)、[独立固定源索引](../../source-anchors/book-logic-and-set-theory/propositional-examples.jsonl)。
- 固定 rev dea445f3a2bc0b0ee7af880891724509c0231dc1；真实第03章 SHA256 2c16372fee47f4093e8a6e5a52761b4c9026c9e67d70306702b119f128e75eb6，全五配对答案聚合 SHA256 f6ecde6157edaaff69e2b98c85f9abad10aada5c231ad079086a1bca50b703fa，精确匹配独立严格审核冻结记录。只读固定 Git 配对原文，不读取活动共享答案。
- 直接复用已独立冻结 PropositionalTruth (tree 6f74afe939cad1f2d5b906da072fab7164e70b1f) 的真实 Formula 语法、eval、vars、实际表支持/行数/扩展、真实 dual 语法与语义、真实 LineProof/Step/Entails 及 lineproof_sound。Mathlib finite Bool、Fintype.card、子类型补集基数和实际等价计数直接复用。未发现这些具体教材配对结果已有组合，既有一般真值表、一般对偶性和可靠性不重复计数。
- 3.1：实际两个公式语法外层 impl、真实字母支持二/零。真实 row 类型基数4/1，证明任意实际赋值及真实有限支持行的 F 值等价两位相等，实际四行恰1,0,0,1，G 空行假。原公式真实可满足、重言/非重言性逐确切赋值和真假判断。
- 3.2：实际语法的 Bool 语义在任意赋值上证明正向重言；逆向为假恰单独 (1,0,0) 三位约束。实际该赋值证非重言，不需要额外假设。
- 3.3：实际目标 (p∧¬q)∧r 和原式逐真实 eval 化简得等价，真实语法谓词 NegLiteralForm 保证只有原子上的否定，实际 p=q=0,r=1 令原式假、替代式真。
- 3.4：按真实无蕴含语法递归证 dual 保持支持，实际 flipRow 是逐位反的对合；已证对偶 eval 与有限支持语义处理真实补全域外差异，得表值=反原公式在反转行的值。真实实际 trueDualEquiv 对 dual 真行和 A 假行子类型建立双向等价，明确证明两个映射真值条件、左右逆。Mathlib 子类型补集基数和真实表行数给精确 2^n−m，空支持即1−m。实际源实例 XNOR 与 XOR 是准确的 dual 语法，两实际有限支持真行基数都为2（内核 decide），真实赋值下不同。
- 3.5：实际 Γ 通过真实五个 LineProof.snoc 逐前提/肯定前件得到实际序列至 r；真实全真赋值使 Γ 真、¬p 假，调用此前真 LineProof 可靠性排除任一以 ¬p 结尾的实际推导。Δ 的假前提使实际 Entails Δ r 真；实际 LineProof 归纳证明从它出发每行皆 bot，因为 MP 要求之前有真实 impl 语法节点，与归纳 bot 不同，故不能结尾 r。
- 五完整实际配对结果 / 五锚定声明，逐声明实际公理子集核验，既有一般结果不重复计数；纯命题逻辑，不触模型论或共享聚合。实际书域03唯一页。复现 lake build MathLibrary.Logic.PropositionalExamples；python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/propositional-examples.jsonl。
