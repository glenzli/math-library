# 一阶量词规则、自由变元和语义可靠性：形式化来源

- [稳定锚文稿](../../source-anchors/book-quantifier-deduction/01-quantifier-deduction.md) 与 [独立来源索引](../../source-anchors/book-quantifier-deduction/quantifier-deduction.jsonl)。
- `MathLibrary.Logic.QuantifierDeduction` 完整覆盖《逻辑与集合论》第七章引理 7.8 与定理 7.9；两个源对象、两个锚定声明。使用任意 Mathlib 一阶 `Language` 和其实际 `Structure` 与 `Term`；具名公式为相应的有限公式树，实际等号、关系求值、⊥、∧、∨、→ 及具名全称、存在构造。这里不是重复 Mathlib 已有项替换与求值定理；直接复用它们来证明特定具名标签自然演绎系统。
- `realize_agree`：实际 `FV` 递归规则、赋值一致性在项中的归纳，两原子形式的语义、命题连接词及任意候选对象同时更新两份赋值的归纳。该定理对任何存在的赋值成立，因而覆盖原文的非空结构条件。并不要求赋值在其他变元上相同。
- `FreeFor` 逐项检查无捕获代入；`subst` 使用真实项替换及具名绑定规则，明确证明不存在自由目标出现时公式的语法不变。私有求值引理证明先在原赋值下读取项值再更新目标变元的语义（支持四条量词规则，不另计新的源对象）。
- `Tree` 继承前章命题规则并新增四条精确量词规则，开放标签用集合索引。复用前章 `NaturalDeduction.LabelProfile` 的全部叶与解除记号、合并及相容性定义（已释放结果 tree `66fed001fcd38fc539f21186fd23cf746dc8b794`，模块 SHA-256 `e3c587d7cb6e1a732849b1908aaf9bcb10a6e651c57285a1a4ebe4c403645d10`，在固定 HEAD 中已包含且未修改）。`Tree.Legal` 真实检查标号全树至多解除一次、仅出现在指定前提支路并允许空解除。全称引入检查实际开放标签式中的自由出现；存在消去条件精确包含不同名字、无捕获、左支存在结论、右支去除见证标签之后的开放假设、最终结论自由出现限制；没有加左支其余开放假设的新变元限制。其他标签即使同公式也保持未解除。
- `deduction_sound` 在任意非空同签名结构、合法树、真实开放标签均属于许可假设表和该表在任意赋值下全真时证明根结论真。内部证明对所有赋值归纳，按实际开放标签合并和解除，四条量词规则使用已证替换及自由变元一致性；存在消去先在原赋值取左支实际见证，再更新右支赋值与最终结论，不假设左支开放假设在更新后仍真。空或含未使用项的许可表都被覆盖。内部归纳实际上对开放标签正确而卫生未检查的较宽类树成立；公开定理仍要求合法树。
- 固定教材修订 `a99e7bc2e3f528851348342fc0d1f2149416eae6`，章文件 SHA-256 与独立审核记录一致。只计 7.8 和 7.9，不宣称前章替换引理、其他编号或习题的新形式化覆盖，也不宣称完整性或一般模型论全部证明。
- 定向复现：`lake build MathLibrary.Logic.QuantifierDeduction`；`python3 verify_sources.py --index source-anchors/book-quantifier-deduction/quantifier-deduction.jsonl`（在 formalization 目录，前章 NaturalDeduction 模块已提交）。本批不改旧模块、共享入口或共享来源索引。
