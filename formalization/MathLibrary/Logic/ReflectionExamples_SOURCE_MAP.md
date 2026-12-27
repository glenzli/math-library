# 有界绝对性、见证秩与反射：具体配对题来源

- [实际书域16稳定锚](../../source-anchors/book-logic-and-set-theory/16-reflection-examples.md)，[独立固定源索引](../../source-anchors/book-logic-and-set-theory/reflection-examples.jsonl)。
- 固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1；第16章 SHA256 15212d998e9df79c76bdeaf8a15b1ebec2548cc033cf5c9e1ccfdbf923039fd9、五题配对答案聚合 SHA256 066cea97ccd3ed1063bfec3149de309ac86deee60fe0af06df37f7bfb91a1465，均与严格独立审核固定字节相同。仅固定 Git 配对原文，不读取活动共享答案。
- 直接复用 BoundedAbsoluteness (tree d0cc0340c2ecd39c1a7673ec422f660953dd93fb) 的实际有界语法/自由变量/真实相对语义及绝对性；FiniteLevyReflection (2978ffe99a05a139464eec10d8da85c76dcfe81a) 真实带上下文有限语法、真实赋值/实现、递归 WitnessTransfer、witnessRanks/leastRank。Mathlib 真 ZFSet 成员、幂集、秩和 vonNeumann 层、Ordinal 的 succ-limit 和序数表示、自然数及有限最大下标直接复用；未发现这一自定义源公式结构上的相应教材具体配对题。不重计既有一般绝对性/反射。
- 16.1：实际有界语法三自由变量索引与真实两参数，逐实现等价于实际包含及M内检查；自由变量表合法，根据已证传递绝对性。真实 M={x,y}、x={{空}}、y=空，唯一实际 x 成员 a 不在 M，证明非传递且环境假、相对空真。
- 16.2：两自由变量、两绑定量词的实际有限语法 z 是 x 的幂集，其真正环境实现 iff 全部真实 y 的相应成员/包含条件。实际唯一真幂集由外延性，秩恰为 x 秩的后继；若 x 属 Vβ，见证进入 V_(β+1)，β为非零极限则早已在 Vβ；真实 β=1 空集反例，任何环境见证都不能在 V1。
- 16.3：真实异上下文有限公式表的 AllSubformulas递归要求根及子式按真实自由变量长度在表。两个单独的偶奇子序列与全体上确界相等；在任一单调且反射给定子公式表的子序列，有限参数层选有限最大下标。按公式结构证明上确界反射：存在式环境真时由旧层反射和其内层子式反射得到真实环境见证在旧层，然后进入上确界，内层使用归纳双向。偶子序列只需 A 反射，奇子序列只需 B，不偷加交叉假设。
- 16.4：实际有限语法用传递及其成员传递辨识序数，用非空无最大成员辨识极限，用无更小的此类成员辨识最小非零极限。逐实际环境实现对应数学候选谓词；真实 ω 唯一，因为所有更小序数为自然数且零/后继均不符合。真实 rank ω=ω；实际公式 witnessRanks 精确为单点 {ω}，直接计算 leastRank=ω。Vω 不容纳见证，真实可用层 iff succ ω≤β，最小秩必须取后继才可保证包含真实见证。
- 16.5：具体原始否定/存在/否定等式真实语法，实际 V1={空}、a=空合法。环境实际不同于空的单点使公式假，V1 无这样的元素使其真。真正递归 WitnessTransfer 在否定内检验存在子式，V1 不满足；任何参数合法层满足条件则获得真相异见证，限制否定式也假。
- 5 个完整配对习题 / 8 锚定声明，外部 Lean 数学语义真实而非编码整个内部 ZF 公理系统。实际书域唯一16页，未修改旧批或共享聚合。复现：formalization 内 lake build MathLibrary.Logic.ReflectionExamples；python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/reflection-examples.jsonl。
