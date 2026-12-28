# 第一不可数初始序数中具体的闭无界集及其交

- [同书独立补充锚页（非教材新增章节）](../../source-anchors/book-logic-and-set-theory/appendix-h-ordinal-multiple-clubs.md)、[精确原题来源索引](../../source-anchors/book-logic-and-set-theory/ordinal-multiple-clubs.jsonl)。真第19章练习19.2、19.3，固定源 dea445f3a2bc0b0ee7af880891724509c0231dc1；章 SHA256 83f98691513da3b33968b29b643499f8e0a206c0e59615ee9fc3b3528b9e6d50、五题独审冻结答案聚合 SHA256 05b91b76ac1a253624bd134966a311d080d86fa7a36ed676dbe975f58a1dbb72 精确匹配。题面50–54、56–60行；固定配对答案1030–1034、1036–1040行。未读取或改动活动共享答案。
- 直接复用已发布 ClubStationary 真 Club/diagonal（固定 HEAD bda8991d8c2259f6c57c27e07300d730ae1b01b6 依赖逐字节相符），不重复19.2/19.3一般定理。Mathlib 真 Ordinal.card_add/card_mul、Cardinal.add_lt_of_lt/mul_lt_of_lt、Ordinal.iSup_mul_natCast、正常乘法的右变量 map_sSup 直接复用；未发现本教材两道具体配对结论的直接现成结果。
- 19.2：实际 C_n 的域内、非零极限、阈值三个条件全部保留。显式 max(β,ω·n)+ω 采用真实序数基数等式与严格界证明无界且非零极限；非零极限点真实截集非空，取成员继承阈值，闭性完成。真实普通交为域内不小于 ω·ω=ω² 的非零极限，证明两方向且直接用实际自然数指标乘法上确界。所有真实严格尾段 T_i 亦为 club；普通交空（若 x 属交，取 i=x 矛盾）且对角交恰为整个 Iio(ω1)，包括零。
- 19.3：真实 C 为 Iio(ω1) 上乘法 ω·ξ 的像。实际序数乘积的基数低于 ℵ1，且 ξ≤ω·ξ，故域内 succ(β) 给无界见证。任真实非零极限点 δ，实际指标集 I={ξ<ω1:ω·ξ<δ} 含0且上界δ，η=sSup I≤δ<ω1；实际映射 I 的像双向等于 C∩Iio δ；严格使用 Mathlib 正序数左乘的右变量正常连续性 map_sSup 得 ω·η=sSup(C∩Iio δ)=δ。恢复真实域内指标，证闭性，没有把闭性或指标存在作输入。
- 仅两个完整真实配对习题和两个锚主声明。19.1 的共尾性公式主要已有 Mathlib 对应，本批不重复；已发布19.4、19.5不重计。外部经典集合论/序数真数学，不声称内部 L 或无选择 ZF。新工件独立，不改旧锚、共享聚合或受限章节。
- 复现：formalization 中 `lake build MathLibrary.Logic.OrdinalMultipleClubs`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/ordinal-multiple-clubs.jsonl`。
