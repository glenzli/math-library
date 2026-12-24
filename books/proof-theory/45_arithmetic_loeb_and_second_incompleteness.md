# 第四十五章　理论若证明“可证就真”，自己必须先证明什么

上一章只需外部一份实际的证明码和有限枚举，就能比较两句话。现在转向内部的推导：理论能不能证明，若某句在自己内部可证，那句就真？关键不是尺度有多强，而是“有一份证明”如何在算术里继续拼证明与反映证明编号。Löb 定理把这一点压到一个自指句上：对任意固定句子，只要这种内部反映能证明，原句已经能证明。

## 45.1 三条证明搬运规则要分清层次

沿用上一章的 $T$ 和标准算术证明谓词。以下只对算术句子记 $\Box A=\operatorname{Prov}_T(\ulcorner A\urcorner)$，所以 $\Box\Box A$ 的外层参数编码的是整个算术句子 $\Box A$。不把它直接读成 $A$ 原来的编号。

标准谓词有 Hilbert–Bernays–Löb 导出条件。固定任意句子 $A,B$，分别是：

1. 若 $T\vdash A$，则 $T\vdash\Box A$。
2. $T\vdash\Box(A\to B)\to(\Box A\to\Box B)$。
3. $T\vdash\Box A\to\Box\Box A$。

第一条是在理论外从实际证明得到内部断言的推理规则，不是 $T$ 内的 $A\to\Box A$。第二条在算术内部表达合并两段可核验的证明再用蕴涵消去。第三条在内部表达“可证性见证又能让这种可证性被证明”。这里把标准编码的内部证明搬运作为明确的算术化输入：第二条由可在 $\mathrm{PA}$ 中验算的原始递归证明拼接得到；第三条用形式化的 $\Sigma_1$ 完备性，即对固定 $\Sigma_1$ 句子 $\sigma$，$\mathrm{PA}$ 可证明 $\sigma\to\operatorname{Prov}_T(\ulcorner\sigma\urcorner)$。本章不把这些内部性质从“在标准编号上能验证证明”这一较弱条件直接推出，也不把它们赋给任意自定义谓词。

## 45.2 先找一个只对自己的可证性作回应的句子

**定理 45.1（算术中的 Löb 推理）。** 若 $T\vdash\Box A\to A$，则 $T\vdash A$。

**证明。** 用对角引理取句子 $L$，使 $T\vdash L\leftrightarrow(\Box L\to A)$。对其中正向蕴涵应用第一条，再用第二条，得
$$
T\vdash\Box L\to\Box(\Box L\to A).
$$
第二条用于 $\Box L,A$，给 $\Box(\Box L\to A)\to(\Box\Box L\to\Box A)$；第三条给 $\Box L\to\Box\Box L$。二者同前式合并，得到
$$
T\vdash\Box L\to\Box A.
$$
到这里尚未用到假设。现用 $T\vdash\Box A\to A$ 得 $T\vdash\Box L\to A$；由固定点的反向蕴涵，$T\vdash L$。对这份 $L$ 的实际证明应用第一条，得 $T\vdash\Box L$，从而 $T\vdash A$。$\square$

若 $T$ 本来就证明 $A$，当然也能证明 $\Box A\to A$。所以对一条固定句子，理论内部可证的反映断言与原句的可证性等价；不能据此读出 $T$ 对所有句子的全局可靠性。

## 45.3 把刚才未用假设的部分再次装进方框

由上一证明无条件可得 $T\vdash\Box L\to\Box A$。因此在 $T$ 的命题推理中，若暂取 $\Box A\to A$，即可推出 $\Box L\to A$ 再推出 $L$，故
$$
T\vdash(\Box A\to A)\to L.
$$
第一、第二条把这条已经完成的整体证明装入方框并施用于假设的方框，从而 $T\vdash\Box(\Box A\to A)\to\Box L$。同 $\Box L\to\Box A$ 合成有
$$
T\vdash\Box(\Box A\to A)\to\Box A.
$$
这就是第三十六章 Löb 公理的算术实例。这里得到的是 $T$ 内的一条公式，而 45.2 是理论外一条从可证性到可证性的规则；证明这两个版本时，都不能对一条还未解除的临时假设套用第一条。参见 [Löb (1955) 的原始工作](https://doi.org/10.2307/2266895)。

## 45.4 为什么一致性断言比排查已知有限证明更难

令 $\bot$ 为固定矛盾句 $0=1$，并记 $\operatorname{Con}(T)=\neg\Box\bot$。在标准自然数中它表示没有该矛盾的实际有限证明。若一致的 $T$ 能证明 $\operatorname{Con}(T)$，就证明了 $\Box\bot\to\bot$，再应用 Löb 推理可得 $T\vdash\bot$，与一致性矛盾。这是相对于本章标准证明谓词与导出条件的第二不完备定理。

特别地，$T+\neg\operatorname{Con}(T)$ 是一致的：若该扩张推出矛盾，演绎定理和经典命题推理会让 $T$ 证明 $\operatorname{Con}(T)$。由一阶完备性，它有模型。在这样的模型中，$\Box\bot$ 有见证，但对每个标准 $n$，实际证明检查都拒绝 $n$ 作为矛盾证明，$\mathrm{PA}$ 从而证明
$$
\neg\operatorname{Prf}_T(\bar n,\ulcorner\bot\urcorner).
$$
故模型里的见证不可能是任何 $\bar n$ 所指的元素。这既没有制造一份实际有限反证，也没有否定每个标准候选都可核对这一事实。它说明的是，理论并没有把“任意标准码可逐项拒绝”变成一条否定所有内部候选的定理。

## 45.5 练习

<div data-mb-exercise="ch45-ex01">

**45.1** 给出 45.2 推导 $T\vdash\Box L\to\Box A$ 的三个桥接式，标明各用哪条导出条件。该步骤是否已经要求 $T\vdash\Box A\to A$？

</div>

<div data-mb-exercise="ch45-ex02">

**45.2** 若 $T\vdash A$，为什么 $T\vdash\Box A\to A$ 并不难？结合 Löb 定理，给出 $T$ 何时能证明 $\Box A\to A$ 的充要条件，并区分它与“若有标准证明则 $A$ 真”。

</div>

<div data-mb-exercise="ch45-ex03">

**45.3** 设 $G$ 是上一章的 Gödel 句，满足 $T\vdash G\leftrightarrow\neg\Box G$。证明在本章导出条件下，$T\vdash G\leftrightarrow\operatorname{Con}(T)$。

</div>

<div data-mb-exercise="ch45-ex04">

**45.4** 从一致性出发解释 $T+\neg\operatorname{Con}(T)$ 为什么有模型，但其“矛盾证明”见证不是任何标准证明编号。指出分别需要演绎定理、完备性与标准实例检查的哪一步。

</div>

<div data-mb-exercise="ch45-ex05">

**45.5** 用上一章的 Rosser 句 $R$ 给出一组句子，使 $\Box(R\lor\neg R)$ 在标准自然数中成立，而 $\Box R\lor\Box\neg R$ 在标准自然数中不成立。这个标准模型计算为什么不能直接用来判断任意一致理论 $T$ 会不会证明相应的蕴涵？

</div>
