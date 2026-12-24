# 第三十一章　置换的移位洗牌、切口与自对偶

把两副各自编号的牌叠成一副之前，先给第二副牌的号码整体加上一个偏移量，才能分清每张牌出自哪里。洗牌后如果从中间切开，左半叠还要重新编号，才能和原来较小的牌堆放在同一个代数里。这样定义乘法与余乘后，二者的相容性不是靠巧合：一次切口恰会在两份原牌序中各留下一个前缀。

## 31.1 用独立编号合并，用相对大小切开

对任一互异数字组成的词 $w$，记 $\operatorname{st}(w)$ 为其**标准化**：将最小者换为 $1$、次小者换为 $2$，依此类推，位置不动。例如 $\operatorname{st}(728)=213$，空词标准化仍为空。标准化不改变两个位置间的大小比较，因而先标准化整体再取连续子词、最后再标准化，和直接标准化原子词结果相同。

在域 $k$ 上取分次空间 $\mathcal P=\bigoplus_{n\ge0}kS_n$，写 $\mathbf F_\sigma$ 为置换 $\sigma$ 对应的基向量；这里每一阶的乘法**不是**群代数的置换复合。$S_0$ 只有空置换，取其基向量为 $1$。

对 $\sigma\in S_p,\tau\in S_q$，把 $\tau$ 中每个数字加 $p$，得到 $\tau[p]$。令

$$
\mathbf F_\sigma\,\mathbf F_\tau
=\sum_{\rho\in \sigma\amalg \tau[p]}\mathbf F_\rho,
\qquad
\Delta\mathbf F_\rho
=\sum_{i=0}^n
\mathbf F_{\operatorname{st}(\rho_1\cdots \rho_i)}
\otimes
\mathbf F_{\operatorname{st}(\rho_{i+1}\cdots\rho_n)}
\quad(\rho\in S_n).
$$

这里 $\amalg$ 在保持各自内部顺序的条件下选交错位置。两套字母值互不重合，因此每个得到的长词恰有一种来源位置标签。余单位在空置换取一，其余取零。例：$\mathbf F_{21}\mathbf F_1=\mathbf F_{213}+\mathbf F_{231}+\mathbf F_{321}$；乘法把单字母移到 $3$，不是把另一个 $1$ 塞进旧词。

## 31.2 为什么切口与交错相容

**定理 31.1（置换 Hopf 代数）。** 上面的乘法与余乘给出连通分次 Hopf 代数，称为 Malvenuto–Reutenauer 置换 Hopf 代数。这个基也常用来描述 FQSym。

**证明。** 对三份置换作乘法时，不论先合并哪两份，各份字母最终都在同一组互不重叠的连续值域中。结果都是保持三份内部顺序的所有交错；任何一次两阶段交错可以唯一复原为一次三来源交错，故乘法结合，空词给单位。余乘的两种迭代都是选两个切口（可重合）切成三段，并在每一段内独立标准化；由标准化保留相对次序，余乘余结合。

要证相容，固定 $\sigma,\tau$，再取一份交错结果和它的一处切口。设前半含 $\sigma$ 的 $i$ 个字母、含 $\tau[p]$ 的 $j$ 个字母；它们必分别是两个原词的前缀，后半则是两个后缀。标准化前半时，来自 $\sigma$ 的字母仍全部小于来自 $\tau[p]$ 的字母，所以得到「标准化的 $\sigma$ 前缀」与「加了偏移量 $i$ 的标准化 $\tau$ 前缀」的移位洗牌。后半同理，偏移量为 $p-i$。反过来，给两个原词各选一处切口，随后给两段分别选交错，能把标准化换回原字母，唯一拼成全词及其切口。这逐项证明 $\Delta(\mathbf F_\sigma\mathbf F_\tau)=\Delta(\mathbf F_\sigma)\Delta(\mathbf F_\tau)$，张量中的乘法逐分量取。空词和置空一段保证余单位、单位相容，连通分次性再由[第四章](04_connected_graded_antipodes_and_duals.md)给出反极。

和普通洗牌不同，这个移位依赖哪一个因子先放在低值域。因此交换因子不必得到相同结果。余乘也未必余交换：截取词的前后和反过来截取，标准化后可能保留的是不同的次序。

## 31.3 取逆置换，恰好把值域过滤变成位置切口

定义双线性配对

$$
\langle\mathbf F_\sigma,\mathbf F_\rho\rangle
=\begin{cases}1,&\rho=\sigma^{-1},\\0,&\text{其他情况}.\end{cases}
$$

不同次数配零，张量上取两项配对的乘积。每一阶的配对矩阵是一个置换矩阵，所以非退化。

**定理 31.2（分次自对偶）。** 此配对使乘法与余乘互为伴随，即
$$
\langle uv,w\rangle=\langle u\otimes v,\Delta w\rangle.
$$
以这个配对识别后，$\mathcal P$ 与它的分次对偶为同构的 Hopf 代数。

**证明。** 对次数 $p,q,p+q$ 的三个基元看配对。左边为一，当且仅当 $\rho^{-1}$ 限制到数字 $1,\ldots,p$ 的子序列等于 $\sigma$，而限制到剩余数字再减去 $p$ 的子序列等于 $\tau$。在词 $\rho^{-1}$ 中，数字是词 $\rho$ 中的位置，阅读顺序是 $\rho$ 对应值从小到大。故过滤得到的首份子序列，恰列出 $\rho$ 前 $p$ 个位置按其中值的相对大小排序后的次序，这就是 $\operatorname{st}(\rho_1\cdots\rho_p)^{-1}$。后份同理。于是条件等价于对 $\Delta\mathbf F_\rho$ 的 $p$ 处切口，两项配对各为一；其余切口次数不符，配对为零。这证毕所列伴随式。

配对本身对称，因为 $\rho=\sigma^{-1}$ 等价于 $\sigma=\rho^{-1}$。因此交换两边也给出余乘与对偶乘法的另一伴随式；单位余单位由空词匹配，反极由卷积逆唯一性匹配。这里最要紧的是逆置换；若只让同名词配对，低值过滤和前缀切口通常没有对应关系。

## 练习

<div data-mb-exercise="ch31-ex01">

计算 $\mathbf F_{21}\mathbf F_1$ 与 $\mathbf F_1\mathbf F_{21}$，比较二者；再写出 $\Delta\mathbf F_{231}$，判断它是否在交换张量分量后不变。

</div>

<div data-mb-exercise="ch31-ex02">

展开 $\mathbf F_1^3$，说明各置换出现次数。用余乘直接算 $\Delta(\mathbf F_1^2)$，指出在特征二时哪一项消失。

</div>

<div data-mb-exercise="ch31-ex03">

确定二次齐次分量中的全体本原元，即满足 $\Delta v=1\otimes v+v\otimes1$ 的 $v$。答案在特征二时怎样写？

</div>

<div data-mb-exercise="ch31-ex04">

取 $u=\mathbf F_{21}$、$v=\mathbf F_1$、$w=\mathbf F_{312}$。分别按乘法和按余乘算 $\langle uv,w\rangle$ 与 $\langle u\otimes v,\Delta w\rangle$。若改用同名词配对，两边是否仍相同？

</div>

<div data-mb-exercise="ch31-ex05">

计算 $\Delta(\mathbf F_{12}\mathbf F_1)$ 中左右次数分别为 $(1,2)$ 的部分。再从两个原词各选切口，直接算出同样的系数为何有一项出现两次。

</div>
