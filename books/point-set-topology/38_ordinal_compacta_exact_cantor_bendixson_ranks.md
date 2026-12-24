# 第三十八章　序数紧空间把导集的每一层变成可计算的位置

上一章证明第二可数空间的闭集在超限删点中必于某一可数阶段稳定。但可数并不意味着有固定的有限上界：可以设计闭空间恰好要经过许多后继层，甚至必须在极限序数阶段取交才留下最后一点。本章返回序数的序拓扑，用 Cantor 标准形的最后一个指数给每一点标上精确删除时刻，从而为每个可数的后继高度构造一个紧度量散射空间。

## 38.1　从序数乘法读出一批稀疏的层

沿用第三十一章带序拓扑的序数闭段。这里使用标准序数算术的外部输入：每个非零序数 $\xi$ 有唯一的 Cantor 标准形
$$
\xi=\omega^{\beta_1}k_1+\cdots+\omega^{\beta_s}k_s,\qquad
\beta_1>\cdots>\beta_s,\qquad 1\leq k_i<\omega.
\tag{38.1}
$$
所有加法和乘法均为序数运算，不能任意交换。该表示可以通过依次减去最高幂和它有限倍数的初始段得到（指数严格下降，故不会出现无限严格下降的指数链）；这里只用其唯一性及序数算术的基本恒等式。记 $\ell(\xi)=\beta_s$ 为最后一个指数；另将零单独处理。

对非零序数，$\ell(\xi)=0$ 当且仅当 $\xi$ 为后继序数；若 $\ell(\xi)>0$，则最后的正次幂部分没有直接前驱，整个序数是极限序数。更一般，给定序数 $\gamma$，有
$$
\ell(\xi)\geq\gamma
\quad\Longleftrightarrow\quad
\xi=\omega^\gamma\delta\text{ 对某个 }\delta>0 .
\tag{38.2}
$$
验证方法是对每个指数 $\beta_i\geq\gamma$ 写 $\beta_i=\gamma+\nu_i$（取序数在前 $\gamma$ 段之后的序型 $\nu_i$）。再由 $\omega^{\gamma+\nu}=\omega^\gamma\omega^\nu$ 和左乘法对右侧加法的分配律，把公共左因子提出，得到右边。反向展开 $\delta$ 的 Cantor 标准形，由指数 $\gamma+\nu_i$ 均至少为 $\gamma$ 且仍严格下降，即恢复左边。这里分配的是左因子 $\omega^\gamma$，不是随便将序数因子换到右边。

## 38.2　$\omega^\gamma$ 层在导集中怎样被再次稀疏化

令 $\alpha$ 为可数序数，并取
$$
K_\alpha=[0,\omega^\alpha] .
\tag{38.3}
$$
该区间为紧 Hausdorff（命题 31.1）。并且 $\omega^\alpha$ 仍可数：对可数指数作超限归纳，后继情形的 $\omega^{\beta+1}=\omega^\beta\cdot\omega$ 是可数个可数段的拼接；极限情形由前面可数多份指数幂的上确界得到，因此仍可数。所以 $K_\alpha$ 的端点区间构成可数基，结合紧 Hausdorff 的正规性与 Urysohn 度量化定理，$K_\alpha$ 为紧度量空间。

**命题 38.1（正左倍数的子空间顺序）。** 对 $\gamma\leq\alpha$，令 $\nu$ 满足 $\gamma+\nu=\alpha$。则映射
$$
\delta\longmapsto\omega^\gamma\delta,\qquad
1\leq\delta\leq\omega^\nu
\tag{38.4}
$$
给从闭段 $[1,\omega^\nu]$ 到 $K_\alpha$ 的对应正左倍数子集的一份同胚，此像为闭集。在该像的相对拓扑里，非孤立点恰对应非零极限倍数指标 $\delta$。

**证明。** 左乘固定非零序数在右变量上严格递增，且在非零极限点 $\lambda$ 处满足 $\omega^\gamma\lambda=\sup_{\delta<\lambda}\omega^\gamma\delta$（序数乘法的递归定义）。因此映射在顺序拓扑中连续：在后继指标和最小指标处点孤立；在其他极限指标处，任一像点的左尾邻域可通过上确界关系向下找到某个已进入该邻域的指标，从而将足够晚的源尾邻域送入它。严格递增给单射。因源闭段紧、目标 Hausdorff，故是到闭像的同胚，且最末的像是 $\omega^\gamma\omega^\nu=\omega^\alpha$。右变量严格递增还保证更大的指标不可能仍在目标闭段内。源上最小指标一与各后继指标孤立，所有其他非零极限指标是非孤立点，由同胚转成结论。证毕。

## 38.3　精确计算每个导集与删除高度

**定理 38.1（序数闭区间的 Cantor–Bendixson 高度）。** 当 $0<\gamma\leq\alpha$ 时，
$$
K_\alpha^{(\gamma)}
=\{\xi:0<\xi\leq\omega^\alpha,\ \ell(\xi)\geq\gamma\}
=\{\omega^\gamma\delta:0<\omega^\gamma\delta\leq\omega^\alpha\}.
\tag{38.5}
$$
特别地，$K_\alpha^{(\alpha)}=\{\omega^\alpha\}$ 当 $\alpha>0$；下一阶段为空。定义高度为首次导集为空的序数，则 $K_\alpha$ 的高度为 $\alpha+1$（$\alpha=0$ 时闭段 $[0,1]$ 两点均孤立，导集一次即空）。

**证明。** 第一次删去的恰是零及所有后继序数，余下非零极限序数按 (38.1) 正是最后指数至少一的序数，故 $\gamma=1$ 成立。设 $\gamma\geq1$ 且 (38.5) 在该阶段成立。按命题 38.1，导集是正左倍数指标中非零极限指标的像。这些指标可且只可写成 $\delta=\omega\eta$、$\eta>0$，是 (38.2) 的 $\gamma=1$ 情形。故下一次导集恰为 $\omega^\gamma(\omega\eta)=\omega^{\gamma+1}\eta$ 对仍在原闭段内的那些点，这给后继归纳。若 $\lambda\leq\alpha$ 为非零极限序数，根据 (37.1) 取此前所有导集之交；存在条件 $\ell(\xi)\geq\gamma$ 对每个 $\gamma<\lambda$ 成立等价于 $\ell(\xi)\geq\lambda$，故极限阶段也成立。由超限归纳得到 (38.5)。（若 $\alpha=0$，无正阶段需归纳。）取 $\gamma=\alpha$ 时，正左倍数闭段里只余 $\omega^\alpha\cdot1$，一个点的导集为空。所有此前阶段仍含该点，因此首次空的高度恰如所述。证毕。

于是任意可数序数 $\alpha$ 都能给高度 $\alpha+1$ 的紧可度量散射空间。特别地，$K_1=[0,\omega]$ 高度二；$K_2=[0,\omega^2]$ 的第一导集含一串正的 $\omega$ 倍及其上限 $\omega^2$，第二导集只剩 $\omega^2$，第三为空。再比如
$$
K_\omega^{(n)}=\{\xi:0<\xi\leq\omega^\omega,\ \ell(\xi)\geq n\}
\quad(n\geq1),\qquad
K_\omega^{(\omega)}=\{\omega^\omega\}.
$$
每个有限阶段还有点未删尽，而取完所有有限阶段的交以后仍得再删一次，才到首次空的 $\omega+1$。这里跨过极限阶段的操作不是任选某个足够大的有限阶数。

由同一公式，也能在给定闭段内直接看出某一点的删除排名。若 $\xi>0$ 的最后指数为 $\beta$，则它留到第 $\beta$ 个导集，在第 $\beta+1$ 个导集中消失。零则在第一次删除时消失。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01" data-mb-answer="ch38-ex01-answer">

**练习 38.1（两列序数之间的导集）。** 对 $K_2=[0,\omega^2]$，把前三次导集明确列出，并求高度。

</div>

<div data-mb-exercise="ch38-ex02" data-mb-answer="ch38-ex02-answer">

**练习 38.2（最后一项比最高一项重要）。** 点 $\xi=\omega^3\cdot2+\omega^2\cdot4+\omega\cdot7$ 在 $K_4=[0,\omega^4]$ 中第几次删除时消失？它与 $\eta=\omega^3\cdot2$ 的删除排名有何不同？

</div>

<div data-mb-exercise="ch38-ex03" data-mb-answer="ch38-ex03-answer">

**练习 38.3（需要跨过所有有限层的闭区间）。** 证明 $K_\omega$ 的每个有限导集非空，但在第 $\omega$ 个导集恰只剩一个点。求首次空的阶段并说明为何它不可用某个有限整数表示。

</div>

<div data-mb-exercise="ch38-ex04" data-mb-answer="ch38-ex04-answer">

**练习 38.4（正左倍数的序数算术）。** 在 $[0,\omega^3]$ 中分别求点 $\omega^2+\omega\cdot3+5$、$\omega^2+\omega\cdot3$ 是否属于正的左 $\omega$ 倍数集合；第二个是否也是正的左 $\omega^2$ 倍数？写出能找到的商。

</div>

<div data-mb-exercise="ch38-ex05" data-mb-answer="ch38-ex05-answer">

**练习 38.5（任意可数高度的实现范围）。** 对任意可数 $\alpha$，说明 $K_\alpha$ 何以为紧度量空间且散射，并求其第一次稳定的阶段。为什么本构造不应从可数 $\alpha$ 直接推到不可数 $\alpha$ 仍宣布第二可数？

</div>
