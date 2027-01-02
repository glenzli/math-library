# 第三十八章　序数紧空间的 Cantor–Bendixson 导集与高度

上一章证明第二可数空间的闭集在超限删点中必于某一可数阶段稳定。可数稳定阶段并无统一的有限上界。序数紧空间的导集迭代可以在无限的可数阶段达到稳定。本章利用序数的序拓扑与 Cantor 标准形的末项指数，计算各点的删除阶段，并构造具有任意非零可数后继高度的紧度量散射空间。

## 38.1　Cantor 标准形与正左倍数判据

沿用第三十一章带序拓扑的序数闭段。这里引用标准序数算术：每个非零序数 $\xi$ 有唯一的 Cantor 标准形
$$
\xi=\omega^{\beta_1}k_1+\cdots+\omega^{\beta_s}k_s,\qquad
\beta_1>\cdots>\beta_s,\qquad 1\leq k_i<\omega.
\tag{38.1}
$$
所有加法和乘法均为序数运算，不满足一般交换律。该表示可依次提取最高幂的有限倍数前段得到（指数严格下降，故不会出现无限严格下降的指数链）；以下把 Cantor 标准形的存在唯一性及相关序数运算恒等式作为标准前置结论，不在本章证明其一般形式。记 $\ell(\xi)=\beta_s$ 为最后一个指数；零单独讨论。

对非零序数，$\ell(\xi)=0$ 当且仅当 $\xi$ 为后继序数；若 $\ell(\xi)>0$，则最后的正次幂部分没有直接前驱，所得序数为极限序数。更一般，给定序数 $\gamma$，有
$$
\ell(\xi)\geq\gamma
\quad\Longleftrightarrow\quad
\xi=\omega^\gamma\delta\text{ 对某个 }\delta>0 .
\tag{38.2}
$$
证明时对每个指数 $\beta_i\geq\gamma$ 写 $\beta_i=\gamma+\nu_i$（因 $\gamma\leq\beta_i$，将 $\beta_i$ 分解为其初始段 $\gamma$ 与余段，余段序型即 $\nu_i$；左加固定序数在右变量上严格递增，保证所取 $\nu_i$ 也严格递减）。再由 $\omega^{\gamma+\nu}=\omega^\gamma\omega^\nu$ 和左乘法对右侧加法的分配律，提取公共左因子，得到右边。反向展开 $\delta$ 的 Cantor 标准形，由指数 $\gamma+\nu_i$ 均至少为 $\gamma$ 且仍严格下降，得到左侧条件。这里使用左乘法的右分配律，公共因子为 $\omega^\gamma$，不能交换序数乘法的两个因子。

## 38.2　$\omega^\gamma$ 的正左倍数子空间

令 $\alpha$ 为可数序数，并取
$$
K_\alpha=[0,\omega^\alpha] .
\tag{38.3}
$$
该区间为紧 Hausdorff（命题 31.1）。并且 $\omega^\alpha$ 仍可数：对可数指数作超限归纳，后继情形的 $\omega^{\beta+1}=\omega^\beta\cdot\omega$ 是可数个可数序数区间的序和；极限情形由此前可数个指数幂的上确界得到，因此仍可数。故 $K_\alpha$ 的所有序开区间和端点开射线构成可数基；紧 Hausdorff 空间为正则 $T_1$ 空间，应用第十章 Urysohn 度量化定理，$K_\alpha$ 为紧度量空间。

**命题 38.1（正左倍数的子空间顺序）。** 对 $\gamma\leq\alpha$，令 $\nu$ 满足 $\gamma+\nu=\alpha$。则映射
$$
\delta\longmapsto\omega^\gamma\delta,\qquad
1\leq\delta\leq\omega^\nu
\tag{38.4}
$$
给出从闭区间 $[1,\omega^\nu]$ 到 $K_\alpha$ 的对应正左倍数子集的同胚，此像为闭集。在该像的相对拓扑里，非孤立点恰对应非零极限倍数指标 $\delta$。

**证明。** 左乘固定非零序数在右变量上严格递增，且在非零极限点 $\lambda$ 处满足 $\omega^\gamma\lambda=\sup_{\delta<\lambda}\omega^\gamma\delta$（序数乘法的递归定义）。因此映射在顺序拓扑中连续：在后继指标和最小指标处点孤立；在其他极限指标 $\lambda$ 处，任一像点的邻域包含尾区间 $(b,\omega^\gamma\lambda]$，其中 $b<\omega^\gamma\lambda$。由上确界关系取 $\delta_0<\lambda$ 使 $\omega^\gamma\delta_0>b$；利用严格递增性，源尾邻域 $(\delta_0,\lambda]$（限制于定义域）被映入该像点邻域。严格递增给单射。因源区间 $[1,\omega^\nu]$ 是紧序数闭段 $[0,\omega^\nu]$ 的闭子集，且目标为 Hausdorff 空间，故是到闭像的同胚，且最末的像是 $\omega^\gamma\omega^\nu=\omega^\alpha$。右变量严格递增还保证更大的指标不可能仍在目标闭段内。定义域的最小指标一与各后继指标均孤立，所有其他非零极限指标是非孤立点，由同胚得出相应结论。证毕。

## 38.3　序数区间的精确导集与散射高度

**定理 38.1（序数闭区间的 Cantor–Bendixson 高度）。** 当 $0<\gamma\leq\alpha$ 时，
$$
K_\alpha^{(\gamma)}
=\{\xi:0<\xi\leq\omega^\alpha,\ \ell(\xi)\geq\gamma\}
=\{\omega^\gamma\delta:0<\omega^\gamma\delta\leq\omega^\alpha\}.
\tag{38.5}
$$
特别地，$K_\alpha^{(\alpha)}=\{\omega^\alpha\}$ 当 $\alpha>0$；下一阶段为空。定义高度为首次导集为空的序数，则 $K_\alpha$ 的高度为 $\alpha+1$（$\alpha=0$ 时闭段 $[0,1]$ 两点均孤立，导集一次即空）。

**证明。** 若 $\alpha=0$，直接得到一阶导集为空。以下设 $\alpha>0$。首次删除的点恰为零及所有后继序数，余下非零极限序数按 (38.1) 正是最后指数至少一的序数，故 $\gamma=1$ 成立。设 $\gamma\geq1$ 且 (38.5) 在该阶段成立。按命题 38.1，导集是正左倍数指标中非零极限指标的像。这些非零极限指标恰可写成 $\delta=\omega\eta$、$\eta>0$，是 (38.2) 的 $\gamma=1$ 情形。故下一次导集恰为 $\omega^\gamma(\omega\eta)=\omega^{\gamma+1}\eta$ 对仍在原闭段内的那些点，得到后继阶段的归纳结论。若 $\lambda\leq\alpha$ 为非零极限序数，根据 (37.1) 取此前所有导集之交；由于第一阶段已排除零，正序数 $\xi$ 属于极限阶段当且仅当 $\ell(\xi)\geq\gamma$ 对每个 $0<\gamma<\lambda$ 成立；由 $\lambda$ 为非零极限序数，这等价于 $\ell(\xi)\geq\lambda$，故极限阶段也成立。由超限归纳得到 (38.5)。（若 $\alpha=0$，不需证明正序数阶段的公式。）取 $\gamma=\alpha$ 时，正左倍数闭段里仅含 $\omega^\alpha\cdot1$，单点集的导集为空。对每个 $0<\gamma\leq\alpha$，因 $\ell(\omega^\alpha)=\alpha\geq\gamma$，该点属于第 $\gamma$ 阶段；第零阶段亦含此点。故确于 $\alpha+1$ 首次为空。证毕。

于是任意可数序数 $\alpha$ 均能构造高度 $\alpha+1$ 的紧可度量散射空间。特别地，$K_1=[0,\omega]$ 高度二；$K_2=[0,\omega^2]$ 的第一导集含全体正的 $\omega$ 倍及其上限 $\omega^2$，第二导集只剩 $\omega^2$，第三为空。再考虑
$$
K_\omega^{(n)}=\{\xi:0<\xi\leq\omega^\omega,\ \ell(\xi)\geq n\}
\quad(n\geq1),\qquad
K_\omega^{(\omega)}=\{\omega^\omega\}.
$$
每个有限阶段的导集均非空；极限阶段取交后仍需再取一次导集，才到首次空的 $\omega+1$。因此不存在某个有限阶段可以替代该极限阶段。

由同一公式，也能在给定闭段内计算各点的删除阶段。若 $\xi>0$ 的最后指数为 $\beta$，则它保留至第 $\beta$ 个导集，在第 $\beta+1$ 个导集中消失。零则在第一次删除时消失。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01" data-mb-answer="ch38-ex01-answer">

**练习 38.1（高度为三的序数闭区间）。** 对 $K_2=[0,\omega^2]$，列出前三个导集，并求高度。

</div>

<div data-mb-exercise="ch38-ex02" data-mb-answer="ch38-ex02-answer">

**练习 38.2（末项指数与点的删除阶段）。** 点 $\xi=\omega^3\cdot2+\omega^2\cdot4+\omega\cdot7$ 在 $K_4=[0,\omega^4]$ 中第几次删除时消失？它与 $\eta=\omega^3\cdot2$ 的相应删除阶段有何不同？

</div>

<div data-mb-exercise="ch38-ex03" data-mb-answer="ch38-ex03-answer">

**练习 38.3（极限序数阶段的导集）。** 证明 $K_\omega$ 的每个有限阶段导集均非空，但在第 $\omega$ 个导集恰只剩一个点。求首次空的阶段并说明为何它不可用某个有限整数表示。

</div>

<div data-mb-exercise="ch38-ex04" data-mb-answer="ch38-ex04-answer">

**练习 38.4（正左倍数的序数算术）。** 在 $[0,\omega^3]$ 中分别求点 $\omega^2+\omega\cdot3+5$、$\omega^2+\omega\cdot3$ 是否属于正的左 $\omega$ 倍数集合；第二个是否也是正的左 $\omega^2$ 倍数？若存在正左倍数表示，写出右乘因子。

</div>

<div data-mb-exercise="ch38-ex05" data-mb-answer="ch38-ex05-answer">

**练习 38.5（可数后继高度的实现及可数性条件）。** 对任意可数 $\alpha$，证明 $K_\alpha$ 为紧度量散射空间，并求其第一次稳定的阶段。说明为何上述针对可数 $\alpha$ 的论证不能推出不可数 $\alpha$ 时的第二可数性。

</div>
