# 第八十一章 加权秩一格点的逐分量构造与维数无关误差界

上一章利用分数幂和有限域碰撞计数证明了一个好生成向量的存在性。但在高维中遍历所有生成向量的成本呈指数增长，仅有存在性结论还不足以成为求积算法。本章引入按坐标赋予不同重要性的加权 Fourier 空间，并推导逐分量构造：保持已经选择的坐标不变，只在新增坐标的有限候选集中寻找使误差最小的分量。该构造与上一章的分数幂思想结合后，仍能取得接近光滑度指数的误差率，在适当的坐标权重可和条件下，常数甚至可以不随维数增长。

## 81.1 乘积权重空间与误差分解

设 $s_j>1/2$，坐标权重 $\gamma_j>0$。对 $k\in\mathbb Z$，定义逆 Fourier 权重

$$
r_j(0)=1,\qquad r_j(k)=\gamma_j|k|^{-2s_j}\quad(k\ne0).
$$

在 $d$ 维周期空间中使用范数平方 $\sum_{h\in\mathbb Z^d}|\widehat f(h)|^2/\prod_jr_j(h_j)$。由于 $\sum_h\prod_jr_j(h_j)=\prod_j(1+2\gamma_j\zeta(2s_j))$ 有限，仍由 Cauchy–Schwarz 得绝对收敛 Fourier 级数。第79章的证明不变：对于素数 $p$ 及生成向量 $z^{(d)}=(z_1,\ldots,z_d)$，固定平移格点规则的最坏绝对误差平方为

$$
e_d^2(z^{(d)})=\sum_{\substack{h\in\mathbb Z^d\setminus\{0\}\\ h\cdot z^{(d)}\equiv0\bmod p}}\prod_{j=1}^d r_j(h_j).
$$

若令 $e_0=0$，新增第 $s$ 个分量 $z$ 时，把频率分成 $h_s=0$ 与 $h_s\ne0$，得到

$$
e_s^2(z^{(s-1)},z)=e_{s-1}^2(z^{(s-1)})+\Delta_s(z),
$$

其中

$$
\Delta_s(z)=\sum_{\substack{h\in\mathbb Z^s,\ h_s\ne0\\
\sum_{j<s}h_jz_j+h_s z\equiv0\bmod p}}\prod_{j=1}^sr_j(h_j)\ge0.
$$

所以保持之前分量固定，最小化 $e_s^2$ 等价于最小化新增贡献 $\Delta_s$，无需重新搜索全部已有分量。

## 81.2 逐分量平均界

固定 $1/(2s_*)<\lambda\le1$，其中 $s_*=\min_{1\le j\le d}s_j$。定义

$$
A_j(\lambda)=2\gamma_j^\lambda\zeta(2s_j\lambda).
$$

对给定的已选分量，让新增分量 $z$ 在 $\mathbb F_p^*$ 的 $p-1$ 个元素中均匀选取。使用非负和的分数幂次可加性，$\Delta_s(z)^\lambda$ 不超过将其每项取 $\lambda$ 次幂后的和。分别考虑 $h_s$ 是否被 $p$ 整除：

若 $p\nmid h_s$，有限域中的方程关于 $z$ 恰有一个候选解；它可能为零而不在候选集内，因此发生概率至多 $1/(p-1)$。对应权重的总和在去掉同余约束后至多 $A_s(\lambda)\prod_{j<s}(1+A_j(\lambda))$。若 $p\mid h_s\ne0$，发生概率至多一，但第 $s$ 个坐标的权重和已下降为 $p^{-2s_s\lambda}A_s(\lambda)$。于是

$$
\mathbb E_z\Delta_s(z)^\lambda\le
\left(\frac1{p-1}+p^{-2s_s\lambda}\right)A_s(\lambda)\prod_{j<s}(1+A_j(\lambda))
\le\frac{2}{p-1} A_s(\lambda)\prod_{j<s}(1+A_j(\lambda)).
$$

最后使用 $2s_s\lambda>1$。这一平均界对所有此前已经选择的分量成立，因而允许逐维选择，而不需要独立重新随机化此前坐标。

## 81.3 构造与误差率

逐分量算法在第 $s$ 轮，从 $1,\ldots,p-1$ 中选一个使 $\Delta_s(z)$ 最小的分量 $z_s$。第一轮所有非零分量等价，也可固定 $z_1=1$。因最小值不超过平均，对 $0<\lambda\le1$，

$$
e_s^{2\lambda}\le e_{s-1}^{2\lambda}+\Delta_s(z_s)^\lambda
\le e_{s-1}^{2\lambda}+\frac{2}{p-1}A_s(\lambda)\prod_{j<s}(1+A_j(\lambda)).
$$

从 $s=1$ 到 $s=d$ 累加；注意单项为相邻两个乘积之差 $A_s\prod_{j<s}(1+A_j)=\prod_{j\le s}(1+A_j)-\prod_{j<s}(1+A_j)$。因此

$$
\boxed{e_d(z^{(d)})\le\left(\frac{2}{p-1}
\left[\prod_{j=1}^d(1+A_j(\lambda))-1\right]\right)^{1/(2\lambda)}.}
$$

这与第80章的存在性界有相同的 $p$ 幂指数，但现在搜索只需逐维比较有限候选，而不必访问指数多的全向量组合。上式对每个允许的 $\lambda$ 都成立，算法不必依赖所选择的证明参数 $\lambda$。

若无限坐标序列满足 $s_j\ge s_*>1/2$ 和 $\sum_{j\ge1}\gamma_j^\lambda<\infty$，则 $A_j(\lambda)\le2\zeta(2s_*\lambda)\gamma_j^\lambda$，并有

$$
\prod_{j=1}^d(1+A_j(\lambda))
\le\exp\left(2\zeta(2s_*\lambda)\sum_{j\ge1}\gamma_j^\lambda\right).
$$

故误差率 $O(p^{-1/(2\lambda)})$ 的常数独立于维数 $d$。若所用权重足以对接近 $1/(2s_*)$ 的 $\lambda$ 满足该条件，则在维数无关常数的意义下也能任意接近 $p^{-s_*}$ 的幂次。反过来，仅有未加权条件 $\gamma_j=1$ 并不保证这种维数无关性。

## 81.4 近似选取的容许误差

实际中 $\Delta_s$ 是无穷频率和，可能只能近似评估。若所选分量满足

$$
\Delta_s(z_s)\le\min_{z\in\mathbb F_p^*}\Delta_s(z)+\eta_s,\qquad\eta_s\ge0,
$$

则分数幂次可加性给 $\Delta_s(z_s)^\lambda\le\min_z\Delta_s(z)^\lambda+\eta_s^\lambda$。因此同样的归纳结果带一个显式附加项：

$$
e_d^{2\lambda}
\le\frac2{p-1}\left[\prod_{j=1}^d(1+A_j(\lambda))-1\right]
+\sum_{s=1}^d\eta_s^\lambda.
$$

该式将无限频率计算和数值舍入造成的选择误差转化成整体误差预算。若 $\sum_s\eta_s^\lambda=O(p^{-1})$，仍保留相同的近优幂次。下一章具体构造基于循环相关的快速候选计算，并给出怎样核对 $\eta_s$ 的实用证书。

## 81.5 习题

<div data-mb-exercise="ch81-ex01">

证明误差平方按最后一个频率坐标分解。对于一维非零生成分量，计算精确的最坏误差平方，并解释第一轮选择可固定为一。

</div>

<div data-mb-exercise="ch81-ex02">

固定先前分量，对新增分量的有限域同余条件区分可逆与零系数两种情形，严格推导 81.2 的平均界。

</div>

<div data-mb-exercise="ch81-ex03">

从分数幂次可加性和逐分量最小选择推导总体误差界，并证明乘积项的望远镜和。

</div>

<div data-mb-exercise="ch81-ex04">

设 $s_j=2$、$\gamma_j=j^{-4}$。找一个允许的 $\lambda$，使逐分量构造具有维数无关的 $O(p^{-3/2})$ 误差界，并写出相应常数上界。

</div>

<div data-mb-exercise="ch81-ex05">

如果每次新增分量的近似误差不超过 $\eta_s=C p^{-1/\lambda}s^{-2/\lambda}$（$C>0$），证明整个逐分量构造的近似选择误差预算不随维数增长，且保留原有的 $p^{-1/(2\lambda)}$ 幂指数。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
