# 第九十三章 双曲交叉随机点值最小二乘及 Gram 稳定性

第92章证明周期混合 Sobolev 空间的最优线性信息恢复由双曲交叉 Fourier 投影实现，但 Fourier 系数是积分信息，不能直接计作一次点值查询。本章用独立均匀点构造实际的最小二乘恢复，并在查询未知函数之前先检查采样 Gram 矩阵。通过一个精确的矩阵指数概率估计，可以用仅对数倍过采样获得稳定的设计；再用 Fourier 尾项的零均值性控制混叠误差，从而将上一章的理想信息界转化成一种真正的随机点值算法。

## 93.1 有限 Fourier 空间与经验 Gram 矩阵

沿用第92章的周期混合 Sobolev 空间，现额外要求 $r_i>1/2$ 对每个坐标成立，以保证原函数具有连续 Fourier 表示和有意义的点值。选取 $m$ 个权重最小的 Fourier 基函数 $e_j(x)=e^{2\pi i\boldsymbol k_j\cdot x}$，记其张成空间为 $V_m$，$P_m$ 为 $L^2$ 正交投影。若 $f$ 属于混合 Sobolev 单位球，则按上一章的奇异值计算，

$$
\|f-P_mf\|_2\le\sigma_{m+1},\qquad
\sigma_{m+1}\asymp m^{-s}(1+\log m)^{s(\nu-1)}.
$$

对 $x\in\mathbb T^d$，取列向量 $v(x)=(\overline{e_j(x)})_{j=1}^m$。于是 $v(x)^*a=\sum_j a_je_j(x)$ 恰是系数向量对应的函数取值，并且

$$
\|v(x)\|^2=m,\qquad \mathbb E_{X}v(X)v(X)^*=I_m
$$

当 $X$ 为归一化均匀点（第二式来自 Fourier 正交性）。

给定 $N$ 个独立均匀样本位置 $X_1,\ldots,X_N$，经验 Gram 矩阵为

$$
G=\frac1N\sum_{i=1}^N v(X_i)v(X_i)^*.
$$

它为 Hermitian 半正定矩阵，$\mathbb E G=I_m$。若 $\lambda_{\min}(G)\ge1/2$，则 $G$ 可逆且 $\|G^{-1}\|\le2$，最小二乘问题具有稳定的唯一解。我们的第一步是证明这样的设计具有较高概率，而不是仅从 $\mathbb EG=I_m$ 直接推出样本矩阵可逆。

## 93.2 用矩阵指数证明 Gram 下尾界

这里明确使用经典有限维 Golden–Thompson 迹不等式这一矩阵分析输入：对任意 Hermitian 矩阵 $A,B$，

$$
\operatorname{tr}e^{A+B}\le\operatorname{tr}(e^Ae^B).
$$

右侧非负，因为两正定因子的乘积的迹等于一个正定矩阵的迹。下述概率估计会逐步应用该不等式，而不假定不同秩一矩阵可交换。

令 $Y_i=v(X_i)v(X_i)^*$，则 $Y_i/m$ 是秩一正交投影，所以对任意实 $t>0$，

$$
e^{-tY_i}=I_m+\frac{e^{-tm}-1}{m}Y_i.
$$

于是

$$
\mathbb Ee^{-tY_i}=\alpha I_m,\qquad
\alpha=1+\frac{e^{-tm}-1}{m}.
$$

条件于前 $i-1$ 个样本位置，利用 Golden–Thompson 及独立性，

$$
\begin{aligned}
\mathbb E\operatorname{tr}e^{-t\sum_{j\le i}Y_j}
&\le\mathbb E\operatorname{tr}(e^{-t\sum_{j<i}Y_j}e^{-tY_i})\\
&=\alpha\,\mathbb E\operatorname{tr}e^{-t\sum_{j<i}Y_j}.
\end{aligned}
$$

递推得 $\mathbb E\operatorname{tr}e^{-t\sum_i Y_i}\le m\alpha^N$。如果 $\lambda_{\min}(G)<1/2$，则 $\sum_iY_i$ 的最小特征值小于 $N/2$，从而指数矩阵有某特征值大于 $e^{-tN/2}$，其迹也大于该值。Markov 不等式于是给

$$
\mathbb P(\lambda_{\min}(G)<1/2)\le m e^{tN/2}\alpha^N.
$$

取 $t=1/m$ 并使用 $\log(1+u)\le u$，得到

$$
\mathbb P(\lambda_{\min}(G)<1/2)
\le m\exp\left[-\frac{N}{m}(1/2-e^{-1})\right]
\le m e^{-N/(8m)}.
$$

最后一步由 $e>8/3$，故 $1/2-e^{-1}>1/8$。因此若

$$
N\ge8m\log(2m),
$$

则良好设计事件 $\mathcal G=\{\lambda_{\min}(G)\ge1/2\}$ 的概率至少 $1/2$。这里全程只需要 Gram 下特征值界；不要求先证明其谱的任何高阶渐近分布。

## 93.3 只拒绝设计而不浪费函数查询

根据上述概率，可构造如下算法：

1. 独立抽取 $N$ 个均匀候选位置，计算其 Gram 矩阵（不读取未知函数值）。
2. 若矩阵不满足 $\mathcal G$，丢弃这些位置重新抽取一组；若满足，接受该组。
3. 仅在已接受的位置查询 $f(X_i)$ 共 $N$ 次，并求解线性最小二乘。

拒绝费用只与已知 Fourier 基和采样位置有关。候选组的重复次数按参数 $\mathbb P(\mathcal G)\ge1/2$ 的几何分布，平均至多2，且几乎必然有限。接受的设计分布恰是独立均匀位置的联合分布条件于 $\mathcal G$：对任意事件 $A$，接受组在 $A$ 内的概率为

$$
\sum_{k\ge1}(1-\mathbb P(\mathcal G))^{k-1}\mathbb P(A\cap\mathcal G)
=\mathbb P(A\mid\mathcal G).
$$

故实际函数查询恰为 $N$ 次，而候选位置计算的平均数量不超过 $2N$。下面的期望都对该条件设计分布取；这与在坏设计上也观察全部函数再处理不同。

## 93.4 Fourier 尾的混叠预算

令 $f=P_mf+h$，$a$ 为 $P_mf$ 在 Fourier 基上的真实系数，故 $h\perp V_m$。最小二乘估计 $\widehat a$ 满足正规方程

$$
G(\widehat a-a)= z,\qquad
z=\frac1N\sum_{i=1}^N v(X_i)h(X_i).
$$

在接受设计上，$\|\widehat a-a\|^2\le4\|z\|^2$。对于未条件化的独立均匀样本，由 $h\perp V_m$ 有 $\mathbb E[v(X)h(X)]=0$，且 $\|v(X)\|^2=m$，故展开平方、消去不同点的交叉项得到

$$
\mathbb E\|z\|^2
=\frac1{N^2}\sum_{i=1}^N\mathbb E[|h(X_i)|^2\|v(X_i)\|^2]
=\frac mN\|h\|_2^2.
$$

条件化后，$z$ 未必仍零均值（采样位置不再独立均匀），但对非负平方量，

$$
\mathbb E[\|z\|^2\mid\mathcal G]\le
\frac{\mathbb E\|z\|^2}{\mathbb P(\mathcal G)}
\le\frac{2m}N\|h\|_2^2.
$$

这避免了错误地把条件位置当作独立样本。令最终输出 $\widehat f=\sum_{j=1}^m\widehat a_j e_j$。由正交性，

$$
\|f-\widehat f\|_2^2=\|h\|_2^2+\|\widehat a-a\|^2.
$$

因此对每个固定输入（特别是单位球中任意 $f$）有

$$
\boxed{\mathbb E\|f-\widehat f\|_2^2
\le (1+8m/N)\|f-P_mf\|_2^2.}
$$

这一算法的随机性只发生在查询位置的选择；不需要未知函数的先验随机分布，也没有把固定函数的 Fourier 尾模拟成独立白噪声。

## 93.5 点值上界与理想信息的差别

当 $N$ 充分大，令 $m$ 与 $N/(1+\log N)$ 同阶但常数足够小，以满足 $N\ge8m\log(2m)$（例如取最大满足条件的整数）。第92章宽度公式及上一节给

$$
\sup_{\|f\|_{H_{\boldsymbol r}}\le1}
\big(\mathbb E\|f-\widehat f\|_2^2\big)^{1/2}
\lesssim N^{-s}(1+\log N)^{s\nu}.
$$

推导中 $m^{-s}$ 替换为 $N^{-s}(1+\log N)^s$，并与原双曲交叉宽度的 $(1+\log m)^{s(\nu-1)}$ 相乘。这证明了随机点值恢复的明确上界，较理想线性信息宽度多一个 $(1+\log N)^s$ 因子。

不能从这里得出对所有点值方法的最优对数指数，因为我们只分析了这套随机 Gram 设计；第92章的精确宽度是确定性任意线性信息模型的结论，也不能不经证明直接套为随机最坏均方根误差下界。可以明确断言的是：有限 Fourier 逼近尾的误差能由 $O(m\log m)$ 次随机点值稳定获得。

对实值输入，可以选择完整的相反频率对，用归一化余弦、正弦基以及常数基；相邻权重并列时允许把 $m$ 调整至完整频率对，增加或减少至多一项。由于每对余弦、正弦的平方和恒为2，这个实正交基同样满足 $\|v(x)\|^2=m$，全部结论原样成立。

## 习题

<div data-mb-exercise="ch93-ex01">

验证 Fourier 列向量的平方范数与期望 Gram 矩阵公式，并推导秩一矩阵指数 $e^{-tY}$ 的精确表达。

</div>
<div data-mb-exercise="ch93-ex02">

从 Golden–Thompson 迹不等式出发严格证明 Gram 下尾估计 $\mathbb P(\lambda_{\min}(G)<1/2)\le me^{-N/(8m)}$，说明哪里使用样本独立性。

</div>
<div data-mb-exercise="ch93-ex03">

证明拒绝采样得到的接受设计恰具有条件分布，且评价未知函数的实际次数恰为 $N$，平均候选位置数不超过 $2N$。

</div>
<div data-mb-exercise="ch93-ex04">

严格证明最小二乘的混叠误差界，解释为什么拒绝后不能再声称混叠向量在条件律下零均值。

</div>
<div data-mb-exercise="ch93-ex05">

对 $\boldsymbol r=(1,1,3)$、$(2,2)$，分别写出理想线性信息宽度和本章 $N$ 次随机点值恢复上界。两种误差指数是否必然都为各自信息模型的最优值？

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
