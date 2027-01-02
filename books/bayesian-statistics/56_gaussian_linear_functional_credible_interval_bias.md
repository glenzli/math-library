# 第五十六章　高斯线性泛函的可信区间与收缩偏差

在高斯序列模型中，线性泛函的边缘后验精确服从正态分布，无需先建立联合无限维后验的正态近似。然而，先验收缩引起的后验中心偏差仍可能导致可信区间覆盖失败。本章比较后验方差、抽样方差与收缩偏差，并给出一致覆盖条件。

## 56.1　线性泛函的后验区间与抽样分布

沿用[上一章](55_infinite_gaussian_sequence_prior_and_contraction.md)的模型与记号。取非零 $\ell=(l_j)_{j\ge1}\in\ell^2$，定义 $L(\theta)=\sum_j l_j\theta_j$。由柯西－施瓦茨不等式这是 $\ell^2$ 上连续的实线性泛函。给定数据，有限坐标正态和的均值与方差收敛，故边缘后验为精确的 $\mathcal N(m_n,s_n^2)$，其中

$$
m_n=\sum_j l_jw_jY_j,\qquad
s_n^2=\frac1n\sum_j l_j^2w_j.
$$

但在真值 $\theta_0$ 下重复抽样，$m_n-L(\theta_0)$ 的均值和方差分别是 $-B_n$、$t_n^2$，其中

$$
B_n=\sum_j l_j(1-w_j)\theta_{0j},\qquad
t_n^2=\frac1n\sum_j l_j^2w_j^2.
$$

均值级数绝对收敛，噪声级数在均方中收敛，因此抽样分布也是精确正态。给定 $0<\alpha<1$，令 $z=\Phi^{-1}(1-\alpha/2)>0$。区间 $[m_n-zs_n,m_n+zs_n]$ 的后验概率是 $1-\alpha$，频率覆盖却是

$$
\Phi\!\left(\frac{B_n}{t_n}+z\frac{s_n}{t_n}\right)
-\Phi\!\left(\frac{B_n}{t_n}-z\frac{s_n}{t_n}\right).
$$

这个式子用于固定 $n$ 和固定真值，不是在先验下对真值求平均。有限样本有 $s_n>t_n$，所以偏差为零时区间反而偏保守。

## 56.2　收缩偏差与覆盖极限

因 $0<w_j\le1$ 且逐点 $w_j\to1$，支配收敛给出 $\sqrt n\,s_n,\sqrt n\,t_n\to\|\ell\|_2>0$。若 $\sqrt n B_n\to b$，覆盖极限便是

$$
\Phi(b/\|\ell\|_2+z)-\Phi(b/\|\ell\|_2-z).
$$

这是 $b$ 的偶函数，在 $|b|>0$ 时严格小于 $1-\alpha$：对正的标准化偏移 $d$ 求导，有 $\phi(d+z)-\phi(d-z)<0$，因为 $|d+z|>|d-z|$。若 $\sqrt n|B_n|\to\infty$，覆盖趋于零，乘固定倍数扩宽也无济于事。因此在此模型里，方差的相对校正不足以修复失去的覆盖；需要看中心移动了多少。

有限支撑的 $\ell$ 则容易处理：对固定坐标 $1-w_j\le j^p/n$，所以任意固定真值下 $B_n=O(n^{-1})$。这解释了为什么只核对头几个坐标，并不能验证把许多弱坐标加起来的读数。

## 56.3　幂次尾部下的收缩偏差

取 $l_j=j^{-1/2-\delta}$，$\theta_{0j}=j^{-1/2-\gamma}$，$\delta,\gamma>0$，并记 $k=\delta+\gamma$。两者都平方可和，真值也属于每个阶数 $\beta<\gamma$ 的某个有限半径椭球。偏差为

$$
B_n=\sum_{j\ge1}\frac{j^{p-k-1}}{n+j^p}.
$$

若 $0<k<p$，取 $J=n^{1/p}$ 并换尺度，有

$$
J^kB_n
 =\frac1J\sum_{j\ge1}\frac{(j/J)^{p-k-1}}{1+(j/J)^p}
 \longrightarrow
 \int_0^\infty\frac{x^{p-k-1}}{1+x^p}\,dx.
$$

中间任何闭区间上是黎曼和；零端用幂和界 $O(\eta^{p-k})$ 控制 $j/J\le\eta$ 的贡献，无穷端用 $O(A^{-k})$ 控制 $j/J\ge A$，积分两端亦如此。这也证明极限正且有限。若 $k=p$，$j\le J$ 的和在常数倍 $n^{-1}\sum_{j\le J}j^{-1}$ 间，高频尾部为 $O(n^{-1})$；若 $k>p$，将 $nB_n$ 的各项支配在可和的 $j^{p-k-1}$ 下即得有限正极限。于是阈值是 $k=p/2$，不是 $k=p$。

例如 $p=2$、$\delta=\gamma=1/4$，偏差为 $n^{-1/4}$ 阶，而区间宽度为 $n^{-1/2}$ 阶。这是一个固定真值，不是随样本量变化的不利信号。模型的 $\ell^2$ 后验仍一致收缩；线性读数的区间却渐渐错开真值。两句话并不矛盾，因为它们比较不同的误差尺度。

## 56.4　椭球上的一致覆盖条件

不再指定真值的尾部形状，只设 $\theta_0\in\mathcal E_\beta(R)$。把 $B_n$ 看成向量 $(j^\beta\theta_{0j})$ 与 $(l_j(1-w_j)j^{-\beta})$ 的内积，可知最坏偏差恰等于

$$
\sup_{\theta_0\in\mathcal E_\beta(R)}|B_n|
 =R\left(\sum_j l_j^2(1-w_j)^2j^{-2\beta}\right)^{1/2}.
$$

当右侧乘上 $\sqrt n$ 趋于零，覆盖在整个椭球上一致趋于 $1-\alpha$，因为 $t_n,s_n$ 不依赖真值且 $\Phi$ 全局连续并有有界导数。反之，若这个标准化最坏偏差不趋于零，挑选达到内积上界的真值序列，可沿某子列使覆盖离开名义值；这里讨论的是一致性，并非每一个固定真值都会漏。因而报告前应先说明要保证单个真值，还是一整类可能信号。

## 习题

<div data-mb-exercise="ch56-ex01">

取 $L(\theta)=\theta_1$。写出有限样本覆盖的公式，说明为什么 $\theta_{01}=0$ 时覆盖严格大于名义值，并说明固定非零 $\theta_{01}$ 下极限如何。

</div>

<div data-mb-exercise="ch56-ex02">

第 56.3 节若 $\delta+\gamma=p/2$，求 $\sqrt n B_n$ 的精确极限，再判断任意固定 $0<\alpha<1$ 下名义区间的极限覆盖是否正确。

</div>

<div data-mb-exercise="ch56-ex03">

若 $l_j=j^{-1/2-\delta}$，令 $h=\beta+\delta$。分 $h<p,h=p,h>p$ 三种情况，求椭球上最坏偏差的数量级和覆盖一致正确的条件。

</div>

<div data-mb-exercise="ch56-ex04">

对第 56.3 节的 $0<k<p/2$ 情形，若区间半宽从 $zs_n$ 改为 $q_ns_n$（$q_n>0$ 为确定数），证明 $q_n=o(n^{1/2-k/p})$ 时覆盖仍趋零；若 $q_n/n^{1/2-k/p}\to\infty$ 则覆盖趋一。

</div>

<div data-mb-exercise="ch56-ex05">

假设 $\sum_j j^{2p}l_j^2<\infty$。证明对任意固定 $R>0$，名义可信区间在 $\{\theta_0:\|\theta_0\|_2\le R\}$ 上一致校准。说明这里用的是读数的哪个性质，而不是对真值施加平滑度。

</div>
