# 第二十六章　轮流留出一折：正交分数如何用上全部样本

如果在一份数据上拟合结果模型，又用这份数据的拟合残差来纠偏，灵活模型有时会把残差记成零，使原本该用于纠偏的波动消失。只分一次训练集和估计集能绕开这一点，却有部分记录永远没有进入最终平均。本章轮流把每一折留给评估，用其余各折训练，在每一个被评估的读数上都保留独立性，同时让所有读数最终都进入平均。

## 26.1　误差不是两项相加，而是两项相乘

沿用[第二十五章](25_average_treatment_pathwise_derivative_and_efficiency.md)的观察律、重叠、有界结果和平均处理效应。设结果读数绝对值不超过 $B$，回归候选 $u_a$ 也截在 $[-B,B]$，概率候选 $q$ 截在 $[\varepsilon,1-\varepsilon]$，其中真概率仍落在此区间。令
$$
m(O;u,q)=u_1(X)-u_0(X)
+\frac{A}{q(X)}[Y-u_1(X)]
-\frac{1-A}{1-q(X)}[Y-u_0(X)].
$$
以 $m_0=m(O;\mu,e)$ 记真分数，有 $\mathbb E_Pm_0=\theta$ 且 $m_0-\theta=\phi$。固定候选后，对 $(X,A)$ 先取条件期望，给出偏差恒等式
$$
P[m(O;u,q)-m_0]
=\mathbb E_P\!\left[(q-e)
\left(\frac{u_1-\mu_1}{q}+\frac{u_0-\mu_0}{1-q}\right)\right],
\tag{26.1}
$$
其中候选和真函数均在 $X$ 处评价，$P[g]$ 表示期望。这里两项是同号的代数系数，不代表每个误差的符号必相同。$q=e$ 或 $u=\mu$ 时右侧为零；当两组误差都小的时候，Cauchy–Schwarz 给绝对偏差至多
$$
\varepsilon^{-1}\|q-e\|_2\big(\|u_1-\mu_1\|_2+\|u_0-\mu_0\|_2\big),
$$
范数按 $X$ 的总体分布计算。这条乘积界才是允许两组模型各自慢于平方根速率的原因。

## 26.2　每折先当成诚实的独立评估

把 $n$ 个样本分为固定数目 $K\ge2$ 个不交折 $I_k$，$n_k=|I_k|$ 且 $n_k/n\to\pi_k>0$。分折只根据独立于数据的规则完成，可直接取确定的下标分组。对第 $k$ 折，用其余记录训练 $(\widehat u_k,\widehat q_k)$，并只给本折的每条记录计算 $\widehat m_i=m(O_i;\widehat u_k,\widehat q_k)$。估计是 $\widehat\theta_n=n^{-1}\sum_i\widehat m_i$，不是在不等大分折时把各折均值强行等权。

**定理 26.1（交叉拟合的一阶极限）。** 若每折的概率候选和两个回归候选各自在 $L^2(P_X)$ 中依概率一致，且
$$
\|\widehat q_k-e\|_2
\left(\|\widehat u_{1,k}-\mu_1\|_2+\|\widehat u_{0,k}-\mu_0\|_2\right)
=o_{\mathbb P}(n^{-1/2})\quad\text{对每个 }k,
\tag{26.2}
$$
则 $\widehat\theta_n-\theta=n^{-1}\sum_i\phi(O_i)+o_{\mathbb P}(n^{-1/2})$，因而 $\sqrt n(\widehat\theta_n-\theta)\Rightarrow N(0,V)$。若 $V>0$，用 $\widehat V=n^{-1}\sum_i(\widehat m_i-\widehat\theta_n)^2$ 替代 $V$，可得渐近标准正态的学生化统计量。

**证明。** 写 $d_k=m(\cdot;\widehat u_k,\widehat q_k)-m_0$ 和 $P_{n,k}$ 为本折平均。分解余项为
$$
\widehat\theta_n-P_n m_0
=\sum_{k=1}^K\frac{n_k}{n}\left[Pd_k+(P_{n,k}-P)d_k\right].
$$
由 (26.1)–(26.2)，第一项都在 $n^{-1/2}$ 以下。要控制第二项，固定本折的训练数据，此时本折样本仍独立同分布，$d_k$ 是固定函数。比较两种残差权重，$|1/q-1/e|\le|q-e|/\varepsilon^2$，$1-q,1-e$ 严格有同样下界；结果有界，因此 $\|d_k\|_{L^2(P)}$ 被各回归误差和概率误差范数之和乘一固定常数所控制，趋零依概率。条件方差满足
$$
\mathbb E\!\left[\left|\sqrt n(P_{n,k}-P)d_k\right|^2
 \mid\text{本折训练数据}\right]\le\frac n{n_k}\|d_k\|_{L^2(P)}^2=o_{\mathbb P}(1).
$$
对固定误差阈值，条件 Chebyshev 的上界可截到一，取期望后趋零。各折的训练会共享样本，折间并不独立；这里只把有限个趋零项相加，不需要折间独立。故得到渐近线性表示，再用独立同分布中心极限定理得到 $N(0,V)$。上一章的局部密度比二阶矩界将这个表示的余项也带到每条有界局部路径，结合路径导数可得该处的规则性。

为估方差，在每折条件于训练数据，用条件 Markov 界和 $P d_k^2=o_{\mathbb P}(1)$ 得 $P_{n,k}d_k^2=o_{\mathbb P}(1)$，仍用有限折相加。所有分数有同一个绝对上界，所以把 $\widehat m_i^2$ 换成 $m_0(O_i)^2$，平均误差由 Cauchy–Schwarz 控制并趋零；中心 $\widehat\theta_n$ 也趋于 $\theta$。对 $m_0^2$ 用大数律得 $\widehat V\to V$，最后由 Slutsky 得学生化结论。

这套论证区分三件事：因果识别需可信的交换性和重叠；乘积误差小使偏差在一阶尺度上不可见；各误差各自小才把噪声降到真分数的方差。知道一个模型正确可以消掉偏差，但未必得到同样的精度。若有的层几乎不出现某种分配，不能只凭截断权重就称原目标已经满足上述假设。

## 习题

<div data-mb-exercise="ch26-ex01">

概率误差为 $O_{\mathbb P}(n^{-0.35})$、结果误差为 $O_{\mathbb P}(n^{-0.20})$，是否足以满足 (26.2)？如果两者都只知 $O_{\mathbb P}(n^{-1/4})$ 呢？

</div>

<div data-mb-exercise="ch26-ex02">

只有一个协变量层，$e=0.5$、$q=0.6$、$u_1-\mu_1=0.2$、$u_0-\mu_0=-0.1$。按 (26.1) 求总体偏差，并判断两项是增强还是部分抵消。

</div>

<div data-mb-exercise="ch26-ex03">

两折分别有 40 与 60 条记录，两折分数均值为 $0.3$、$0.5$。给交叉拟合点估计；比较简单平均的结果，并说明为什么推导选用前者。

</div>

<div data-mb-exercise="ch26-ex04">

没有 $X$，$A$ 是公平 Bernoulli，给定 $A=a$ 时 $Y=\mu_a$ 恒定。若概率输入恒为真值，却把结果候选定成 $u_1=\mu_1+1,u_0=\mu_0$，求候选分数的均值和方差，并和真分数比较。

</div>

<div data-mb-exercise="ch26-ex05">

为什么知道第一折的训练模型依赖第二折数据，不会破坏定理的条件方差推导？如果先用本折数据挑模型，再用同一折做评估，哪一步会失去根据？

</div>

## 延伸阅读

[Chernozhukov 等，《Double/debiased machine learning for treatment and structural parameters》](https://doi.org/10.1111/ectj.12097) 系统处理正交分数和交叉拟合。本章用有界结果、固定折数与平均处理效应给出完整的乘积误差和方差证明。
