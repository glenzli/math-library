# 第十一章　得分里有多少只是干扰参数在动

同一组读数可能同时受目标参数和背景水平影响。拿到一个大的目标得分，先要问：如果只调整背景，能不能产生同样的变化？有效得分先从目标方向减去可以由背景解释的部分，再把余下的信号按自身方差衡量。这也解释了为何似然比、Wald 和得分检验在正则模型中会看到同一份局部信息。

## 11.1　两块得分和一个局部模型

考虑独立同分布观测上的自然指数族，参数 $\theta=(\beta,\eta)$ 分为目标 $\beta\in\mathbb R^q$ 与干扰 $\eta\in\mathbb R^k$（$q,k\ge1$）。对有界向量统计量 $T=(T_\beta,T_\eta)$，相对于固定参考分布 $Q$ 的单次对数密度为 $\theta^{\mathsf T}T-A(\theta)$，其中 $A(\theta)=\log\mathbb E_Q e^{\theta^{\mathsf T}T}$。假设 $Q$ 下的 $T$ 不集中在任何仿射超平面；则 $J(\theta)=\nabla^2A(\theta)=\operatorname{Cov}_\theta(T)$ 正定。允许参数在某个紧矩形盒内，真值 $\theta_0=(0,\eta_0)$ 为盒的内点；零假设只要求 $\beta=0$。令 $\hat\theta$ 为全模型极大化点，$\tilde\theta=(0,\tilde\eta)$ 为零假设内极大化点。

以 $J=J(\theta_0)$ 记真值信息矩阵，写成对应 $\beta,\eta$ 的四块，令
$$
Z_n=n^{-1/2}\nabla \ell_n(\theta_0)
=\sqrt n(\bar T-\nabla A(\theta_0)).
$$
在真值下，多元中心极限定理给 $Z_n\Rightarrow \mathcal N(0,J)$。进一步，
$$
\sqrt n(\hat\theta-\theta_0)=J^{-1}Z_n+o_{\mathbb P}(1),\qquad
\sqrt n(\tilde\eta-\eta_0)=J_{\eta\eta}^{-1}Z_{\eta,n}+o_{\mathbb P}(1).
\tag{11.1}
$$
确实，$\bar T\to\nabla A(\theta_0)$；逆函数定理在内点给全模型得分方程 $\nabla A(\hat\theta)=\bar T$ 的局部解，严格凹性使它成为全盒唯一最优。限制在 $\beta=0$ 时，对 $\eta\mapsto\nabla_\eta A(0,\eta)$ 同样用逆函数定理，得限制解。两种局部逆映射在真值的一阶展开，配合 $Z_n$ 依概率有界，推出 (11.1)。有界统计量还保证 $A$ 的三阶导数在参数紧盒上有界，因此对依概率有界的局部位移 $h$ 有
$$
\ell_n(\theta_0+h/\sqrt n)-\ell_n(\theta_0)
=h^{\mathsf T}Z_n-\tfrac12h^{\mathsf T}Jh+o_{\mathbb P}(1).
\tag{11.2}
$$
这里是在各模型各自的最优点附近比较，不把局部二次式不加说明地用于任意远参数。

## 11.2　先在二次近似里消掉背景

**定义 11.1（有效得分与有效信息）。** 写
$$
S_n=Z_{\beta,n}-J_{\beta\eta}J_{\eta\eta}^{-1}Z_{\eta,n},\qquad
J_e=J_{\beta\beta}-J_{\beta\eta}J_{\eta\eta}^{-1}J_{\eta\beta}.
\tag{11.3}
$$
被减去的部分是目标得分在干扰得分线性张成空间上的最小均方投影：与 $Z_{\eta,n}$ 的交叉协方差恰好被消掉，而 $\operatorname{Cov}(S_n)=J_e$。$J_e$ 正定，因为固定 $b\ne0$ 时，$\min_a(b,a)^{\mathsf T}J(b,a)=b^{\mathsf T}J_e b>0$；最优 $a=-J_{\eta\eta}^{-1}J_{\eta\beta}b$，由配平方或求导得出。

对局部二次式取 $h=(b,a)$，先对 $a$ 最大化，最优干扰位移为 $J_{\eta\eta}^{-1}(Z_{\eta,n}-J_{\eta\beta}b)$。代回后得到
$$
\frac12 Z_{\eta,n}^{\mathsf T}J_{\eta\eta}^{-1}Z_{\eta,n}
+b^{\mathsf T}S_n-\tfrac12 b^{\mathsf T}J_e b .
\tag{11.4}
$$
第一项对所有 $b$ 相同；真正为解除目标约束带来贡献的是后两项。$b=0$ 对应限制模型，无约束的最佳 $b$ 为 $J_e^{-1}S_n$。

## 11.3　三种统计量，同一个局部平方

**定理 11.2（正则指数族中的局部等价）。** 以 $J_e(\theta)$ 表示在 $\theta$ 处用 (11.3) 的矩阵公式得到的 Schur 补，构造
$$
\begin{aligned}
W_{\rm LR}&=2[\ell_n(\hat\theta)-\ell_n(\tilde\theta)],\\
W_{\rm Score}&=\widetilde S_n^{\mathsf T}J_e(\tilde\theta)^{-1}\widetilde S_n,
\quad \widetilde S_n=n^{-1/2}\nabla_\beta\ell_n(\tilde\theta),\\
W_{\rm Wald}&=n\hat\beta^{\mathsf T}J_e(\hat\theta)\hat\beta .
\end{aligned}
$$
在每个固定的零假设真值 $\theta_0$ 下，三者都等于 $S_n^{\mathsf T}J_e^{-1}S_n+o_{\mathbb P}(1)$，依分布趋于 $\chi_q^2$。

**证明。** (11.1) 表明真实最优位移与 (11.2) 中的二次式最优位移只差 $o_{\mathbb P}(1)$，故所求最优值之差也只差这一阶；由 (11.4) 算出的二倍改进恰为 $S_n^{\mathsf T}J_e^{-1}S_n$。展开限制点处目标梯度，
$$
\widetilde S_n=Z_{\beta,n}-J_{\beta\eta}\sqrt n(\tilde\eta-\eta_0)+o_{\mathbb P}(1)
=S_n+o_{\mathbb P}(1).
$$
而全模型位移的目标分量由 (11.4) 给 $\sqrt n\hat\beta=J_e^{-1}S_n+o_{\mathbb P}(1)$。两估计点都一致，$J_e$ 连续正定，故可换成各自估计点的信息得到另两式。最后 $Z_n$ 的正态极限经 (11.3) 的线性映射变成 $\mathcal N(0,J_e)$，再乘 $J_e^{-1/2}$ 得标准正态，平方和为 $\chi_q^2$ 极限。

**例题 11.3（成对读数有部分是共同波动）。** 令参考分布 $Q(U=u,V=v)=(1+cuv)/4$，$u,v\in\{-1,1\}$，固定 $|c|<1$，对 $T=(U,V)$ 作二维指数倾斜。在真值 $(0,0)$，$J_{\beta\beta}=J_{\eta\eta}=1$、$J_{\beta\eta}=c$，故有效得分是 $\sqrt n(\bar U-c\bar V)$，信息为 $1-c^2$。例如 $c=1/2$，若 $\bar U=\bar V/2$，目标方向的原始读数不一定为零，扣除与背景同向的部分却恰为零。

这个结论不是说三种有限样本统计量逐次相等，也不适用于把参数放在边界或信息矩阵奇异的情形。第九章的边界例子解释了另一类参考分布如何出现；多参数得分检验的早期来源见 [Rao 的原论文](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/large-sample-tests-of-statistical-hypotheses-concerning-several-parameters-with-applications-to-problems-of-estimation/B83FAA6838A7E7D933EA3582C784ED06)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 给定目标和干扰各一维，$J=\begin{pmatrix}4&2\\2&3\end{pmatrix}$、$Z_n=(2,1)^{\mathsf T}$。求有效得分、有效信息与二次检验量，再独立用全矩阵的二次型减去干扰二次型核对。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 若干扰参数改用 $\eta=B\gamma$，其中 $B$ 为可逆矩阵，证明 (11.3) 的有效得分和信息均不改变。若原先 $J_{\beta\eta}=0$，计算它们的简化形态。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在例题 11.3 中取 $c=1/2$，有 $n=40$、$\bar U=1/5$、$\bar V=2/5$，假设参数盒足够大使限制极大值在内点。求限制下 $\tilde\eta$ 与精确的目标得分 $n^{-1/2}\nabla_\beta\ell_n(\tilde\theta)$。若直接在固定 $(0,0)$ 上计算目标得分平方，会得到多少？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 把例题中的参考分布改成 $U=V$、两符号均有正概率。说明为何正则性假设失效，并求在无限制的实参数空间中，检验 $\beta=0$ 的似然比统计量（使用上确界）。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 在本章模型中改取局部真值 $\theta_n=\theta_0+(b,a)/\sqrt n$，其中 $b,a$ 固定。求以 $\theta_0$ 定义的 $S_n$ 的极限均值向量和协方差，解释 $\chi_q^2$ 如何变成非中心卡方，以及干扰位移 $a$ 为什么不出现在非中心参数里。

</div>
