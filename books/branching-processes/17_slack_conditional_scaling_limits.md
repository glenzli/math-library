# 第十七章　只看活到这一代的家系，尾部还留下什么

上章表明，子代分布里最不起眼的慢变因子也能改变存活概率。如果只看那些确实活到第 $n$ 代的家系，问这一代典型有多少成员，答案会再保留多少关于这个因子的信息？本章用实际存活率校正尺度。此后慢变因子从条件极限的公式中消失，正则变化的指数却留了下来；同一个计算还可以查看中途某一代的规模，而不必假定到那一代为止就是全部观察。

## 17.1　从两个接近零的起点算同一段迭代

沿用[第十六章](16_critical_survival_under_regular_variation.md)的非退化临界条件、$q_n$、$g(u)=u-r(u)$ 和积分时钟 $\Phi(u)$。给定 $\lambda>0$ 和 $s\ge0$，若 $x_n/q_n\to\lambda$，且非负整数 $k_n/n\to s$，则
$$
\frac{g^{\circ k_n}(x_n)}{q_n}\longrightarrow
\Psi_s(\lambda):=(\lambda^{-\alpha}+s)^{-1/\alpha}.
\tag{17.1}
$$
其中只考虑充分大的 $n$，使 $0<x_n\le u_*$，零次迭代定义为恒等映射。

证明先用 $\Phi(ax)/\Phi(x)\to a^{-\alpha}$ 和 $\Phi$ 的单调性，把 $x_n/q_n\to\lambda$ 换成 $\Phi(x_n)/\Phi(q_n)\to\lambda^{-\alpha}$。再令 $u_{0,n}=x_n,u_{j+1,n}=g(u_{j,n})$。每个 $u_{j,n}$ 都在 $(0,x_n]$；当 $x_n\to0$，上章的单步读数差趋于一便在这整行上统一成立。于是
$$
\Phi(u_{k_n,n})-\Phi(x_n)=k_n+o(n).
$$
用 $\Phi(q_n)\sim n$ 除掉后，得到 $\Phi(u_{k_n,n})/\Phi(q_n)\to\lambda^{-\alpha}+s$。现在用上章的反向夹逼，就得到 (17.1)。

## 17.2　条件 Laplace 变换

记 $F_n(z)=\mathbb E z^{Z_n}$，有 $1-F_n(z)=g^{\circ n}(1-z)$。取 $x_n=1-e^{-\lambda q_n}$，则 $x_n/q_n\to\lambda$。把灭绝情形的贡献 $F_n(0)=1-q_n$ 从 Laplace 期望里减去：
$$
\mathbb E[e^{-\lambda q_n Z_n}\mid Z_n>0]
=\frac{F_n(e^{-\lambda q_n})-F_n(0)}{q_n}
=1-\frac{g^{\circ n}(x_n)}{q_n}
\longrightarrow 1-\Psi_1(\lambda).
\tag{17.2}
$$
这已经给出了每个固定 $\lambda>0$ 的极限，但还要说明它确实是一条概率律的 Laplace 变换。临界性给 $\mathbb E Z_n=1$，因而 $\mathbb E[q_nZ_n\mid Z_n>0]=1$。由 Markov 不等式，条件分布在非负半轴上紧。任一个弱收敛子列的极限都具有 (17.2) 给定的变换；非负概率律由其 Laplace 变换唯一确定，所以整列弱收敛，极限记为 $W_\alpha$。这就是临界正则变化下的条件极限，也可与第八章的纯幂计算以及 [Slack 原论文](https://doi.org/10.1007/BF01851004) 对照。

## 17.3　还能从极限中读出什么

当 $\lambda\uparrow\infty$，$1-\Psi_1(\lambda)\to0$，所以由有界收敛，$W_\alpha$ 在零处无原子。当 $\lambda\downarrow0$，
$$
1-\mathbb E e^{-\lambda W_\alpha}
=\Psi_1(\lambda)
=\lambda(1+\lambda^\alpha)^{-1/\alpha}
=\lambda-\frac1\alpha\lambda^{1+\alpha}+o(\lambda^{1+\alpha}).
$$
借助 $(1-e^{-\lambda w})/\lambda\uparrow w$（对固定 $w\ge0$，令 $\lambda\downarrow0$），可读出 $\mathbb E W_\alpha=1$。若 $\alpha<1$ 而二阶矩有限，$e^{-\lambda w}-1+\lambda w\le\lambda^2 w^2/2$ 会给上式的二阶余项一个 $O(\lambda^2)$ 上界，与 $\lambda^{1+\alpha}$ 的正系数矛盾，所以二阶矩无穷。若 $\alpha=1$，Laplace 变换为 $1/(1+\lambda)$，即均值一的指数分布。

$\alpha=1$ 的条件极限并不要求子代方差有限。例如上一章的尾律给 $q_n\sim2/(Cn\log n)$，从而对存活者，$2Z_n/(Cn\log n)$ 趋于均值一的指数；使用有限方差时熟悉的 $Z_n/n$ 就会选错尺度。临界性控制的是总期望，不意味着大部分家系都能存活；尺度校正后看到的大层宽，正来自越来越稀有的存活者。

## 习题

<div data-mb-exercise="ch17-ex01">

**17.1** 对 16.4 的子代律（$C=1/3$），写出一个不用未知 $q_n$ 的条件极限归一化。证明每个固定 $n\ge1$ 的条件二阶矩仍然无穷，即使其弱极限有有限二阶矩。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 验证 $\Psi_s(\Psi_t(\lambda))=\Psi_{s+t}(\lambda)$。用 (17.1) 说明把 $k_n$ 代分成两段，段长分别约为 $tn$ 和 $sn$，为什么在极限中仍得到同一个结果。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 从固定 $k\ge2$ 个祖先开始，记总层宽为 $S_n$，保持 $q_n$ 为单祖先存活率。证明在 $S_n>0$ 的条件下，恰有一个家系存活的概率趋于一，且 $q_n S_n$ 的条件极限仍为 $W_\alpha$。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 对单祖先过程和 $0<\theta<1$，令 $m=\lfloor\theta n\rfloor$。在条件 $Z_n>0$ 下，求 $q_n Z_m$ 的极限 Laplace 变换。提示：给定 $Z_m$，到第 $n$ 代仍存活的概率等于 $1-(1-q_{n-m})^{Z_m}$。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 比较 $W_1$ 与 $W_{1/2}$ 在 $\lambda=1$ 处的 Laplace 变换。能否从这个比较推出其中一个随机变量的每个上尾概率都比另一个大？用均值检验这个想法。

</div>
