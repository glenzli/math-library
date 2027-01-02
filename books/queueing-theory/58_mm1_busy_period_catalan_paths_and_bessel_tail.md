# 第五十八章　M/M/1 忙期的 Catalan 首达路径与 Bessel 密度

一次服务很快完成，不表示队列马上清空；只要这段时间又有人进入，服务就得继续。对指数服务的单队列，可以把这段接力的长度拆成两个部分：队长一共跳了几次，以及这些跳跃分别等了多久。前者是首达原点的格点路径问题，后者是指数时钟。把它们加在一起，忙期不仅不是指数分布，还能看见距离临界时尾部如何改变。

## 58.1　忙期的生灭链首次到零表示

设单服务台队列的到达率为 $\lambda$，每项服务时间独立指数、率 $\mu$，本章先设 $0<\lambda\le\mu$。从刚有一项业务进入空系统开始，令 $B$ 是再次到零的时间。只要队长正，下一次跳跃的间隔是率 $\lambda+\mu$ 的指数，方向独立于间隔；向上、向下的概率分别为 $p=\lambda/(\lambda+\mu)$ 与 $q=\mu/(\lambda+\mu)$。这是独立的到达时钟与尚未结束的服务时钟竞争的结果。

首次到零必在奇数步 $2k+1$。最后一步从一到零，之前的 $2k$ 步从一回到一且不曾低于一。减去一，得到一条长度 $2k$ 的非负平衡路径。所有平衡路径有 $\binom{2k}{k}$ 条，曾下降到负数的路径可在首次到 $-1$ 前反射，计数为 $\binom{2k}{k-1}$。两者相减得 Catalan 数 $C_k=\binom{2k}{k}/(k+1)$，所以跳跃次数的分布为

$$
\Pr(J=2k+1)=C_k p^k q^{k+1},\qquad k\ge0.
$$

若 $\lambda<\mu$，嵌入随机游走有负漂移，必到零；若 $\lambda=\mu$，从一先命中高度 $m$ 而非零的概率是 $1/m$（对称游走在两端间作停时），令 $m\to\infty$ 也得几乎必到零。瞬时队长的平稳分布在临界点已不存在，但从一开始的这段忙期仍然几乎必然有限。

## 58.2　首达步数的 Erlang 混合与 Bessel 密度

给定 $J=2k+1$，$B$ 为 $2k+1$ 个独立率 $\lambda+\mu$ 的指数间隔之和。以第 58.1 节的概率加权这些 Erlang 密度，整理为

$$
f_B(t)=\mu e^{-(\lambda+\mu)t}\sum_{k\ge0}
 \frac{(\lambda\mu t^2)^k}{k!\,(k+1)!}
=\sqrt{\frac{\mu}{\lambda}}\,
  \frac{e^{-(\lambda+\mu)t}}{t}I_1(2\sqrt{\lambda\mu}\,t),
\qquad t>0,
$$

其中 $I_1(z)=\sum_{k\ge0}(z/2)^{2k+1}/[k!(k+1)!]$。最后只是给级数取了一个惯用记号，并没有假定忙期尾部的形状。若 $\lambda=0$，没有后来业务，忙期直接为率 $\mu$ 的指数；前一个级数在这一点也给出它。

另一种核对方式用[第十四章](14_mg1_busy_period_branching.md)的首步分解：令 $\phi(s)=\mathbb E e^{-sB}$，若第一跳向上，队长到二后要先下一格、再下一格，两段由强马尔可夫性质独立且同分布为 $B$。故

$$
(\lambda+\mu+s)\phi(s)=\mu+\lambda\phi(s)^2,\qquad
\phi(s)=\frac{\lambda+\mu+s-\sqrt{(\lambda+\mu+s)^2-4\lambda\mu}}{2\lambda}.
$$

取小根，因为 $s>0$ 时大的根大于一；$s=0$ 由连续性确定。这个代数式适合算矩，密度式适合直接看尾部。

## 58.3　忙期尾的指数衰减率

为看 $t$ 大时的形状，用
$I_1(z)=\pi^{-1}\int_0^\pi e^{z\cos\theta}\cos\theta\,d\theta$。
这个积分式可将 $e^{(z/2)e^{i\theta}}e^{(z/2)e^{-i\theta}}$ 展开，取一阶傅里叶系数得到，正是上一节的级数。将积分中的 $\theta$ 按 $z^{-1/2}$ 缩放，$z(1-\cos\theta)$ 在原点附近给出二次项 $z\theta^2/2$；在整个 $[0,\pi]$ 上 $1-\cos\theta\ge c\theta^2$，可用高斯尾支配。故 $I_1(z)\sim e^z/\sqrt{2\pi z}$。于是令 $\gamma=(\sqrt\mu-\sqrt\lambda)^2$、$C_{\lambda,\mu}=\sqrt{\mu/\lambda}/[2\sqrt\pi(\lambda\mu)^{1/4}]$，有

$$
f_B(t)\sim C_{\lambda,\mu}\,t^{-3/2}e^{-\gamma t}.
$$

若 $\lambda<\mu$，将密度从 $t$ 积到无穷，换变量 $\xi=t+u$ 并对 $u$ 用指数支配，得
$\Pr(B>t)\sim (C_{\lambda,\mu}/\gamma)t^{-3/2}e^{-\gamma t}$。
临界 $\lambda=\mu$ 时 $\gamma=0$，密度变为 $t^{-3/2}$ 阶，积分得
$\Pr(B>t)\sim1/\sqrt{\pi\mu t}$，忙期均值因而发散。临界前的长尾不是简单把指数率换成 $\mu-\lambda$；真正的指数截断发生在平方更小的 $\gamma$ 上。

## 习题

<div data-mb-exercise="ch58-ex01">

求忙期在第 $1,3,5$ 次队长跳跃时结束的概率。在临界设定下写出数值。

</div>

<div data-mb-exercise="ch58-ex02">

由密度级数算 $f_B(0+)$ 与 $f'_B(0+)$。当 $\lambda>0$ 时，为什么忙期不可能是一条指数分布？

</div>

<div data-mb-exercise="ch58-ex03">

若初始并非一个而是两个业务，求清空时间的 Laplace 变换。在 $\lambda<\mu$ 时，利用它算从两项开始的平均清空时间。

</div>

<div data-mb-exercise="ch58-ex04">

若反过来 $\lambda>\mu>0$，比较“从一开始最终到零”的有限路径与交换 $\lambda,\mu$ 后的路径。由此求原过程最终到零的概率和条件于到零的忙期分布。

</div>

<div data-mb-exercise="ch58-ex05">

在 $\lambda<\mu$ 时，记 $\varphi(z)=\mathbb E z^J$。用首跳和两次下一级分解推导其方程及 $\mathbb E J$，并用时钟独立性核对平均忙期。

</div>
