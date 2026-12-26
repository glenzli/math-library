# 第二章　仿射拉回、平均收缩与平稳律

假设每轮以同样的概率把旧读数乘上 $1/4$ 或 $2$，然后统一加一。单步乘子的算术平均大于一，典型轨道上连续相乘的结果却会指数衰减。沿噪声时间线回看，每个过去时刻都留下一个加一项，旧信息受后续乘积衰减。把这些项加在一起能得到一个有限的随机读数，同时它的期望可以是无穷。这两种平均的区别，决定了怎样证明随机迭代的平稳性。

## 2.1 长乘积看对数的平均

沿用[第一章](01_random_iteration_and_cocycles.md)的有限字母 $E$、概率 $(p_i)$、双侧噪声 $\omega$ 与移位 $\theta$。状态空间取 $\mathbb R$，映射为 $F_i(x)=a_i x+b_i$，其中 $a_i,b_i\in\mathbb R$ 且 $a_i\ne0$。记

$$
A_n^+(\omega)=\prod_{j=0}^{n-1}a_{\omega_j},\qquad
A_n^-(\omega)=\prod_{j=1}^{n}a_{\omega_{-j}},\qquad
\lambda=\sum_{i\in E}p_i\log|a_i|.
$$

取空积 $A_0^+=A_0^-=1$。有限字母和所有乘子非零保证 $\mathbb E\bigl|\log |a_{\omega_0}|\bigr|<\infty$。截距 $b_{\omega_0}$ 有界，所以 $\mathbb E\log(1+|b_{\omega_0}|)<\infty$。第一个条件用于对数平均，上一时刻及更早的所有截距则具有同一个确定上界。

<a id="rds-affine-log-average"></a>

**引理 2.1（双侧乘积指数）。** 在一个 $\theta$ 和 $\theta^{-1}$ 都保持的全概率事件上，有

$$
\frac1n\log|A_n^+(\omega)|\longrightarrow\lambda,
\qquad
\frac1n\log|A_n^-(\omega)|\longrightarrow\lambda. \tag{2.1}
$$

**证明。** 对任一方向，写对数和为 $n\lambda+\sum_{j=1}^n Z_j$，其中 $Z_j$ 是独立同分布的有界中心化变量。展开四次方，只留下所有下标同一和恰好两对相同下标的项。因此

$$
\mathbb E\left|\sum_{j=1}^n Z_j\right|^4
=n\mathbb E Z_1^4+3n(n-1)(\mathbb E Z_1^2)^2\le Cn^2,
$$

其中 $C$ 与 $n$ 无关。由 Markov 不等式，对每个 $\epsilon>0$，第 $n$ 次平均偏离零超过 $\epsilon$ 的概率至多为 $C/(\epsilon^4 n^2)$。在任意 $N$ 之后仍出现一次这种偏差的概率至多为该级数的第 $N$ 项以后的和，趋于零。取 $\epsilon=1/k$ 的可数交，得到均值几乎必然趋于零。两方向同时取交，再与其全部整数移位取交。由于 $\theta$ 双侧保概率，所得事件仍有全概率并在双侧移位下不变。$\square$

## 2.2 固定观察时刻，从过去推来

如果从任一初值 $x$ 向前走 $n$ 步，最近输入是 $\omega_{n-1}$，观察时刻也随 $n$ 移动。另一种做法是始终在时刻零观察，越来越早地以 $x$ 为初值。称 $\varphi(n,\theta^{-n}\omega,x)$ 为 $n$ 步的拉回值，它使用 $\omega_{-n},\ldots,\omega_{-1}$。记 $\mathcal F_-=\sigma(\omega_j:j\le-1)$ 为过去坐标的 $\sigma$-代数。

<a id="rds-pullback-random-fixed-point"></a>

**定理 2.2（负对数平均下的拉回与同步）。** 若 $\lambda<0$，则存在 $\mathcal F_-$ 可测的实随机变量 $H$，且对一个双侧移位不变的全概率事件中的每条噪声序列，有

$$
\begin{aligned}
H(\omega)&=\sum_{k=1}^{\infty}A_{k-1}^-(\omega)b_{\omega_{-k}},\\
\varphi(n,\theta^{-n}\omega,x)&\longrightarrow H(\omega)\quad\text{对每个 }x\in\mathbb R,\\
H(\theta\omega)&=F_{\omega_0}(H(\omega)).
\end{aligned} \tag{2.2}
$$

拉回收敛在每个有界初值集上一致。对同一事件中的每条噪声序列及任意实初值 $x,y$，还有

$$
\varphi(n,\omega,x)-\varphi(n,\omega,y)=A_n^+(\omega)(x-y)\longrightarrow0. \tag{2.3}
$$

因此向前演化的状态追踪 $H(\theta^n\omega)$。

**证明。** 在引理 2.1 的全概率事件上，取 $0<\gamma<-\lambda$。对充分大的 $n$，$|A_n^-(\omega)|$ 和 $|A_n^+(\omega)|$ 均不超过 $e^{-\gamma n}$，故 (2.2) 的级数由 $\max_i|b_i|$ 和几何尾界保证绝对收敛。定义 $H$ 为级数绝对收敛时的和，在其余点取零。这样定义的绝对收敛事件与部分和都只依赖过去坐标，因此 $H$ 是 $\mathcal F_-$ 可测的。

将过去的仿射映射按时间顺序复合，得

$$
\varphi(n,\theta^{-n}\omega,x)=A_n^-(\omega)x+\sum_{k=1}^{n}A_{k-1}^-(\omega)b_{\omega_{-k}}. \tag{2.4}
$$

其中 $b_{\omega_{-k}}$ 加进轨道后，还要经过 $k-1$ 步旧输入，所以其系数为 $A_{k-1}^-$。在任意有界的初值集上，第一项一致趋于零，第二项趋于 $H$。把 $\omega$ 换成 $\theta\omega$，级数第一项为 $b_{\omega_0}$，其余各项含同一因子 $a_{\omega_0}$。重排余项恰得 $a_{\omega_0}H(\omega)$，证明了不变关系。

对两个初值作差，每步都消去同一个截距，只剩当前乘子，故得到 (2.3)。不变关系可在同一噪声序列的全部移位上迭代，所以 $\varphi(n,\omega,H(\omega))=H(\theta^n\omega)$。再以 $y=H(\omega)$ 用 (2.3)，得所声称的追踪。$\square$

满足 (2.2) 的不变关系的 $H$ 称为随机不动点。在向前轨道上，它在时刻 $n$ 的取值是 $H(\theta^n\omega)$，随噪声继续变化。[第一章的二进制例子](01_random_iteration_and_cocycles.md#user-content-rds-binary-noise-law-versus-path)同时具有拉回随机点和持续波动的向前轨道。

## 2.3 平稳律由同一噪声下的比较确定

设 $P$ 是 (1.3) 的算子。称实线上的 Borel 概率 $\nu$ 为**平稳律**，若将任意分布为 $\nu$ 的初值与下一次独立噪声一起输入，输出仍服从 $\nu$。等价地，对每个有界 Borel 测试 $g$，都有 $\int Pg\,d\nu=\int g\,d\nu$。

<a id="rds-unique-stationary-law-without-moments"></a>

**定理 2.3（平稳律唯一且吸引独立初值）。** 在定理 2.2 的条件下，$H$ 的分布 $\mu$ 是唯一平稳律。对每个与整个噪声序列独立的实随机初值 $X_0$，$\varphi(n,\omega,X_0)$ 的分布弱收敛到 $\mu$。

**证明。** $H(\omega)$ 可由负坐标读出，因而独立于 $\omega_0$。$H(\theta\omega)$ 与 $H(\omega)$ 同分布，因为移位保概率。由 (2.2)，$H(\theta\omega)$ 就是按独立币面作用于分布为 $\mu$ 的随机点所得的下一值，故 $\mu$ 平稳。

对任意初值分布，可在噪声概率空间和该实线概率的积上构造独立的 $X_0$。令 $X_n=\varphi(n,\omega,X_0)$、$Y_n=H(\theta^n\omega)$，仍用 $\mathbb P$ 记承载它们的概率。同一路径上的差为 $A_n^+(\omega)(X_0-H(\omega))$，所以 $|X_n-Y_n|\to0$ 几乎必然。每个 $Y_n$ 都具有固定分布 $\mu$。对任意有界连续测试 $g\colon\mathbb R\to\mathbb R$ 和 $\epsilon>0$，选 $R$ 使 $\mu(\{|y|>R\})<\epsilon$，再选 $0<\delta\le1$，使 $g$ 在 $[-R-1,R+1]$ 上距离不超过 $\delta$ 时变化小于 $\epsilon$。于是

$$
|\mathbb E g(X_n)-\mathbb E g(Y_n)|
\le \epsilon+2\|g\|_\infty\bigl(\epsilon+\mathbb P(|X_n-Y_n|>\delta)\bigr).
$$

先令 $n\to\infty$，再令 $\epsilon\downarrow0$。这证明弱收敛，无需初值和随机点有有限的一阶矩。若 $X_0$ 的分布本身平稳，则由 (1.3) 归纳知每个 $X_n$ 都具有这个分布，故它与 $\mu$ 在所有有界连续测试上相同。实线上的概率由这些测试确定，因为可用 $x\mapsto\max\{0,1-\max(x-c,0)/\delta\}$ 在 $\delta\downarrow0$ 时逼近 $\mathbf 1_{(-\infty,c]}$ 来读出每个累积分布值。由此得到唯一性。$\square$

**例 2.4（分布存在，均值可以无穷）。** 取 $a_0=1/4$、$a_1=2$、$b_0=b_1=1$ 与 $p_0=p_1=1/2$。于是 $\lambda=-\tfrac12\log2<0$，而 $\mathbb E a_{\omega_0}=9/8$。拉回级数各项非负，所以由独立性和单调收敛有

$$
\mathbb E H=\sum_{k=0}^{\infty}\mathbb E A_k^-=\sum_{k=0}^{\infty}(9/8)^k=\infty.
$$

负对数平均控制每条典型噪声路径上的乘积。一阶矩却需要对仍能出现的巨大乘积取期望，所以两种结论可以同时成立。

**反例 2.5（零对数平均）。** 若每次都用 $F(x)=x+1$，则 $\lambda=0$，拉回值从任何 $x$ 出发都等于 $x+n$，没有有限极限。任何平稳律都必须对平移一保持不变，因而每个 $[k,k+1)$、$k\in\mathbb Z$ 的质量相同。它们组成整个实线的可数不交划分，无论这个质量为零还是严格为正，总质量都不可能为一。在边界速率处，过去截距不再被乘积压低，平稳律可能不存在。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在定理 2.2 中，对任意 $x\ne y$，求 $n^{-1}\log|\varphi(n,\omega,x)-\varphi(n,\omega,y)|$ 的几乎必然极限。说明对数有定义，并解释为何同一全概率事件可以用于全部这类初值对。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在例 2.4 中把选到 $a_1=2$ 的概率改为 $p\in(0,1)$。求定理 2.2 适用的 $p$ 区间，并在此区间内判定随机不动点何时有有限期望，写出有限时的期望。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在定理 2.2 的条件下，若存在 $c\in\mathbb R$ 使 $b_i=c(1-a_i)$ 对每个 $i$ 成立，则每个映射都固定 $c$。直接对 (2.4) 的和裂项，求出 $H$ 和唯一平稳律。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在例 2.4 中，考虑双侧序列中每个坐标都选到映射 $x\mapsto2x+1$ 的那条路径。求同一噪声下两个不同初值的距离随时间的变化和该路径所在单点事件的概率。解释这与 (2.3) 的关系。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设每步以概率 $q\in(0,1)$ 使用 $F_0(x)=0$，以概率 $1-q$ 使用 $F_1(x)=2x+1$。用时刻零以前最近一次重置的位置来求拉回极限及其分布，并解释为何这个分布是唯一平稳律。此题应直接利用重置，无须取 $\log|a_0|$。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
